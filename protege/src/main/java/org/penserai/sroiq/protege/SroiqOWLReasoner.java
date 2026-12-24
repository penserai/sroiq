package org.penserai.sroiq.protege;

import com.google.gson.Gson;
import com.google.gson.annotations.SerializedName;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.formats.FunctionalSyntaxDocumentFormat;
import org.semanticweb.owlapi.model.AxiomType;
import org.semanticweb.owlapi.model.IRI;
import org.semanticweb.owlapi.model.OWLAxiom;
import org.semanticweb.owlapi.model.OWLClass;
import org.semanticweb.owlapi.model.OWLClassAssertionAxiom;
import org.semanticweb.owlapi.model.OWLClassExpression;
import org.semanticweb.owlapi.model.OWLDataFactory;
import org.semanticweb.owlapi.model.OWLDataProperty;
import org.semanticweb.owlapi.model.OWLDataPropertyExpression;
import org.semanticweb.owlapi.model.OWLLiteral;
import org.semanticweb.owlapi.model.OWLNamedIndividual;
import org.semanticweb.owlapi.model.OWLObjectProperty;
import org.semanticweb.owlapi.model.OWLObjectPropertyExpression;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyCreationException;
import org.semanticweb.owlapi.model.OWLOntologyManager;
import org.semanticweb.owlapi.model.OWLOntologyStorageException;
import org.semanticweb.owlapi.model.OWLSubClassOfAxiom;
import org.semanticweb.owlapi.reasoner.AxiomNotInProfileException;
import org.semanticweb.owlapi.reasoner.BufferingMode;
import org.semanticweb.owlapi.reasoner.ClassExpressionNotInProfileException;
import org.semanticweb.owlapi.reasoner.FreshEntitiesException;
import org.semanticweb.owlapi.reasoner.InconsistentOntologyException;
import org.semanticweb.owlapi.reasoner.InferenceType;
import org.semanticweb.owlapi.reasoner.Node;
import org.semanticweb.owlapi.reasoner.NodeSet;
import org.semanticweb.owlapi.reasoner.OWLReasonerConfiguration;
import org.semanticweb.owlapi.reasoner.ReasonerInterruptedException;
import org.semanticweb.owlapi.reasoner.ReasonerInternalException;
import org.semanticweb.owlapi.reasoner.TimeOutException;
import org.semanticweb.owlapi.reasoner.impl.OWLClassNode;
import org.semanticweb.owlapi.reasoner.impl.OWLClassNodeSet;
import org.semanticweb.owlapi.reasoner.impl.OWLDataPropertyNode;
import org.semanticweb.owlapi.reasoner.impl.OWLDataPropertyNodeSet;
import org.semanticweb.owlapi.reasoner.impl.OWLNamedIndividualNode;
import org.semanticweb.owlapi.reasoner.impl.OWLNamedIndividualNodeSet;
import org.semanticweb.owlapi.reasoner.impl.OWLObjectPropertyNode;
import org.semanticweb.owlapi.reasoner.impl.OWLObjectPropertyNodeSet;
import org.semanticweb.owlapi.reasoner.impl.OWLReasonerBase;
import org.semanticweb.owlapi.util.Version;

import javax.annotation.Nonnull;
import java.io.BufferedReader;
import java.io.File;
import java.io.FileOutputStream;
import java.io.IOException;
import java.io.InputStreamReader;
import java.io.OutputStream;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.Deque;
import java.util.EnumSet;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicBoolean;

/**
 * OWL API 4.5 {@link org.semanticweb.owlapi.reasoner.OWLReasoner} backed by the
 * native pure-Rust {@code sroiq} binary.
 *
 * <p>Configure the binary path via {@code -Dsroiq.bin=/path/to/sroiq} or the
 * {@code SROIQ_BIN} environment variable (defaults to searching {@code PATH} and
 * {@code ~/.sroiq/bin/sroiq}). Configure per-call timeout via
 * {@code -Dsroiq.timeout.seconds=300} or {@code SROIQ_TIMEOUT_SECONDS}.
 */
public class SroiqOWLReasoner extends OWLReasonerBase {

    private static final Version VERSION = new Version(0, 1, 1, 0);
    private static final Gson GSON = new Gson();

    private final OWLDataFactory df;
    private final Set<InferenceType> precomputed = EnumSet.noneOf(InferenceType.class);
    private final AtomicBoolean interrupted = new AtomicBoolean(false);
    private volatile Process activeProcess;
    private volatile IndexedSnapshot snapshot;
    private volatile boolean realized;

    public SroiqOWLReasoner(
            @Nonnull OWLOntology rootOntology,
            @Nonnull OWLReasonerConfiguration configuration,
            @Nonnull BufferingMode bufferingMode) {
        super(rootOntology, configuration, bufferingMode);
        this.df = rootOntology.getOWLOntologyManager().getOWLDataFactory();
    }

    @Nonnull
    @Override
    public String getReasonerName() {
        return SroiqReasonerFactory.REASONER_NAME;
    }

    @Nonnull
    @Override
    public Version getReasonerVersion() {
        return VERSION;
    }

    @Override
    public void interrupt() {
        interrupted.set(true);
        Process p = activeProcess;
        if (p != null) {
            p.destroyForcibly();
        }
    }

    @Override
    protected void handleChanges(
            @Nonnull Set<OWLAxiom> addAxioms,
            @Nonnull Set<OWLAxiom> removeAxioms) {
        snapshot = null;
        realized = false;
        precomputed.clear();
    }

    @Override
    public void dispose() {
        interrupt();
        snapshot = null;
        super.dispose();
    }

    @Override
    public void precomputeInferences(@Nonnull InferenceType... inferenceTypes)
            throws ReasonerInterruptedException, TimeOutException, InconsistentOntologyException {
        boolean needRealize = false;
        for (InferenceType t : inferenceTypes) {
            if (t == InferenceType.CLASS_ASSERTIONS
                    || t == InferenceType.SAME_INDIVIDUAL
                    || t == InferenceType.DIFFERENT_INDIVIDUALS) {
                needRealize = true;
            }
        }
        ensureSnapshot(needRealize);
        precomputed.addAll(Arrays.asList(inferenceTypes));
    }

    @Override
    public boolean isPrecomputed(@Nonnull InferenceType inferenceType) {
        return precomputed.contains(inferenceType);
    }

    @Nonnull
    @Override
    public Set<InferenceType> getPrecomputableInferenceTypes() {
        return EnumSet.of(
                InferenceType.CLASS_HIERARCHY,
                InferenceType.CLASS_ASSERTIONS,
                InferenceType.OBJECT_PROPERTY_HIERARCHY,
                InferenceType.DATA_PROPERTY_HIERARCHY,
                InferenceType.SAME_INDIVIDUAL,
                InferenceType.DIFFERENT_INDIVIDUALS);
    }

    @Override
    public boolean isConsistent() throws ReasonerInterruptedException, TimeOutException {
        return ensureSnapshot(false).consistent;
    }

    @Override
    public boolean isSatisfiable(@Nonnull OWLClassExpression classExpression)
            throws ReasonerInterruptedException, TimeOutException,
                   ClassExpressionNotInProfileException, FreshEntitiesException,
                   InconsistentOntologyException {
        IndexedSnapshot snap = ensureConsistentSnapshot(false);
        if (classExpression.isOWLThing()) {
            return true;
        }
        if (classExpression.isOWLNothing()) {
            return false;
        }
        if (!classExpression.isAnonymous()) {
            String iri = classExpression.asOWLClass().getIRI().toString();
            return !snap.unsatisfiable.contains(iri);
        }
        return true;
    }

    @Nonnull
    @Override
    public Node<OWLClass> getUnsatisfiableClasses()
            throws ReasonerInterruptedException, TimeOutException, InconsistentOntologyException {
        IndexedSnapshot snap = ensureConsistentSnapshot(false);
        Set<OWLClass> unsat = new LinkedHashSet<>();
        unsat.add(df.getOWLNothing());
        for (String iri : snap.unsatisfiable) {
            unsat.add(df.getOWLClass(IRI.create(iri)));
        }
        return new OWLClassNode(unsat);
    }

    @Override
    public boolean isEntailed(@Nonnull OWLAxiom axiom)
            throws ReasonerInterruptedException, UnsupportedOperationException,
                   TimeOutException, AxiomNotInProfileException, FreshEntitiesException,
                   InconsistentOntologyException {
        IndexedSnapshot snap = ensureConsistentSnapshot(axiom.isOfType(AxiomType.CLASS_ASSERTION));
        if (axiom instanceof OWLSubClassOfAxiom) {
            OWLSubClassOfAxiom subAx = (OWLSubClassOfAxiom) axiom;
            if (!subAx.getSubClass().isAnonymous() && !subAx.getSuperClass().isAnonymous()) {
                return snap.isSubClassOf(
                        subAx.getSubClass().asOWLClass().getIRI().toString(),
                        subAx.getSuperClass().asOWLClass().getIRI().toString());
            }
        } else if (axiom instanceof OWLClassAssertionAxiom) {
            OWLClassAssertionAxiom ca = (OWLClassAssertionAxiom) axiom;
            if (!ca.getIndividual().isAnonymous() && !ca.getClassExpression().isAnonymous()) {
                String indIri = ca.getIndividual().asOWLNamedIndividual().getIRI().toString();
                String clsIri = ca.getClassExpression().asOWLClass().getIRI().toString();
                return snap.allTypesOf(indIri).contains(clsIri);
            }
        }
        return getRootOntology().containsAxiom(axiom);
    }

    @Override
    public boolean isEntailed(@Nonnull Set<? extends OWLAxiom> axioms)
            throws ReasonerInterruptedException, UnsupportedOperationException,
                   TimeOutException, AxiomNotInProfileException, FreshEntitiesException,
                   InconsistentOntologyException {
        for (OWLAxiom ax : axioms) {
            if (!isEntailed(ax)) {
                return false;
            }
        }
        return true;
    }

    @Override
    public boolean isEntailmentCheckingSupported(@Nonnull AxiomType<?> axiomType) {
        return axiomType == AxiomType.SUBCLASS_OF || axiomType == AxiomType.CLASS_ASSERTION;
    }

    // --------------------------------------------------------- Class hierarchy

    @Nonnull
    @Override
    public Node<OWLClass> getTopClassNode() {
        IndexedSnapshot snap = ensureSnapshot(false);
        Set<OWLClass> top = new LinkedHashSet<>();
        top.add(df.getOWLThing());
        if (snap.consistent) {
            for (String eq : snap.equivalentsOf(df.getOWLThing().getIRI().toString())) {
                top.add(df.getOWLClass(IRI.create(eq)));
            }
        }
        return new OWLClassNode(top);
    }

    @Nonnull
    @Override
    public Node<OWLClass> getBottomClassNode() {
        IndexedSnapshot snap = ensureSnapshot(false);
        Set<OWLClass> bot = new LinkedHashSet<>();
        bot.add(df.getOWLNothing());
        if (!snap.consistent) {
            for (String cls : snap.classes) {
                bot.add(df.getOWLClass(IRI.create(cls)));
            }
        } else {
            for (String u : snap.unsatisfiable) {
                bot.add(df.getOWLClass(IRI.create(u)));
            }
        }
        return new OWLClassNode(bot);
    }

    @Nonnull
    @Override
    public NodeSet<OWLClass> getSubClasses(@Nonnull OWLClassExpression ce, boolean direct)
            throws ReasonerInterruptedException, TimeOutException,
                   FreshEntitiesException, InconsistentOntologyException,
                   ClassExpressionNotInProfileException {
        IndexedSnapshot snap = ensureConsistentSnapshot(false);
        if (ce.isOWLNothing()) {
            return new OWLClassNodeSet();
        }
        if (ce.isOWLThing()) {
            return buildClassNodeSet(snap, snap.topLevelSubClasses(direct), true);
        }
        if (ce.isAnonymous()) {
            return new OWLClassNodeSet();
        }
        String iri = ce.asOWLClass().getIRI().toString();
        if (snap.unsatisfiable.contains(iri)) {
            return new OWLClassNodeSet();
        }
        Set<String> subs = direct ? snap.directSubClasses(iri) : snap.allSubClasses(iri);
        boolean includeBottom = direct ? subs.isEmpty() : true;
        return buildClassNodeSet(snap, subs, includeBottom);
    }

    @Nonnull
    @Override
    public NodeSet<OWLClass> getSuperClasses(@Nonnull OWLClassExpression ce, boolean direct)
            throws InconsistentOntologyException, ClassExpressionNotInProfileException,
                   FreshEntitiesException, ReasonerInterruptedException, TimeOutException {
        IndexedSnapshot snap = ensureConsistentSnapshot(false);
        if (ce.isOWLThing()) {
            return new OWLClassNodeSet();
        }
        if (ce.isOWLNothing()) {
            return buildClassNodeSet(snap, snap.bottomLevelSuperClasses(direct), false);
        }
        if (ce.isAnonymous()) {
            return new OWLClassNodeSet(getTopClassNode());
        }
        String iri = ce.asOWLClass().getIRI().toString();
        if (snap.unsatisfiable.contains(iri)) {
            return buildClassNodeSet(snap, snap.bottomLevelSuperClasses(direct), false);
        }
        Set<String> sups = direct ? snap.directSuperClasses(iri) : snap.allSuperClasses(iri);
        OWLClassNodeSet out = buildClassNodeSet(snap, sups, false);
        if (!direct || sups.isEmpty()) {
            out.addNode(getTopClassNode());
        }
        return out;
    }

    @Nonnull
    @Override
    public Node<OWLClass> getEquivalentClasses(@Nonnull OWLClassExpression ce)
            throws InconsistentOntologyException, ClassExpressionNotInProfileException,
                   FreshEntitiesException, ReasonerInterruptedException, TimeOutException {
        IndexedSnapshot snap = ensureConsistentSnapshot(false);
        if (ce.isOWLThing()) {
            return getTopClassNode();
        }
        if (ce.isOWLNothing()) {
            return getBottomClassNode();
        }
        if (ce.isAnonymous()) {
            return new OWLClassNode();
        }
        String iri = ce.asOWLClass().getIRI().toString();
        if (snap.unsatisfiable.contains(iri)) {
            return getBottomClassNode();
        }
        Set<OWLClass> eqs = new LinkedHashSet<>();
        for (String member : snap.equivalentsOf(iri)) {
            eqs.add(df.getOWLClass(IRI.create(member)));
        }
        return new OWLClassNode(eqs);
    }

    @Nonnull
    @Override
    public NodeSet<OWLClass> getDisjointClasses(@Nonnull OWLClassExpression ce)
            throws ReasonerInterruptedException, TimeOutException,
                   FreshEntitiesException, InconsistentOntologyException {
        ensureConsistentSnapshot(false);
        return new OWLClassNodeSet(getBottomClassNode());
    }

    // --------------------------------------------------- Object properties

    @Nonnull
    @Override
    public Node<OWLObjectPropertyExpression> getTopObjectPropertyNode() {
        return new OWLObjectPropertyNode(df.getOWLTopObjectProperty());
    }

    @Nonnull
    @Override
    public Node<OWLObjectPropertyExpression> getBottomObjectPropertyNode() {
        return new OWLObjectPropertyNode(df.getOWLBottomObjectProperty());
    }

    @Nonnull
    @Override
    public NodeSet<OWLObjectPropertyExpression> getSubObjectProperties(
            @Nonnull OWLObjectPropertyExpression pe, boolean direct)
            throws InconsistentOntologyException, FreshEntitiesException,
                   ReasonerInterruptedException, TimeOutException {
        IndexedSnapshot snap = ensureConsistentSnapshot(false);
        if (pe.isOWLBottomObjectProperty()) {
            return new OWLObjectPropertyNodeSet();
        }
        if (pe.isOWLTopObjectProperty()) {
            Set<String> roots = direct ? snap.topLevelObjectProperties() : snap.objectProperties;
            return buildObjectPropNodeSet(snap, roots, true);
        }
        if (pe.isAnonymous()) {
            return new OWLObjectPropertyNodeSet();
        }
        String iri = pe.asOWLObjectProperty().getIRI().toString();
        Set<String> subs = direct ? snap.directSubObjProps(iri) : snap.allSubObjProps(iri);
        return buildObjectPropNodeSet(snap, subs, direct ? subs.isEmpty() : true);
    }

    @Nonnull
    @Override
    public NodeSet<OWLObjectPropertyExpression> getSuperObjectProperties(
            @Nonnull OWLObjectPropertyExpression pe, boolean direct)
            throws InconsistentOntologyException, FreshEntitiesException,
                   ReasonerInterruptedException, TimeOutException {
        IndexedSnapshot snap = ensureConsistentSnapshot(false);
        if (pe.isOWLTopObjectProperty()) {
            return new OWLObjectPropertyNodeSet();
        }
        if (pe.isOWLBottomObjectProperty() || pe.isAnonymous()) {
            return new OWLObjectPropertyNodeSet(getTopObjectPropertyNode());
        }
        String iri = pe.asOWLObjectProperty().getIRI().toString();
        Set<String> sups = direct ? snap.directSuperObjProps(iri) : snap.allSuperObjProps(iri);
        OWLObjectPropertyNodeSet out = buildObjectPropNodeSet(snap, sups, false);
        if (!direct || sups.isEmpty()) {
            out.addNode(getTopObjectPropertyNode());
        }
        return out;
    }

    @Nonnull
    @Override
    public Node<OWLObjectPropertyExpression> getEquivalentObjectProperties(
            @Nonnull OWLObjectPropertyExpression pe)
            throws InconsistentOntologyException, FreshEntitiesException,
                   ReasonerInterruptedException, TimeOutException {
        IndexedSnapshot snap = ensureConsistentSnapshot(false);
        if (pe.isAnonymous()) {
            return new OWLObjectPropertyNode(pe);
        }
        String iri = pe.asOWLObjectProperty().getIRI().toString();
        Set<OWLObjectPropertyExpression> eqs = new LinkedHashSet<>();
        for (String m : snap.equivalentObjPropsOf(iri)) {
            eqs.add(df.getOWLObjectProperty(IRI.create(m)));
        }
        return new OWLObjectPropertyNode(eqs);
    }

    @Nonnull
    @Override
    public NodeSet<OWLObjectPropertyExpression> getDisjointObjectProperties(
            @Nonnull OWLObjectPropertyExpression pe)
            throws InconsistentOntologyException, FreshEntitiesException,
                   ReasonerInterruptedException, TimeOutException {
        ensureConsistentSnapshot(false);
        return new OWLObjectPropertyNodeSet(getBottomObjectPropertyNode());
    }

    @Nonnull
    @Override
    public Node<OWLObjectPropertyExpression> getInverseObjectProperties(
            @Nonnull OWLObjectPropertyExpression pe)
            throws InconsistentOntologyException, FreshEntitiesException,
                   ReasonerInterruptedException, TimeOutException {
        IndexedSnapshot snap = ensureConsistentSnapshot(false);
        if (pe.isAnonymous()) {
            return new OWLObjectPropertyNode(pe.getNamedProperty());
        }
        String iri = pe.asOWLObjectProperty().getIRI().toString();
        Set<OWLObjectPropertyExpression> invs = new LinkedHashSet<>();
        for (String inv : snap.inversesByObjProp.getOrDefault(iri, Collections.emptySet())) {
            invs.add(df.getOWLObjectProperty(IRI.create(inv)));
        }
        return new OWLObjectPropertyNode(invs);
    }

    @Nonnull
    @Override
    public NodeSet<OWLClass> getObjectPropertyDomains(
            @Nonnull OWLObjectPropertyExpression pe, boolean direct)
            throws InconsistentOntologyException, FreshEntitiesException,
                   ReasonerInterruptedException, TimeOutException {
        ensureConsistentSnapshot(false);
        return new OWLClassNodeSet(getTopClassNode());
    }

    @Nonnull
    @Override
    public NodeSet<OWLClass> getObjectPropertyRanges(
            @Nonnull OWLObjectPropertyExpression pe, boolean direct)
            throws InconsistentOntologyException, FreshEntitiesException,
                   ReasonerInterruptedException, TimeOutException {
        ensureConsistentSnapshot(false);
        return new OWLClassNodeSet(getTopClassNode());
    }

    // ----------------------------------------------------- Data properties

    @Nonnull
    @Override
    public Node<OWLDataProperty> getTopDataPropertyNode() {
        return new OWLDataPropertyNode(df.getOWLTopDataProperty());
    }

    @Nonnull
    @Override
    public Node<OWLDataProperty> getBottomDataPropertyNode() {
        return new OWLDataPropertyNode(df.getOWLBottomDataProperty());
    }

    @Nonnull
    @Override
    public NodeSet<OWLDataProperty> getSubDataProperties(@Nonnull OWLDataProperty pe, boolean direct)
            throws InconsistentOntologyException, FreshEntitiesException,
                   ReasonerInterruptedException, TimeOutException {
        IndexedSnapshot snap = ensureConsistentSnapshot(false);
        if (pe.isOWLBottomDataProperty()) {
            return new OWLDataPropertyNodeSet();
        }
        if (pe.isOWLTopDataProperty()) {
            Set<String> roots = direct ? snap.topLevelDataProperties() : snap.dataProperties;
            return buildDataPropNodeSet(snap, roots, true);
        }
        String iri = pe.getIRI().toString();
        Set<String> subs = direct ? snap.directSubDataProps(iri) : snap.allSubDataProps(iri);
        return buildDataPropNodeSet(snap, subs, direct ? subs.isEmpty() : true);
    }

    @Nonnull
    @Override
    public NodeSet<OWLDataProperty> getSuperDataProperties(@Nonnull OWLDataProperty pe, boolean direct)
            throws InconsistentOntologyException, FreshEntitiesException,
                   ReasonerInterruptedException, TimeOutException {
        IndexedSnapshot snap = ensureConsistentSnapshot(false);
        if (pe.isOWLTopDataProperty()) {
            return new OWLDataPropertyNodeSet();
        }
        if (pe.isOWLBottomDataProperty()) {
            return new OWLDataPropertyNodeSet(getTopDataPropertyNode());
        }
        String iri = pe.getIRI().toString();
        Set<String> sups = direct ? snap.directSuperDataProps(iri) : snap.allSuperDataProps(iri);
        OWLDataPropertyNodeSet out = buildDataPropNodeSet(snap, sups, false);
        if (!direct || sups.isEmpty()) {
            out.addNode(getTopDataPropertyNode());
        }
        return out;
    }

    @Nonnull
    @Override
    public Node<OWLDataProperty> getEquivalentDataProperties(@Nonnull OWLDataProperty pe)
            throws InconsistentOntologyException, FreshEntitiesException,
                   ReasonerInterruptedException, TimeOutException {
        IndexedSnapshot snap = ensureConsistentSnapshot(false);
        String iri = pe.getIRI().toString();
        Set<OWLDataProperty> eqs = new LinkedHashSet<>();
        for (String m : snap.equivalentDataPropsOf(iri)) {
            eqs.add(df.getOWLDataProperty(IRI.create(m)));
        }
        return new OWLDataPropertyNode(eqs);
    }

    @Nonnull
    @Override
    public NodeSet<OWLDataProperty> getDisjointDataProperties(@Nonnull OWLDataPropertyExpression pe)
            throws InconsistentOntologyException, FreshEntitiesException,
                   ReasonerInterruptedException, TimeOutException {
        ensureConsistentSnapshot(false);
        return new OWLDataPropertyNodeSet(getBottomDataPropertyNode());
    }

    @Nonnull
    @Override
    public NodeSet<OWLClass> getDataPropertyDomains(@Nonnull OWLDataProperty pe, boolean direct)
            throws InconsistentOntologyException, FreshEntitiesException,
                   ReasonerInterruptedException, TimeOutException {
        ensureConsistentSnapshot(false);
        return new OWLClassNodeSet(getTopClassNode());
    }

    // --------------------------------------------------------- Individuals

    @Nonnull
    @Override
    public NodeSet<OWLClass> getTypes(@Nonnull OWLNamedIndividual ind, boolean direct)
            throws InconsistentOntologyException, FreshEntitiesException,
                   ReasonerInterruptedException, TimeOutException {
        IndexedSnapshot snap = ensureConsistentSnapshot(true);
        String iri = ind.getIRI().toString();
        Set<String> types = direct ? snap.directTypesOf(iri) : snap.allTypesOf(iri);
        OWLClassNodeSet out = buildClassNodeSet(snap, types, false);
        if (!direct || types.isEmpty()) {
            out.addNode(getTopClassNode());
        }
        return out;
    }

    @Nonnull
    @Override
    public NodeSet<OWLNamedIndividual> getInstances(@Nonnull OWLClassExpression ce, boolean direct)
            throws InconsistentOntologyException, ClassExpressionNotInProfileException,
                   FreshEntitiesException, ReasonerInterruptedException, TimeOutException {
        IndexedSnapshot snap = ensureConsistentSnapshot(true);
        if (ce.isOWLNothing() || ce.isAnonymous()) {
            return new OWLNamedIndividualNodeSet();
        }
        if (ce.isOWLThing()) {
            return buildIndividualNodeSet(snap, snap.individuals);
        }
        String clsIri = ce.asOWLClass().getIRI().toString();
        Set<String> matches = new LinkedHashSet<>();
        if (direct) {
            Set<String> eqs = snap.equivalentsOf(clsIri);
            for (String ind : snap.individuals) {
                for (String dt : snap.directTypesOf(ind)) {
                    if (eqs.contains(dt)) {
                        matches.add(ind);
                        break;
                    }
                }
            }
        } else {
            for (String ind : snap.individuals) {
                if (snap.allTypesOf(ind).contains(clsIri)) {
                    matches.add(ind);
                }
            }
        }
        return buildIndividualNodeSet(snap, matches);
    }

    @Nonnull
    @Override
    public NodeSet<OWLNamedIndividual> getObjectPropertyValues(
            @Nonnull OWLNamedIndividual ind,
            @Nonnull OWLObjectPropertyExpression pe)
            throws InconsistentOntologyException, FreshEntitiesException,
                   ReasonerInterruptedException, TimeOutException {
        ensureConsistentSnapshot(false);
        return new OWLNamedIndividualNodeSet();
    }

    @Nonnull
    @Override
    public Set<OWLLiteral> getDataPropertyValues(
            @Nonnull OWLNamedIndividual ind,
            @Nonnull OWLDataProperty pe)
            throws InconsistentOntologyException, FreshEntitiesException,
                   ReasonerInterruptedException, TimeOutException {
        ensureConsistentSnapshot(false);
        return Collections.emptySet();
    }

    @Nonnull
    @Override
    public Node<OWLNamedIndividual> getSameIndividuals(@Nonnull OWLNamedIndividual ind)
            throws InconsistentOntologyException, FreshEntitiesException,
                   ReasonerInterruptedException, TimeOutException {
        IndexedSnapshot snap = ensureConsistentSnapshot(true);
        String iri = ind.getIRI().toString();
        Set<OWLNamedIndividual> group = new LinkedHashSet<>();
        group.add(ind);
        for (String other : snap.sameIndividuals.getOrDefault(iri, Collections.emptySet())) {
            group.add(df.getOWLNamedIndividual(IRI.create(other)));
        }
        return new OWLNamedIndividualNode(group);
    }

    @Nonnull
    @Override
    public NodeSet<OWLNamedIndividual> getDifferentIndividuals(@Nonnull OWLNamedIndividual ind)
            throws InconsistentOntologyException, FreshEntitiesException,
                   ReasonerInterruptedException, TimeOutException {
        IndexedSnapshot snap = ensureConsistentSnapshot(true);
        String iri = ind.getIRI().toString();
        Set<String> diffs = snap.differentIndividuals.getOrDefault(iri, Collections.emptySet());
        return buildIndividualNodeSet(snap, diffs);
    }

    // --------------------------------------------------- Subprocess & caching

    private IndexedSnapshot ensureConsistentSnapshot(boolean needRealize) {
        IndexedSnapshot snap = ensureSnapshot(needRealize);
        if (!snap.consistent) {
            throw new InconsistentOntologyException();
        }
        return snap;
    }

    private synchronized IndexedSnapshot ensureSnapshot(boolean needRealize) {
        if (snapshot != null && (!needRealize || realized)) {
            return snapshot;
        }
        interrupted.set(false);
        Path tmpFile = null;
        try {
            tmpFile = exportMergedOntologyOfn();
            String bin = resolveSroiqBinary();
            List<String> cmd = new ArrayList<>();
            cmd.add(bin);
            cmd.add("protege-snapshot");
            cmd.add(tmpFile.toAbsolutePath().toString());
            if (needRealize) {
                cmd.add("--realize");
            }

            ProcessBuilder pb = new ProcessBuilder(cmd);
            pb.redirectErrorStream(false);
            Process proc = pb.start();
            activeProcess = proc;

            StringBuilder stdout = new StringBuilder();
            StringBuilder stderr = new StringBuilder();
            Thread errReader = new Thread(() -> readStream(proc.getErrorStream(), stderr), "sroiq-stderr");
            errReader.setDaemon(true);
            errReader.start();

            readStream(proc.getInputStream(), stdout);

            long timeoutSec = resolveTimeoutSeconds();
            boolean finished = proc.waitFor(timeoutSec, TimeUnit.SECONDS);
            errReader.join(2000);
            activeProcess = null;

            if (interrupted.get()) {
                throw new ReasonerInterruptedException("SROIQ reasoning interrupted");
            }
            if (!finished) {
                proc.destroyForcibly();
                throw new TimeOutException();
            }
            if (proc.exitValue() != 0) {
                throw new ReasonerInternalException(
                        "sroiq CLI exited with status " + proc.exitValue() + ": " + stderr.toString().trim());
            }

            RawSnapshot raw = GSON.fromJson(stdout.toString(), RawSnapshot.class);
            if (raw == null) {
                throw new ReasonerInternalException("sroiq CLI returned empty JSON snapshot");
            }
            snapshot = new IndexedSnapshot(raw);
            realized = needRealize;
            return snapshot;
        } catch (ReasonerInterruptedException | TimeOutException | ReasonerInternalException e) {
            throw e;
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
            throw new ReasonerInterruptedException("Interrupted while waiting for sroiq CLI");
        } catch (IOException | OWLOntologyCreationException | OWLOntologyStorageException e) {
            throw new ReasonerInternalException("Failed to invoke sroiq CLI: " + e.getMessage(), e);
        } finally {
            activeProcess = null;
            if (tmpFile != null) {
                try {
                    Files.deleteIfExists(tmpFile);
                } catch (IOException ignored) {
                }
            }
        }
    }

    private Path exportMergedOntologyOfn()
            throws IOException, OWLOntologyCreationException, OWLOntologyStorageException {
        OWLOntologyManager tmpMgr = OWLManager.createOWLOntologyManager();
        OWLOntology merged = tmpMgr.createOntology();
        for (OWLOntology ont : getRootOntology().getImportsClosure()) {
            tmpMgr.addAxioms(merged, ont.getAxioms());
        }
        Path tmp = Files.createTempFile("sroiq-protege-", ".ofn");
        try (OutputStream out = new FileOutputStream(tmp.toFile())) {
            tmpMgr.saveOntology(merged, new FunctionalSyntaxDocumentFormat(), out);
        }
        return tmp;
    }

    private static void readStream(java.io.InputStream in, StringBuilder target) {
        try (BufferedReader reader = new BufferedReader(new InputStreamReader(in, StandardCharsets.UTF_8))) {
            String line;
            while ((line = reader.readLine()) != null) {
                target.append(line).append('\n');
            }
        } catch (IOException ignored) {
        }
    }

    private static String resolveSroiqBinary() {
        String prop = System.getProperty("sroiq.bin");
        if (prop != null && !prop.trim().isEmpty()) {
            return prop.trim();
        }
        String env = System.getenv("SROIQ_BIN");
        if (env != null && !env.trim().isEmpty()) {
            return env.trim();
        }
        boolean isWindows = System.getProperty("os.name", "").toLowerCase().contains("win");
        String exe = isWindows ? "sroiq.exe" : "sroiq";
        List<Path> candidates = Arrays.asList(
                Paths.get(System.getProperty("user.home", ""), ".sroiq", "bin", exe),
                Paths.get(System.getProperty("user.home", ""), ".cargo", "bin", exe),
                Paths.get("/opt/homebrew/bin", exe),
                Paths.get("/usr/local/bin", exe),
                Paths.get("/usr/bin", exe));
        for (Path p : candidates) {
            File f = p.toFile();
            if (f.isFile() && f.canExecute()) {
                return f.getAbsolutePath();
            }
        }
        return exe;
    }

    private static long resolveTimeoutSeconds() {
        String raw = System.getProperty("sroiq.timeout.seconds");
        if (raw == null || raw.trim().isEmpty()) {
            raw = System.getenv("SROIQ_TIMEOUT_SECONDS");
        }
        if (raw != null && !raw.trim().isEmpty()) {
            try {
                long parsed = Long.parseLong(raw.trim());
                if (parsed > 0) {
                    return parsed;
                }
            } catch (NumberFormatException ignored) {
            }
        }
        return 300L;
    }

    // --------------------------------------------------- NodeSet builders

    private OWLClassNodeSet buildClassNodeSet(
            IndexedSnapshot snap, Set<String> iris, boolean includeBottom) {
        OWLClassNodeSet set = new OWLClassNodeSet();
        Set<String> seen = new HashSet<>();
        for (String iri : iris) {
            if (snap.unsatisfiable.contains(iri) || !seen.add(iri)) {
                continue;
            }
            Set<String> eqs = snap.equivalentsOf(iri);
            seen.addAll(eqs);
            Set<OWLClass> clsSet = new LinkedHashSet<>();
            for (String m : eqs) {
                clsSet.add(df.getOWLClass(IRI.create(m)));
            }
            set.addNode(new OWLClassNode(clsSet));
        }
        if (includeBottom) {
            set.addNode(getBottomClassNode());
        }
        return set;
    }

    private OWLObjectPropertyNodeSet buildObjectPropNodeSet(
            IndexedSnapshot snap, Set<String> iris, boolean includeBottom) {
        OWLObjectPropertyNodeSet set = new OWLObjectPropertyNodeSet();
        Set<String> seen = new HashSet<>();
        for (String iri : iris) {
            if (!seen.add(iri)) {
                continue;
            }
            Set<String> eqs = snap.equivalentObjPropsOf(iri);
            seen.addAll(eqs);
            Set<OWLObjectPropertyExpression> props = new LinkedHashSet<>();
            for (String m : eqs) {
                props.add(df.getOWLObjectProperty(IRI.create(m)));
            }
            set.addNode(new OWLObjectPropertyNode(props));
        }
        if (includeBottom) {
            set.addNode(getBottomObjectPropertyNode());
        }
        return set;
    }

    private OWLDataPropertyNodeSet buildDataPropNodeSet(
            IndexedSnapshot snap, Set<String> iris, boolean includeBottom) {
        OWLDataPropertyNodeSet set = new OWLDataPropertyNodeSet();
        Set<String> seen = new HashSet<>();
        for (String iri : iris) {
            if (!seen.add(iri)) {
                continue;
            }
            Set<String> eqs = snap.equivalentDataPropsOf(iri);
            seen.addAll(eqs);
            Set<OWLDataProperty> props = new LinkedHashSet<>();
            for (String m : eqs) {
                props.add(df.getOWLDataProperty(IRI.create(m)));
            }
            set.addNode(new OWLDataPropertyNode(props));
        }
        if (includeBottom) {
            set.addNode(getBottomDataPropertyNode());
        }
        return set;
    }

    private OWLNamedIndividualNodeSet buildIndividualNodeSet(IndexedSnapshot snap, Set<String> iris) {
        OWLNamedIndividualNodeSet set = new OWLNamedIndividualNodeSet();
        Set<String> seen = new HashSet<>();
        for (String iri : iris) {
            if (!seen.add(iri)) {
                continue;
            }
            Set<OWLNamedIndividual> group = new LinkedHashSet<>();
            group.add(df.getOWLNamedIndividual(IRI.create(iri)));
            for (String same : snap.sameIndividuals.getOrDefault(iri, Collections.emptySet())) {
                seen.add(same);
                group.add(df.getOWLNamedIndividual(IRI.create(same)));
            }
            set.addNode(new OWLNamedIndividualNode(group));
        }
        return set;
    }

    // --------------------------------------------------- JSON DTO & index

    private static final class RawSnapshot {
        boolean consistent;
        List<String> classes = Collections.emptyList();
        @SerializedName("direct_subsumptions")
        List<List<String>> directSubsumptions = Collections.emptyList();
        @SerializedName("equivalence_classes")
        List<List<String>> equivalenceClasses = Collections.emptyList();
        List<String> unsatisfiable = Collections.emptyList();
        @SerializedName("object_properties")
        List<String> objectProperties = Collections.emptyList();
        @SerializedName("sub_object_properties")
        List<List<String>> subObjectProperties = Collections.emptyList();
        @SerializedName("equivalent_object_properties")
        List<List<String>> equivalentObjectProperties = Collections.emptyList();
        @SerializedName("inverse_object_properties")
        List<List<String>> inverseObjectProperties = Collections.emptyList();
        @SerializedName("data_properties")
        List<String> dataProperties = Collections.emptyList();
        @SerializedName("sub_data_properties")
        List<List<String>> subDataProperties = Collections.emptyList();
        @SerializedName("equivalent_data_properties")
        List<List<String>> equivalentDataProperties = Collections.emptyList();
        List<String> individuals = Collections.emptyList();
        @SerializedName("direct_types")
        Map<String, List<String>> directTypes = Collections.emptyMap();
        @SerializedName("same_individuals")
        Map<String, List<String>> sameIndividuals = Collections.emptyMap();
        @SerializedName("different_individuals")
        Map<String, List<String>> differentIndividuals = Collections.emptyMap();
    }

    private static final class IndexedSnapshot {
        final boolean consistent;
        final Set<String> classes;
        final Set<String> unsatisfiable;
        final Map<String, Set<String>> directSupers = new HashMap<>();
        final Map<String, Set<String>> directSubs = new HashMap<>();
        final Map<String, Set<String>> equivalents = new HashMap<>();

        final Set<String> objectProperties;
        final Map<String, Set<String>> directSuperObj = new HashMap<>();
        final Map<String, Set<String>> directSubObj = new HashMap<>();
        final Map<String, Set<String>> eqObj = new HashMap<>();
        final Map<String, Set<String>> inversesByObjProp = new HashMap<>();

        final Set<String> dataProperties;
        final Map<String, Set<String>> directSuperData = new HashMap<>();
        final Map<String, Set<String>> directSubData = new HashMap<>();
        final Map<String, Set<String>> eqData = new HashMap<>();

        final Set<String> individuals;
        final Map<String, Set<String>> directTypes = new HashMap<>();
        final Map<String, Set<String>> sameIndividuals = new HashMap<>();
        final Map<String, Set<String>> differentIndividuals = new HashMap<>();

        IndexedSnapshot(RawSnapshot raw) {
            this.consistent = raw.consistent;
            this.classes = new LinkedHashSet<>(nullSafe(raw.classes));
            this.unsatisfiable = new LinkedHashSet<>(nullSafe(raw.unsatisfiable));
            for (List<String> pair : nullSafe(raw.directSubsumptions)) {
                if (pair.size() == 2) {
                    directSupers.computeIfAbsent(pair.get(0), k -> new LinkedHashSet<>()).add(pair.get(1));
                    directSubs.computeIfAbsent(pair.get(1), k -> new LinkedHashSet<>()).add(pair.get(0));
                }
            }
            for (List<String> group : nullSafe(raw.equivalenceClasses)) {
                Set<String> set = new LinkedHashSet<>(group);
                for (String m : set) {
                    equivalents.put(m, set);
                }
            }

            this.objectProperties = new LinkedHashSet<>(nullSafe(raw.objectProperties));
            for (List<String> pair : nullSafe(raw.subObjectProperties)) {
                if (pair.size() == 2) {
                    directSuperObj.computeIfAbsent(pair.get(0), k -> new LinkedHashSet<>()).add(pair.get(1));
                    directSubObj.computeIfAbsent(pair.get(1), k -> new LinkedHashSet<>()).add(pair.get(0));
                }
            }
            for (List<String> group : nullSafe(raw.equivalentObjectProperties)) {
                Set<String> set = new LinkedHashSet<>(group);
                for (String m : set) {
                    eqObj.put(m, set);
                }
            }
            for (List<String> pair : nullSafe(raw.inverseObjectProperties)) {
                if (pair.size() == 2) {
                    inversesByObjProp.computeIfAbsent(pair.get(0), k -> new LinkedHashSet<>()).add(pair.get(1));
                }
            }

            this.dataProperties = new LinkedHashSet<>(nullSafe(raw.dataProperties));
            for (List<String> pair : nullSafe(raw.subDataProperties)) {
                if (pair.size() == 2) {
                    directSuperData.computeIfAbsent(pair.get(0), k -> new LinkedHashSet<>()).add(pair.get(1));
                    directSubData.computeIfAbsent(pair.get(1), k -> new LinkedHashSet<>()).add(pair.get(0));
                }
            }
            for (List<String> group : nullSafe(raw.equivalentDataProperties)) {
                Set<String> set = new LinkedHashSet<>(group);
                for (String m : set) {
                    eqData.put(m, set);
                }
            }

            this.individuals = new LinkedHashSet<>(nullSafe(raw.individuals));
            if (raw.directTypes != null) {
                for (Map.Entry<String, List<String>> e : raw.directTypes.entrySet()) {
                    directTypes.put(e.getKey(), new LinkedHashSet<>(nullSafe(e.getValue())));
                }
            }
            if (raw.sameIndividuals != null) {
                for (Map.Entry<String, List<String>> e : raw.sameIndividuals.entrySet()) {
                    sameIndividuals.put(e.getKey(), new LinkedHashSet<>(nullSafe(e.getValue())));
                }
            }
            if (raw.differentIndividuals != null) {
                for (Map.Entry<String, List<String>> e : raw.differentIndividuals.entrySet()) {
                    differentIndividuals.put(e.getKey(), new LinkedHashSet<>(nullSafe(e.getValue())));
                }
            }
        }

        private static <T> List<T> nullSafe(List<T> list) {
            return list == null ? Collections.emptyList() : list;
        }

        Set<String> equivalentsOf(String iri) {
            return equivalents.getOrDefault(iri, Collections.singleton(iri));
        }

        Set<String> directSuperClasses(String iri) {
            Set<String> out = new LinkedHashSet<>();
            Set<String> eqs = equivalentsOf(iri);
            for (String m : eqs) {
                for (String sup : directSupers.getOrDefault(m, Collections.emptySet())) {
                    if (!eqs.contains(sup)) {
                        out.add(sup);
                    }
                }
            }
            return out;
        }

        Set<String> directSubClasses(String iri) {
            Set<String> out = new LinkedHashSet<>();
            Set<String> eqs = equivalentsOf(iri);
            for (String m : eqs) {
                for (String sub : directSubs.getOrDefault(m, Collections.emptySet())) {
                    if (!eqs.contains(sub) && !unsatisfiable.contains(sub)) {
                        out.add(sub);
                    }
                }
            }
            return out;
        }

        Set<String> allSuperClasses(String iri) {
            return bfs(iri, directSupers, equivalents, false);
        }

        Set<String> allSubClasses(String iri) {
            return bfs(iri, directSubs, equivalents, true);
        }

        boolean isSubClassOf(String sub, String sup) {
            if (sub.equals(sup) || unsatisfiable.contains(sub) || equivalentsOf(sub).contains(sup)) {
                return true;
            }
            return allSuperClasses(sub).contains(sup);
        }

        Set<String> topLevelSubClasses(boolean direct) {
            Set<String> out = new LinkedHashSet<>();
            for (String c : classes) {
                if (unsatisfiable.contains(c)) {
                    continue;
                }
                if (!direct || directSuperClasses(c).isEmpty()) {
                    out.add(c);
                }
            }
            return out;
        }

        Set<String> bottomLevelSuperClasses(boolean direct) {
            Set<String> out = new LinkedHashSet<>();
            for (String c : classes) {
                if (unsatisfiable.contains(c)) {
                    continue;
                }
                if (!direct || directSubClasses(c).isEmpty()) {
                    out.add(c);
                }
            }
            return out;
        }

        Set<String> equivalentObjPropsOf(String iri) {
            return eqObj.getOrDefault(iri, Collections.singleton(iri));
        }

        Set<String> directSuperObjProps(String iri) {
            return directSuperObj.getOrDefault(iri, Collections.emptySet());
        }

        Set<String> directSubObjProps(String iri) {
            return directSubObj.getOrDefault(iri, Collections.emptySet());
        }

        Set<String> allSuperObjProps(String iri) {
            return bfs(iri, directSuperObj, eqObj, false);
        }

        Set<String> allSubObjProps(String iri) {
            return bfs(iri, directSubObj, eqObj, false);
        }

        Set<String> topLevelObjectProperties() {
            Set<String> out = new LinkedHashSet<>();
            for (String p : objectProperties) {
                if (directSuperObjProps(p).isEmpty()) {
                    out.add(p);
                }
            }
            return out;
        }

        Set<String> equivalentDataPropsOf(String iri) {
            return eqData.getOrDefault(iri, Collections.singleton(iri));
        }

        Set<String> directSuperDataProps(String iri) {
            return directSuperData.getOrDefault(iri, Collections.emptySet());
        }

        Set<String> directSubDataProps(String iri) {
            return directSubData.getOrDefault(iri, Collections.emptySet());
        }

        Set<String> allSuperDataProps(String iri) {
            return bfs(iri, directSuperData, eqData, false);
        }

        Set<String> allSubDataProps(String iri) {
            return bfs(iri, directSubData, eqData, false);
        }

        Set<String> topLevelDataProperties() {
            Set<String> out = new LinkedHashSet<>();
            for (String p : dataProperties) {
                if (directSuperDataProps(p).isEmpty()) {
                    out.add(p);
                }
            }
            return out;
        }

        Set<String> directTypesOf(String indIri) {
            return directTypes.getOrDefault(indIri, Collections.emptySet());
        }

        Set<String> allTypesOf(String indIri) {
            Set<String> all = new LinkedHashSet<>();
            for (String dt : directTypesOf(indIri)) {
                all.addAll(equivalentsOf(dt));
                all.addAll(allSuperClasses(dt));
            }
            return all;
        }

        private Set<String> bfs(
                String start,
                Map<String, Set<String>> edges,
                Map<String, Set<String>> eqMap,
                boolean skipUnsat) {
            Set<String> startEq = eqMap.getOrDefault(start, Collections.singleton(start));
            Set<String> visited = new LinkedHashSet<>();
            Deque<String> queue = new ArrayDeque<>();
            for (String s : startEq) {
                for (String n : edges.getOrDefault(s, Collections.emptySet())) {
                    if (!startEq.contains(n) && (!skipUnsat || !unsatisfiable.contains(n)) && visited.add(n)) {
                        queue.addLast(n);
                    }
                }
            }
            while (!queue.isEmpty()) {
                String cur = queue.removeFirst();
                for (String eq : eqMap.getOrDefault(cur, Collections.singleton(cur))) {
                    if (!startEq.contains(eq) && (!skipUnsat || !unsatisfiable.contains(eq)) && visited.add(eq)) {
                        queue.addLast(eq);
                    }
                }
                for (String n : edges.getOrDefault(cur, Collections.emptySet())) {
                    if (!startEq.contains(n) && (!skipUnsat || !unsatisfiable.contains(n)) && visited.add(n)) {
                        queue.addLast(n);
                    }
                }
            }
            return visited;
        }
    }
}
