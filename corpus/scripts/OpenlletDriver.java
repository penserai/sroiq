// OpenlletDriver — produces the canonical fixture format from an
// ontology file via Openllet (the maintained Pellet 2.x fork — same
// tableau algorithm lineage as the now-proprietary Pellet, ported to
// OWLAPI 5). Mirrors HermitDriver.java's stdout format exactly so
// outputs diff cleanly; phase timings go to stderr.
//
// Build (after download-openllet.sh):
//   javac -cp '.openllet/*' OpenlletDriver.java -d .openllet/
//
// Run:
//   java -cp '.openllet/*:.openllet' OpenlletDriver <ontology>

import java.io.File;
import java.util.ArrayList;
import java.util.Arrays;
import java.nio.charset.StandardCharsets;
import java.util.List;

import openllet.owlapi.OpenlletReasonerFactory;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.IRI;
import org.semanticweb.owlapi.model.OWLClass;
import org.semanticweb.owlapi.model.OWLEntity;
import org.semanticweb.owlapi.model.OWLNamedIndividual;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyManager;
import org.semanticweb.owlapi.reasoner.InferenceType;
import org.semanticweb.owlapi.reasoner.Node;
import org.semanticweb.owlapi.reasoner.NodeSet;
import org.semanticweb.owlapi.reasoner.OWLReasoner;

public final class OpenlletDriver {

    public static void main(String[] args) throws Exception {
        if (args.length != 1) {
            System.err.println("usage: OpenlletDriver <ontology>");
            System.exit(2);
        }

        long t0 = System.nanoTime();
        File input = new File(args[0]);
        OWLOntologyManager mgr = OWLManager.createOWLOntologyManager();
        OWLOntology ont = mgr.loadOntologyFromOntologyDocument(input);
        long tParse = System.nanoTime();

        OWLReasoner reasoner = OpenlletReasonerFactory.getInstance().createReasoner(ont);
        StringBuilder out = new StringBuilder();

        // ---------------------------------------------- [consistency]
        boolean consistent = reasoner.isConsistent();
        long tConsistent = System.nanoTime();
        if (consistent) {
            reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);
        }
        long tClassify = System.nanoTime();
        System.err.printf(
            "timings: parse=%.2fs consistency=%.2fs classify=%.2fs%n",
            (tParse - t0) / 1e9,
            (tConsistent - tParse) / 1e9,
            (tClassify - tConsistent) / 1e9);

        out.append("[consistency]\n");
        out.append(consistent ? "consistent" : "inconsistent").append('\n');
        out.append('\n');

        // ---------------------------------------------- [unsatisfiable]
        out.append("[unsatisfiable]\n");
        if (consistent) {
            List<String> unsat = new ArrayList<>();
            for (OWLClass c : ont.getClassesInSignature()) {
                if (c.isOWLNothing() || c.isOWLThing()) continue;
                if (!reasoner.isSatisfiable(c)) {
                    unsat.add(fullIri(c));
                }
            }
            sortFacts(unsat);
            for (String s : unsat) out.append(s).append('\n');
        }
        out.append('\n');

        // ---------------------------------------------- [subsumptions]
        out.append("[subsumptions]\n");
        if (consistent) {
            List<String> subs = new ArrayList<>();
            for (OWLClass c : ont.getClassesInSignature()) {
                if (c.isOWLNothing() || c.isOWLThing()) continue;
                if (!reasoner.isSatisfiable(c)) continue; // unsat handled above
                for (OWLClass equivalent : reasoner.getEquivalentClasses(c).getEntities()) {
                    if (!equivalent.equals(c) && !equivalent.isOWLNothing() && !equivalent.isOWLThing()) {
                        subs.add(fullIri(c) + " " + fullIri(equivalent));
                    }
                }
                NodeSet<OWLClass> superNodes = reasoner.getSuperClasses(c, /*direct*/ true);
                for (Node<OWLClass> superNode : superNodes) {
                    for (OWLClass sup : superNode.getEntitiesMinusTop()) {
                        if (sup.isOWLNothing()) continue;
                        subs.add(fullIri(c) + " " + fullIri(sup));
                    }
                }
            }
            sortFacts(subs);
            for (String s : subs) out.append(s).append('\n');
        }
        out.append('\n');

        // ---------------------------------------------- [realization]
        out.append("[realization]\n");
        if (consistent) {
            List<String> real = new ArrayList<>();
            for (OWLNamedIndividual ind : ont.getIndividualsInSignature()) {
                NodeSet<OWLClass> typeNodes = reasoner.getTypes(ind, /*direct*/ true);
                for (Node<OWLClass> typeNode : typeNodes) {
                    for (OWLClass c : typeNode.getEntitiesMinusTop()) {
                        if (c.isOWLNothing()) continue;
                        real.add(fullIri(c) + " " + fullIri(ind));
                    }
                }
            }
            sortFacts(real);
            for (String s : real) out.append(s).append('\n');
        }

        System.out.print(out);
        reasoner.dispose();
    }

    /**
     * Match Rust string ordering even for supplementary Unicode IRIs.
     */
    private static void sortFacts(List<String> facts) {
        facts.sort((a, b) -> Arrays.compareUnsigned(
            a.getBytes(StandardCharsets.UTF_8), b.getBytes(StandardCharsets.UTF_8)));
    }

    private static String fullIri(OWLEntity e) {
        return e.getIRI().toString();
    }
}
