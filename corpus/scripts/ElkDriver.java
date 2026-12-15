// ElkDriver — produces the canonical fixture format from an .ofn file
// using ELK as the reasoner. Mirrors HermitDriver's output format
// byte-for-byte so the bench harness can substitute one reasoner for
// the other transparently.
//
// ELK is an EL-profile reasoner. On non-EL inputs (e.g. pizza, which
// uses ∀ and disjunction), it produces a partial classification —
// timings are still meaningful but the hierarchy may be incomplete.
//
// Build:
//   javac -cp .hermit/HermiT.jar:.hermit/owlapi.jar:.hermit/elk-owlapi.jar ElkDriver.java -d .hermit/
//
// Run:
//   java -cp .hermit/HermiT.jar:.hermit/owlapi.jar:.hermit/elk-owlapi.jar:.hermit/ ElkDriver <ontology.ofn>

import java.io.File;
import java.util.ArrayList;
import java.util.Arrays;
import java.nio.charset.StandardCharsets;
import java.util.List;

import org.semanticweb.elk.owlapi.ElkReasonerFactory;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.IRI;
import org.semanticweb.owlapi.model.OWLClass;
import org.semanticweb.owlapi.model.OWLEntity;
import org.semanticweb.owlapi.model.OWLNamedIndividual;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyManager;
import org.semanticweb.owlapi.reasoner.Node;
import org.semanticweb.owlapi.reasoner.NodeSet;
import org.semanticweb.owlapi.reasoner.OWLReasoner;

public final class ElkDriver {

    public static void main(String[] args) throws Exception {
        if (args.length != 1) {
            System.err.println("usage: ElkDriver <ontology.ofn>");
            System.exit(2);
        }

        File input = new File(args[0]);
        OWLOntologyManager mgr = OWLManager.createOWLOntologyManager();
        OWLOntology ont = mgr.loadOntologyFromOntologyDocument(input);

        OWLReasoner reasoner = new ElkReasonerFactory().createReasoner(ont);
        StringBuilder out = new StringBuilder();

        // ---------------------------------------------- [consistency]
        boolean consistent = reasoner.isConsistent();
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
                if (!reasoner.isSatisfiable(c)) continue;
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

    private static void sortFacts(List<String> facts) {
        facts.sort((a, b) -> Arrays.compareUnsigned(
            a.getBytes(StandardCharsets.UTF_8), b.getBytes(StandardCharsets.UTF_8)));
    }

    private static String fullIri(OWLEntity e) {
        return e.getIRI().toString();
    }
}
