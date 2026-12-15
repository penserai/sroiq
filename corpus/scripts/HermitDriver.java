// HermitDriver — produces the canonical fixture format from an .ofn file.
//
// Build:
//   javac -cp .hermit/HermiT.jar:.hermit/owlapi.jar HermitDriver.java -d .hermit/
//
// Run:
//   java -cp .hermit/HermiT.jar:.hermit/owlapi.jar:.hermit/ HermitDriver <ontology.ofn>
//
// Output goes to stdout in the format documented in corpus/README.md.

import java.io.File;
import java.util.ArrayList;
import java.util.Arrays;
import java.nio.charset.StandardCharsets;
import java.util.List;
import java.util.Set;

import org.semanticweb.HermiT.Reasoner;
import org.semanticweb.HermiT.ReasonerFactory;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.IRI;
import org.semanticweb.owlapi.model.OWLClass;
import org.semanticweb.owlapi.model.OWLEntity;
import org.semanticweb.owlapi.model.OWLNamedIndividual;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyManager;
import org.semanticweb.owlapi.reasoner.Node;
import org.semanticweb.owlapi.reasoner.NodeSet;

public final class HermitDriver {

    public static void main(String[] args) throws Exception {
        if (args.length != 1) {
            System.err.println("usage: HermitDriver <ontology.ofn>");
            System.exit(2);
        }

        File input = new File(args[0]);
        OWLOntologyManager mgr = OWLManager.createOWLOntologyManager();
        OWLOntology ont = mgr.loadOntologyFromOntologyDocument(input);

        Reasoner reasoner = (Reasoner) new ReasonerFactory().createReasoner(ont);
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
