// OwlToOfn — convert any OWLAPI-readable ontology format (OWL/XML,
// RDF/XML, Turtle, Manchester, etc.) to OWL Functional Syntax (OFN),
// the format our `sroiq-io` parser consumes.
//
// Build:
//   javac -cp .hermit/HermiT.jar:.hermit/owlapi.jar:... OwlToOfn.java -d .hermit/
//
// Run:
//   java -cp ... OwlToOfn input.owl output.ofn

import java.io.File;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.formats.FunctionalSyntaxDocumentFormat;
import org.semanticweb.owlapi.model.IRI;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyManager;

public final class OwlToOfn {
    public static void main(String[] args) throws Exception {
        if (args.length != 2) {
            System.err.println("usage: OwlToOfn <input.{owl,ttl,...}> <output.ofn>");
            System.exit(2);
        }
        File input = new File(args[0]);
        File output = new File(args[1]);
        long start = System.currentTimeMillis();
        OWLOntologyManager mgr = OWLManager.createOWLOntologyManager();
        OWLOntology ont = mgr.loadOntologyFromOntologyDocument(input);
        long loaded = System.currentTimeMillis();
        mgr.saveOntology(ont, new FunctionalSyntaxDocumentFormat(), IRI.create(output.toURI()));
        long saved = System.currentTimeMillis();
        System.err.printf(
            "loaded %s in %d ms; wrote %s in %d ms (%d axioms, %d classes)%n",
            input.getName(),
            loaded - start,
            output.getName(),
            saved - loaded,
            ont.getAxiomCount(),
            ont.getClassesInSignature().size()
        );
    }
}
