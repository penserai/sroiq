package org.penserai.sroiq.examples;

import java.nio.file.Path;
import java.util.List;
import java.util.Map;
import org.penserai.sroiq.ClassificationResult;
import org.penserai.sroiq.SroiqReasoner;

/** End-to-end JVM example invoking the SROIQ OWL 2 DL reasoner in-process via JNI. */
public final class FamilyExample {
    private static final String NS = "http://example.org/family#";

    public static void main(String[] args) {
        Path ontologyPath = args.length > 0
                ? Path.of(args[0])
                : Path.of("../ontologies/family.ofn").toAbsolutePath().normalize();

        System.out.println("sroiq-jni version: " + SroiqReasoner.version());

        try (SroiqReasoner reasoner = SroiqReasoner.fromFile(ontologyPath)) {
            // 1. Consistency & Classification
            if (!reasoner.isConsistent()) {
                throw new AssertionError("expected ontology to be consistent");
            }
            ClassificationResult hierarchy = reasoner.classify();
            System.out.println("Direct subsumptions:");
            for (List<String> pair : hierarchy.getDirectSubsumptions()) {
                System.out.println("  " + pair.get(0) + " ⊑ " + pair.get(1));
            }
            if (!hierarchy.isSubclass(NS + "Dog", NS + "Animal")) {
                throw new AssertionError("expected Dog ⊑ Animal");
            }

            // 2. Realization (infers :alice a :PetOwner via existential restriction)
            List<String> owners = reasoner.instances(NS + "PetOwner");
            System.out.println("Inferred PetOwners: " + owners);
            if (!owners.contains(NS + "alice")) {
                throw new AssertionError("expected alice to be inferred as PetOwner");
            }

            // 3. SPARQL 1.1 entailment query
            List<Map<String, String>> rows = reasoner.querySelect(
                    "PREFIX : <http://example.org/family#> "
                            + "SELECT ?owner ?pet WHERE { ?owner a :PetOwner ; :ownsPet ?pet . ?pet a :Animal }");
            System.out.println("SPARQL 1.1 matches (" + rows.size() + "): " + rows);
            if (rows.size() != 1 || !(NS + "alice").equals(rows.get(0).get("owner"))) {
                throw new AssertionError("unexpected SPARQL rows: " + rows);
            }

            // 4. Minimal justification
            List<List<String>> justifications = reasoner.justifySubsumption(NS + "Dog", NS + "Animal");
            System.out.println("Minimal justification for Dog ⊑ Animal:");
            for (String axiom : justifications.get(0)) {
                System.out.println("  " + axiom);
            }

            // 5. Zero-sorry Lean 4 proof export
            String proof = reasoner
                    .exportLean4Subsumption(NS + "Dog", NS + "Animal", "dog_is_animal")
                    .orElseThrow(() -> new AssertionError("expected Lean 4 proof"));
            if (proof.contains("sorry")) {
                throw new AssertionError("unexpected sorry in Lean 4 proof");
            }
            System.out.println("Exported Lean 4 proof (" + proof.length() + " bytes):\n" + proof);
        }
    }
}
