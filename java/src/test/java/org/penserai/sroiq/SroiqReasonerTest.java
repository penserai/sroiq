package org.penserai.sroiq;

import static org.junit.jupiter.api.Assertions.*;

import java.util.List;
import java.util.Map;
import java.util.Optional;
import org.junit.jupiter.api.Test;

class SroiqReasonerTest {
    private static final String NS = "http://example.org/family#";
    private static final String FAMILY_OFN =
            "Prefix(:=<http://example.org/family#>)\n"
                    + "Ontology(<http://example.org/family>\n"
                    + "  Declaration(Class(:Animal))\n"
                    + "  Declaration(Class(:Mammal))\n"
                    + "  Declaration(Class(:Dog))\n"
                    + "  Declaration(Class(:Cat))\n"
                    + "  Declaration(NamedIndividual(:fido))\n"
                    + "  SubClassOf(:Mammal :Animal)\n"
                    + "  SubClassOf(:Dog :Mammal)\n"
                    + "  DisjointClasses(:Dog :Cat)\n"
                    + "  ClassAssertion(:Dog :fido)\n"
                    + ")\n";

    @Test
    void fullReasoningPipelineOverJni() {
        assertFalse(SroiqReasoner.version().isBlank());

        try (SroiqReasoner reasoner = SroiqReasoner.fromOfn(FAMILY_OFN)) {
            assertTrue(reasoner.isConsistent());

            ClassificationResult hierarchy = reasoner.classify();
            assertTrue(hierarchy.isConsistent());
            assertTrue(hierarchy.isSubclass(NS + "Dog", NS + "Animal"));
            assertFalse(hierarchy.isSubclass(NS + "Dog", NS + "Cat"));
            assertTrue(reasoner.isSubclass(NS + "Dog", NS + "Animal"));

            RealizationResult realization = reasoner.realize();
            assertTrue(realization.isConsistent());
            assertTrue(realization.getDirectTypes(NS + "fido").contains(NS + "Dog"));
            assertEquals(List.of(NS + "fido"), reasoner.instances(NS + "Animal"));

            List<Map<String, String>> rows = reasoner.querySelect(
                    "PREFIX : <http://example.org/family#> SELECT ?x WHERE { ?x a :Animal }");
            assertEquals(1, rows.size());
            assertEquals(NS + "fido", rows.get(0).get("x"));
            assertTrue(reasoner.queryAsk(
                    "PREFIX : <http://example.org/family#> ASK { :fido a :Animal }"));

            List<List<String>> justifications = reasoner.justifySubsumption(NS + "Dog", NS + "Animal");
            assertFalse(justifications.isEmpty());
            assertEquals(2, justifications.get(0).size());

            Optional<String> proof = reasoner.exportLean4Subsumption(
                    NS + "Dog", NS + "Animal", "dog_is_animal");
            assertTrue(proof.isPresent());
            assertTrue(proof.get().contains("theorem dog_is_animal"));
            assertFalse(proof.get().contains("sorry"));
        }
    }

    @Test
    void inconsistentOntologyAndDoubleCloseSafety() {
        String inconsistentOfn =
                "Prefix(:=<http://ex/>)\n"
                        + "Ontology(<http://ex/inconsistent>\n"
                        + "  DisjointClasses(:A :B)\n"
                        + "  ClassAssertion(:A :x)\n"
                        + "  ClassAssertion(:B :x)\n"
                        + ")\n";
        SroiqReasoner reasoner = SroiqReasoner.fromOfn(inconsistentOfn);
        assertFalse(reasoner.isConsistent());
        Optional<String> proof = reasoner.exportLean4Inconsistency("ab_clash");
        assertTrue(proof.isPresent());
        assertTrue(proof.get().contains("theorem ab_clash"));
        assertFalse(proof.get().contains("sorry"));

        reasoner.close();
        reasoner.close(); // idempotent
        assertThrows(IllegalStateException.class, reasoner::isConsistent);
    }
}
