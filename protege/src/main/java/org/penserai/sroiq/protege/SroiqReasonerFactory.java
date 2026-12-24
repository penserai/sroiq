package org.penserai.sroiq.protege;

import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.reasoner.BufferingMode;
import org.semanticweb.owlapi.reasoner.OWLReasoner;
import org.semanticweb.owlapi.reasoner.OWLReasonerConfiguration;
import org.semanticweb.owlapi.reasoner.OWLReasonerFactory;
import org.semanticweb.owlapi.reasoner.SimpleConfiguration;

import javax.annotation.Nonnull;

/**
 * Standard OWL API 4.5 {@link OWLReasonerFactory} creating {@link SroiqOWLReasoner} instances.
 */
public class SroiqReasonerFactory implements OWLReasonerFactory {

    public static final String REASONER_NAME = "SROIQ";

    @Nonnull
    @Override
    public String getReasonerName() {
        return REASONER_NAME;
    }

    @Nonnull
    @Override
    public OWLReasoner createNonBufferingReasoner(@Nonnull OWLOntology ontology) {
        return createNonBufferingReasoner(ontology, new SimpleConfiguration());
    }

    @Nonnull
    @Override
    public OWLReasoner createReasoner(@Nonnull OWLOntology ontology) {
        return createReasoner(ontology, new SimpleConfiguration());
    }

    @Nonnull
    @Override
    public OWLReasoner createNonBufferingReasoner(
            @Nonnull OWLOntology ontology,
            @Nonnull OWLReasonerConfiguration config) {
        return new SroiqOWLReasoner(ontology, config, BufferingMode.NON_BUFFERING);
    }

    @Nonnull
    @Override
    public OWLReasoner createReasoner(
            @Nonnull OWLOntology ontology,
            @Nonnull OWLReasonerConfiguration config) {
        return new SroiqOWLReasoner(ontology, config, BufferingMode.BUFFERING);
    }
}
