package org.penserai.sroiq.protege;

import org.protege.editor.owl.model.inference.AbstractProtegeOWLReasonerInfo;
import org.semanticweb.owlapi.reasoner.BufferingMode;
import org.semanticweb.owlapi.reasoner.OWLReasonerFactory;

/**
 * Protégé 5.6+ extension entry point registering the SROIQ OWL 2 DL reasoner.
 */
public class SroiqProtegeReasonerInfo extends AbstractProtegeOWLReasonerInfo {

    private final SroiqReasonerFactory factory = new SroiqReasonerFactory();

    @Override
    public BufferingMode getRecommendedBuffering() {
        return BufferingMode.BUFFERING;
    }

    @Override
    public OWLReasonerFactory getReasonerFactory() {
        return factory;
    }
}
