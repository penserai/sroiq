use sroiq_tableau::{AlchReasoner, CompiledOntology, Consistency};
use std::sync::Arc;

#[test]
fn nominal_counting_grid_keeps_original_compilation() {
    let o = sroiq_io::ofn::parse(include_str!(
        "../../../corpus/ni-cardinality-grid/ontology.ofn"
    ))
    .unwrap();
    for eliminate in [false, true] {
        let compiled =
            CompiledOntology::compile_with_definition_elimination(o.clone(), eliminate).unwrap();
        assert!(compiled.definition_plan.is_empty());
        assert_eq!(
            AlchReasoner::for_compiled(Arc::new(compiled)).check_consistency(),
            Consistency::Consistent
        );
    }
}
