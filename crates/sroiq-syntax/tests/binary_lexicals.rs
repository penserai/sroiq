use sroiq_syntax::datatype::constraints::{
    FiniteDomainUnknown, finite_value_eq, solve_finite_range,
};
use sroiq_syntax::datatype::joint::{JointDataLimits, JointDataOutcome, solve_data_constraints};
use sroiq_syntax::datatype::{CheckerRegistry, DataRange, Datatype, Literal};

#[test]
fn malformed_base64_never_receives_a_certified_value() {
    let registry = CheckerRegistry::new();
    for lexical in ["AB==", "AAB=", "AA==AAAA", "A\u{a0}A==", "\u{85}"] {
        let value = Literal::typed(lexical, Datatype::Base64Binary);
        assert!(matches!(
            finite_value_eq(&value, &value, &registry),
            Err(FiniteDomainUnknown::InvalidLiteral(_)),
        ));
        let range = DataRange::OneOf(vec![value]);
        assert!(matches!(
            solve_finite_range(&range, &registry, 16),
            Err(FiniteDomainUnknown::InvalidLiteral(_)),
        ));
        assert!(matches!(
            solve_data_constraints(&[range], &[], &[], &registry, JointDataLimits::default()),
            JointDataOutcome::Unknown(_),
        ));
    }
}

#[test]
fn valid_base64_whitespace_aliases_share_only_their_own_carrier() {
    let registry = CheckerRegistry::new();
    let compact = Literal::typed("AP8=", Datatype::Base64Binary);
    let spaced = Literal::typed(" \tA\rP\n8= ", Datatype::Base64Binary);
    assert_eq!(finite_value_eq(&compact, &spaced, &registry), Ok(true));
    let domain = solve_finite_range(
        &DataRange::OneOf(vec![compact.clone(), spaced]),
        &registry,
        16,
    )
    .unwrap();
    assert_eq!(domain.values().len(), 1);
    assert_eq!(
        finite_value_eq(
            &compact,
            &Literal::typed("00FF", Datatype::HexBinary),
            &registry
        ),
        Ok(false),
    );
}
