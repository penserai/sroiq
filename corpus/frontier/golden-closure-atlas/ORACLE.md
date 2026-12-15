# Independent verdict oracle

The Atlas expectations follow OWL 2 direct semantics. They do not come from a
majority vote. Every challenge contains the same consistent base plus the one
overlay axiom shown in `challenges.tsv`.

## Base and controls

The base has a direct model. Interpret each explicitly different individual as
a distinct object except `instrument1` and `instrument2`, which denote one
instrument because the mixed key sees the same site and integer value. Give
the recursive cell a self successor. The two calibration targets are not both
asserted in the base. Numeric aliases denote the same integer and rational values. Binary values
retain their datatype identity even when their decoded octets coincide. All existential and universal class
requirements then have the displayed witnesses.

| Challenge | Expected | Independent reason |
| --- | --- | --- |
| `baseline` | consistent | The model above satisfies every base axiom. |
| `unentailed-observer-control` | consistent | Agent membership does not imply the proper subclass `Observer`. |
| `unentailed-chain-control` | consistent | No path derives `anticipates(ada,pulse1)`; its denial is allowed by the open world. |
| `functional-merge-control` | consistent | The sensor has one known calibration target, satisfying maximum one. |
| `valid-derived-string-control` | consistent | `site-2` is an `NCName` value even when introduced with the `xsd:string` tag. |
| `unbounded-integer-control` | consistent | Integers other than 1 and 2 exist, so the complemented enumeration has a witness. |

## Class and role closures

| Challenge | Expected | Independent reason |
| --- | --- | --- |
| `unsatisfiable-name` | inconsistent | `ImpossibleObserver` requires both `Observer`, hence `Agent`, and not `Agent`. |
| `union-exhaustion` | inconsistent | Every researcher is a theorist or experimentalist; the overlay denies both. |
| `researcher-recognition` | inconsistent | `sees ≡ observes`, its target is a signal, and the definition recognizes Ada as a researcher. |
| `closure-miner-recognition` | inconsistent | Ada is a researcher, knows the anchor, and all slot fillers are valuable, satisfying all three defining conjuncts. |
| `role-chain` | inconsistent | `observes(ada,pulse1)` followed by `supports(pulse1,hypothesis1)` entails `investigates`. |
| `nested-role-chain` | inconsistent | The preceding closure followed by `predicts(hypothesis1,pulse2)` entails `anticipates`. |
| `transitive-role` | inconsistent | Vault contains drawer and drawer contains record. |
| `inverse-role` | inconsistent | The transitive containment closure entails its inverse `inside(record,vault)`. |
| `inverse-assertion` | inconsistent | `emits(sensor1,pulse1)` entails `emittedBy(pulse1,sensor1)`. |
| `symmetric-role` | inconsistent | Correlation is symmetric. |
| `reflexive-role` | inconsistent | Reflexivity entails `coexists(ada,ada)` for every object. |
| `equivalent-role` | inconsistent | The asserted `sees` edge is also an `observes` edge. |
| `subrole` | inconsistent | Every `specializedObserves` edge is an `observes` edge. |
| `role-domain` | inconsistent | `sees(mirror,record)` and role equivalence place `mirror` in the `observes` domain `Agent`. |
| `role-range` | inconsistent | The same edge places `record` in the `observes` range `Signal`. |
| `self-recognition` | inconsistent | The sensor is in `Sensor` and has a `calibrates` self edge, exactly the definition of `SelfCalibrating`. |
| `has-value-recognition` | inconsistent | Ada is an agent and knows the anchor, exactly the definition of `AnchorAware`. |
| `nominal-membership` | inconsistent | The anchor is one of the two members of `CanonicalAnchor`. |
| `universal-propagation` | inconsistent | Ada's explicit universal restriction applies to the asserted slot edge to `pulse1`. |

## Equality, cardinality and negative constraints

| Challenge | Expected | Independent reason |
| --- | --- | --- |
| `qualified-maximum` | inconsistent | `BinaryObserver` permits exactly two distinct signal slot values; the overlay supplies a third individual already declared different. |
| `functional-object` | inconsistent | Functionality merges the two calibration targets, contradicting their asserted difference. |
| `mixed-key` | inconsistent | Both named instruments agree on `mountedAt` and on integer value 1 (`+01` is an alias), so the key makes them equal. |
| `disjoint-role` | inconsistent | The same pair cannot be in both disjoint properties `accepts` and `rejects`. |
| `irreflexive-role` | inconsistent | An irreflexive property cannot contain a self edge. |
| `asymmetric-role` | inconsistent | `precedes(pulse1,pulse2)` excludes the reverse edge. |
| `same-different` | inconsistent | The two anchors are explicitly different. |
| `bottom-object-property` | inconsistent | `owl:bottomObjectProperty` has an empty extension. |
| `bottom-data-property` | inconsistent | `owl:bottomDataProperty` has an empty extension. |
| `top-object-property` | inconsistent | `owl:topObjectProperty` relates every object pair, so its negative assertion is false. |

## Concrete-domain closures

| Challenge | Expected | Independent reason |
| --- | --- | --- |
| `derived-string-range` | inconsistent | `:bad` is not an `NCName` because colon is excluded; the property range applies to the new value. |
| `pattern-capacity` | inconsistent | `(a|:) ∩ NCName` contains only `a`, so it cannot supply two distinct values. |
| `integer-alias-capacity` | inconsistent | The enumeration has two values: `1` and `01` are aliases, plus `2`. Minimum three is impossible. |
| `binary-alias` | inconsistent | The mixed key identifies the two instruments, transferring the explicitly asserted Base64 `Cg==` value to `instrument1`. No equality with hex `0A` is required; OWL 2 makes the two binary value spaces disjoint. |
| `rational-alias` | inconsistent | Rational `1/2` and decimal `0.5` denote the same real value. |
| `data-subrole` | inconsistent | The `aliasCode` assertion entails the same `code` assertion. |
| `data-equivalence` | inconsistent | `score` and `measure` are equivalent data properties. |
| `disjoint-data-role` | inconsistent | Disjoint data properties cannot relate the same subject to integer value 1. |

## Language-filtering regression pair

| Challenge | Expected | Independent reason |
| --- | --- | --- |
| `language-extended-match` | consistent | Basic range `de-DE` matches tag `de-Latn-DE` under extended filtering: the unmatched script subtag can be skipped. |
| `language-singleton-barrier` | inconsistent | Range `de-DE` cannot match `de-x-DE`: an unmatched singleton ends the search before the final `DE`. |

OWL limits the facet's input syntax to basic language ranges but inherits
extended filtering from the PlainLiteral datatype. The PlainLiteral example
claiming that `de-DE` excludes `de-Latn-DE` contradicts its normative table;
this is documented in [W3C erratum 7](https://www.w3.org/2001/sw/wiki/OWL_Errata)
and the [original report](https://lists.w3.org/Archives/Public/public-owl-comments/2014May/0000.html).
The oracle follows [RFC 4647 section 3.3.2](https://www.rfc-editor.org/rfc/rfc4647.html#section-3.3.2).

## Research frontier

| Challenge | Expected | Independent reason |
| --- | --- | --- |
| `irrational-witness` | consistent | The real value space properly contains the rationals; for example, √2 is a witness even though OWL has no irrational literal spelling. |
| `language-range` | consistent | A plain literal with a language tag in the `en` language range exists. The witness need not be asserted by name. |
| `float-adjacent-gap` | inconsistent | The two bounds are adjacent IEEE-754 binary32 values, so no float lies strictly between them. |

These three rows are semantic obligations, not claims that the current engine
implements every witness domain. `Unknown` is an honest frontier result. The
benchmark distinguishes it from a Boolean answer that contradicts this oracle.

## Binary datatype identity audit

[OWL 2 §4.5](https://www.w3.org/TR/owl2-syntax/#Binary_Data) requires
`hexBinary` and `base64Binary` to have disjoint value spaces. Equal decoded
octets imply equality only within the same binary datatype. The original base
incorrectly declared `digest` functional while assigning both binary values
to key-equal instruments. That made the original base inconsistent under OWL
semantics; its comparison reports are superseded and cannot establish reasoner
accuracy. The corrected base permits both distinct digest values.

| Challenge | Expected | Independent reason |
| --- | --- | --- |
| `binary-carrier-functionality` | inconsistent | The key-merged instrument has a hex value and a distinct Base64 value, violating maximum one. |
| `binary-empty-union-capacity` | consistent | Each binary carrier has its own empty value; their union supplies two distinct values. |
| `binary-empty-union-exhaustion` | inconsistent | The union of the two zero-length carriers contains exactly two values. |
| `binary-carrier-intersection` | inconsistent | The two binary value spaces are disjoint. |
| `binary-negative-cross-control` | consistent | Asserting a hex value does not entail the Base64 value with the same decoded octets. |

## Temporal identity audit

[OWL 2 §4.7](https://www.w3.org/TR/owl2-syntax/#Time_Instants) distinguishes
calendar/time value identity from timeline equality. The timezone offset is
part of a value; different offsets at the same instant remain distinct for
cardinality. A missing offset is also distinct from an explicit zero offset.

| Challenge | Expected | Independent reason |
| --- | --- | --- |
| `datetime-offset-identity` | consistent | The two offset-bearing literals represent one timeline instant but two distinct seven-property values; minimum two is satisfiable. |
| `datetime-absent-timezone-identity` | consistent | An absent timezone and an explicit UTC timezone yield two distinct values. |
| `datetime-fractional-precision` | consistent | The two local values differ at their twenty-first fractional-second digit; arbitrary decimal precision preserves two values. |
| `datetime-same-offset-alias` | inconsistent | Both literals have the same calendar components and zero offset; trailing fractional zeros and the dateTimeStamp subtype introduce no second value. |

The precision row deliberately exceeds the millisecond minimum in
[XSD §5.4](https://www.w3.org/TR/xmlschema11-2/#partial-implementation).
That section permits documented capacity limits but requires an explicit
indication when correct processing is not assured; it forbids silently
changing an unsupported value into a supported one. An explicit unsupported
result is therefore distinct from the opposite Boolean verdict in this audit.

## Temporal interval algebra

The temporal interval stride promotes `datetime-empty-interval` into the
required tier and adds the following ten required interactions. These count
OWL value identities, which retain explicit timezone offsets; timeline equality
alone does not identify two values.

| Challenge | Expected | Independent reason |
| --- | --- | --- |
| `datetime-empty-interval` | inconsistent | No date-time is both greater than or equal to an endpoint and strictly less than that same endpoint. |
| `datetime-zoned-point-capacity` | consistent | Equal inclusive zoned bounds admit one timeline coordinate at each of 1,681 minute offsets. Two distinct values exist. |
| `datetime-zoned-point-exhaustion` | inconsistent | The same coordinate has exactly 1,681 zoned identities, so minimum 1,682 is impossible. |
| `datetime-unzoned-point-exhaustion` | inconsistent | Equal timezone-absent bounds admit one unzoned value and no zoned value; minimum two is impossible. |
| `datetime-zoned-point-hole` | consistent | Excluding the explicit UTC identity leaves 1,680 offset identities at that coordinate. |
| `datetime-subtype-complement` | consistent | `dateTime` minus `dateTimeStamp` contains timezone-absent values. |
| `datetime-uncertainty-endpoint` | inconsistent | A zoned value at most 14:00Z cannot also be greater than or equal to timezone-absent midnight: equality at the uncertainty endpoint is incomparable. |
| `datetime-uncertainty-beyond` | consistent | Zoned values strictly after 14:00Z and strictly before 14:00:01Z exceed timezone-absent midnight in the partial order. |
| `datetime-dense-fraction-witness` | consistent | The open interval between the two exact decimal seconds contains infinitely many decimal coordinates, each admitting zoned values. |
| `datetime-boolean-point-hole` | inconsistent | The union contains two unzoned identities; removing one leaves exactly one, fewer than the required two. |
| `datetime-qualified-stamp-maximum` | consistent | Two unzoned values satisfy the dateTime minimum while neither counts toward the dateTimeStamp maximum of zero. |

The underlying rules are in [OWL 2 time instants](https://www.w3.org/TR/owl2-syntax/#Time_Instants)
and [XSD's seven-property partial order](https://www.w3.org/TR/xmlschema11-2/#dt-dt-7PropMod).
The precision probe deliberately exceeds XSD's mandatory minimum precision;
an implementation may report an explicit capacity limitation but cannot round
away a semantic distinction and return a successful Boolean verdict.
