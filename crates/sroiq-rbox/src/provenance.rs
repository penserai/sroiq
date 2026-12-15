//! Recover an original-axiom certificate for one concrete accepted role word.
//!
//! DFA minimization and role equivalence deliberately discard derivation
//! history. This separate grammar retains original role expressions and source
//! IDs. Its bounded Earley chart keeps one valid derivation per item, without
//! enumerating alternative paths or recursively expanding cyclic inclusions.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use sroiq_syntax::{Axiom, AxiomId, FxSet, Role, SubRoleExpression};

/// Maximum number of concrete edge symbols in a recovered certificate.
pub const MAX_ROLE_PROOF_WORD: usize = 256;
/// Maximum source-attributed productions, including inverse twins.
pub const MAX_ROLE_PROOF_RULES: usize = 100_000;
/// Maximum total right-hand-side symbols retained in the grammar.
pub const MAX_ROLE_PROOF_GRAMMAR_SYMBOLS: usize = 1_000_000;
/// Maximum distinct Earley items across all chart columns.
pub const MAX_ROLE_PROOF_ITEMS: usize = 200_000;
/// Maximum item visits, candidate examinations, and copied support entries.
pub const MAX_ROLE_PROOF_WORK: usize = 2_000_000;
/// Maximum total source references retained by chart items.
pub const MAX_ROLE_PROOF_SOURCE_REFS: usize = 2_000_000;

/// Proof recovery exceeded a finite resource bound.
///
/// This is distinct from a completed search with no derivation. A caller must
/// not treat either outcome as a certificate for a previously accepted word.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ProvenanceLimit;

impl fmt::Display for ProvenanceLimit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("role provenance recovery exceeded its resource limit")
    }
}

impl std::error::Error for ProvenanceLimit {}

#[derive(Clone, Debug)]
struct Production {
    lhs: Role,
    rhs: Vec<Role>,
    source: AxiomId,
}

/// Original-role grammar for source-aware inclusion proofs.
#[derive(Clone, Debug, Default)]
pub struct RoleProvenance {
    productions: Vec<Production>,
    by_lhs: BTreeMap<Role, Vec<usize>>,
    grammar_symbols: usize,
    grammar_limit: bool,
}

impl RoleProvenance {
    /// Retain the language-producing RBox axioms and their inverse twins.
    ///
    /// Domain, range, cardinality, disjointness and reflexivity declarations
    /// do not add word productions. Reflexivity is represented at runtime by
    /// an actual self edge with its own source proof, not an epsilon word.
    pub fn from_role_axioms(axioms: &[(AxiomId, &Axiom)]) -> Self {
        let mut result = Self::default();
        for &(source, axiom) in axioms {
            match axiom {
                Axiom::SubObjectPropertyOf(SubRoleExpression::Role(sub), sup) => {
                    result.add_inclusion(*sup, &[*sub], source);
                }
                Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(chain), sup) => {
                    // Valid role chains are nonempty. Empty words are outside
                    // the runtime automaton-path certificate contract.
                    if !chain.is_empty() {
                        result.add_inclusion(*sup, chain, source);
                    }
                }
                Axiom::EquivalentObjectProperties(roles) => {
                    if let Some((&first, rest)) = roles.split_first() {
                        for &other in rest {
                            result.add_inclusion(first, &[other], source);
                            result.add_inclusion(other, &[first], source);
                            if result.grammar_limit {
                                break;
                            }
                        }
                    }
                }
                Axiom::InverseObjectProperties(left, right) => {
                    result.add_inclusion(*left, &[right.invert()], source);
                    result.add_inclusion(right.invert(), &[*left], source);
                }
                Axiom::SymmetricObjectProperty(role) => {
                    result.add_inclusion(*role, &[role.invert()], source);
                }
                Axiom::TransitiveObjectProperty(role) => {
                    result.add_inclusion(*role, &[*role, *role], source);
                }
                _ => {}
            }
            if result.grammar_limit {
                break;
            }
        }
        result
    }

    fn add_inclusion(&mut self, sup: Role, word: &[Role], source: AxiomId) {
        if !self.add_production(sup, word, source) {
            return;
        }
        // Reverse the path as well as inverting each edge. Merely inverting
        // symbols in their original order would certify a different relation.
        let inverse: Vec<_> = word.iter().rev().map(|role| role.invert()).collect();
        self.add_production(sup.invert(), &inverse, source);
    }

    fn add_production(&mut self, lhs: Role, rhs: &[Role], source: AxiomId) -> bool {
        if self.grammar_limit
            || self.productions.len() >= MAX_ROLE_PROOF_RULES
            || rhs.len() > MAX_ROLE_PROOF_GRAMMAR_SYMBOLS - self.grammar_symbols
        {
            self.grammar_limit = true;
            return false;
        }
        let index = self.productions.len();
        self.productions.push(Production {
            lhs,
            rhs: rhs.to_vec(),
            source,
        });
        self.by_lhs.entry(lhs).or_default().push(index);
        self.grammar_symbols += rhs.len();
        true
    }

    /// Return a deterministic source certificate for `word ⊑ target`.
    ///
    /// Sources are sorted and unique. The first completed derivation is kept;
    /// this is not a minimum-justification search. `Ok(None)` means the bounded
    /// chart completed without deriving the word. `Err` never returns partial
    /// support, and must remain distinct from a completed negative search.
    /// Empty words are outside this concrete-edge contract and return `None`;
    /// reflexive constraints are witnessed by explicit self edges instead.
    /// A nested universal-role symbol uses an explicit materialized `Top`
    /// edge, matching the compiled automaton alphabet; only a `Top` target
    /// has the direct, grammar-independent universal-relation shortcut.
    pub fn explain(
        &self,
        target: Role,
        word: &[Role],
    ) -> Result<Option<Vec<AxiomId>>, ProvenanceLimit> {
        self.explain_with_limits(target, word, Limits::default())
    }

    fn explain_with_limits(
        &self,
        target: Role,
        word: &[Role],
        limits: Limits,
    ) -> Result<Option<Vec<AxiomId>>, ProvenanceLimit> {
        if word.len() > MAX_ROLE_PROOF_WORD {
            return Err(ProvenanceLimit);
        }
        if word.is_empty() {
            return Ok(None);
        }
        // Both identities are independent of any possibly oversized grammar.
        // Top contains every concrete path's endpoint pair by its semantics.
        if word == [target] || target == Role::Top {
            return Ok(Some(Vec::new()));
        }
        if self.grammar_limit {
            return Err(ProvenanceLimit);
        }

        // One synthetic start production, Goal -> target, needs no source ID.
        let goal = self.productions.len();
        let mut chart: Vec<Column> = (0..=word.len()).map(|_| Column::default()).collect();
        let mut budget = Budget::new(limits);
        insert(
            &mut chart[0],
            ItemKey {
                production: goal,
                dot: 0,
                origin: 0,
            },
            Vec::new(),
            &mut budget,
        )?;

        for position in 0..=word.len() {
            let mut cursor = 0;
            while cursor < chart[position].items.len() {
                let item = &chart[position].items[cursor];
                budget.work(1 + item.support.len())?;
                let key = item.key;
                let support = item.support.clone();
                cursor += 1;

                if let Some(expected) = self.next_role(key, target) {
                    // Identity scan: an actual edge labelled R witnesses R
                    // directly, without any RBox source axiom.
                    if word.get(position) == Some(&expected) {
                        let advanced = ItemKey {
                            dot: key.dot + 1,
                            ..key
                        };
                        if !chart[position + 1].seen.contains(&advanced) {
                            let copied = combine_support(&support, &[], &mut budget)?;
                            insert(&mut chart[position + 1], advanced, copied, &mut budget)?;
                        }
                    }
                    if let Some(productions) = self.by_lhs.get(&expected) {
                        for &production in productions {
                            budget.work(1)?;
                            insert(
                                &mut chart[position],
                                ItemKey {
                                    production,
                                    dot: 0,
                                    origin: position,
                                },
                                vec![self.productions[production].source],
                                &mut budget,
                            )?;
                        }
                    }
                } else if key.production == goal {
                    if position == word.len() {
                        return Ok(Some(support));
                    }
                } else {
                    let completed = self.productions[key.production].lhs;
                    // There are no epsilon productions: origin < position,
                    // so the origin column is already stable. Each matching
                    // parent receives a concrete completed child's support.
                    let parents = chart[key.origin].items.len();
                    for parent_index in 0..parents {
                        budget.work(1)?;
                        let parent = &chart[key.origin].items[parent_index];
                        if self.next_role(parent.key, target) != Some(completed) {
                            continue;
                        }
                        let advanced = ItemKey {
                            dot: parent.key.dot + 1,
                            ..parent.key
                        };
                        if chart[position].seen.contains(&advanced) {
                            continue;
                        }
                        let combined = combine_support(&parent.support, &support, &mut budget)?;
                        insert(&mut chart[position], advanced, combined, &mut budget)?;
                    }
                }
            }
        }
        Ok(None)
    }

    fn next_role(&self, key: ItemKey, target: Role) -> Option<Role> {
        if key.production == self.productions.len() {
            (key.dot == 0).then_some(target)
        } else {
            self.productions[key.production].rhs.get(key.dot).copied()
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct ItemKey {
    production: usize,
    dot: usize,
    origin: usize,
}

#[derive(Debug)]
struct Item {
    key: ItemKey,
    support: Vec<AxiomId>,
}

#[derive(Default)]
struct Column {
    items: Vec<Item>,
    seen: FxSet<ItemKey>,
}

#[derive(Clone, Copy)]
struct Limits {
    items: usize,
    work: usize,
    source_refs: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            items: MAX_ROLE_PROOF_ITEMS,
            work: MAX_ROLE_PROOF_WORK,
            source_refs: MAX_ROLE_PROOF_SOURCE_REFS,
        }
    }
}

struct Budget {
    remaining: Limits,
}

impl Budget {
    fn new(limits: Limits) -> Self {
        Self { remaining: limits }
    }

    fn work(&mut self, count: usize) -> Result<(), ProvenanceLimit> {
        self.remaining.work = self
            .remaining
            .work
            .checked_sub(count)
            .ok_or(ProvenanceLimit)?;
        Ok(())
    }
}

fn insert(
    column: &mut Column,
    key: ItemKey,
    support: Vec<AxiomId>,
    budget: &mut Budget,
) -> Result<(), ProvenanceLimit> {
    if column.seen.contains(&key) {
        return Ok(());
    }
    budget.remaining.items = budget
        .remaining
        .items
        .checked_sub(1)
        .ok_or(ProvenanceLimit)?;
    budget.remaining.source_refs = budget
        .remaining
        .source_refs
        .checked_sub(support.len())
        .ok_or(ProvenanceLimit)?;
    column.seen.insert(key);
    column.items.push(Item { key, support });
    Ok(())
}

fn combine_support(
    first: &[AxiomId],
    second: &[AxiomId],
    budget: &mut Budget,
) -> Result<Vec<AxiomId>, ProvenanceLimit> {
    budget.work(first.len() + second.len())?;
    Ok(first
        .iter()
        .chain(second)
        .copied()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use sroiq_syntax::RoleName;

    fn role(index: u32) -> Role {
        Role::Atomic(RoleName::from_raw(index))
    }

    fn grammar(axioms: &[(u32, Axiom)]) -> RoleProvenance {
        let borrowed: Vec<_> = axioms
            .iter()
            .map(|(id, axiom)| (AxiomId::from_raw(*id), axiom))
            .collect();
        RoleProvenance::from_role_axioms(&borrowed)
    }

    fn support(ids: &[u32]) -> Option<Vec<AxiomId>> {
        Some(ids.iter().copied().map(AxiomId::from_raw).collect())
    }

    fn inclusion(sub: Role, sup: Role) -> Axiom {
        Axiom::SubObjectPropertyOf(SubRoleExpression::Role(sub), sup)
    }

    #[test]
    fn identities_and_missing_words_have_distinct_results() {
        let rules = RoleProvenance::default();
        assert_eq!(rules.explain(role(0), &[role(0)]), Ok(support(&[])));
        assert_eq!(
            rules.explain(role(0).invert(), &[role(0).invert()]),
            Ok(support(&[]))
        );
        assert_eq!(
            rules.explain(Role::Top, &[role(0), role(1)]),
            Ok(support(&[]))
        );
        assert_eq!(rules.explain(role(0), &[role(1)]), Ok(None));
        assert_eq!(rules.explain(role(0), &[]), Ok(None));
    }

    #[test]
    fn inclusion_chains_keep_sources_and_inverse_twins() {
        let [a, b, c, x, y] = [0, 1, 2, 3, 4].map(role);
        let rules = grammar(&[
            (2, inclusion(a, b)),
            (7, inclusion(b, c)),
            (13, inclusion(x, y)),
        ]);
        assert_eq!(rules.explain(c, &[a]), Ok(support(&[2, 7])));
        assert_eq!(
            rules.explain(c.invert(), &[a.invert()]),
            Ok(support(&[2, 7]))
        );
        assert_eq!(rules.explain(a, &[c]), Ok(None));
        assert_eq!(rules.explain(c, &[x]), Ok(None));
    }

    #[test]
    fn a_chain_reverses_edge_order_when_inverted() {
        let [a, b, c, r] = [0, 1, 2, 3].map(role);
        let rules = grammar(&[(
            5,
            Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(vec![a, b, c]), r),
        )]);
        assert_eq!(rules.explain(r, &[a, b, c]), Ok(support(&[5])));
        assert_eq!(
            rules.explain(r.invert(), &[c.invert(), b.invert(), a.invert()]),
            Ok(support(&[5]))
        );
        assert_eq!(
            rules.explain(r.invert(), &[a.invert(), b.invert(), c.invert()]),
            Ok(None)
        );
        assert_eq!(rules.explain(r, &[a, c]), Ok(None));
    }

    #[test]
    fn equivalent_inverse_and_symmetric_roles_retain_original_axioms() {
        let [a, b, c] = [0, 1, 2].map(role);
        let equivalent = grammar(&[(3, Axiom::EquivalentObjectProperties(vec![a, b, c]))]);
        assert_eq!(equivalent.explain(b, &[c]), Ok(support(&[3])));
        assert_eq!(
            equivalent.explain(c.invert(), &[a.invert()]),
            Ok(support(&[3]))
        );
        let inverse = grammar(&[(8, Axiom::InverseObjectProperties(a, b))]);
        assert_eq!(inverse.explain(a, &[b.invert()]), Ok(support(&[8])));
        assert_eq!(inverse.explain(b, &[a.invert()]), Ok(support(&[8])));
        assert_eq!(inverse.explain(a, &[b]), Ok(None));
        let symmetric = grammar(&[(11, Axiom::SymmetricObjectProperty(a))]);
        assert_eq!(symmetric.explain(a, &[a.invert()]), Ok(support(&[11])));
        assert_eq!(symmetric.explain(a.invert(), &[a]), Ok(support(&[11])));
    }

    #[test]
    fn recursive_and_nested_chains_use_finite_chart_derivations() {
        let [a, b, c, r] = [0, 1, 2, 3].map(role);
        let rules = grammar(&[
            (
                1,
                Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(vec![a, b]), c),
            ),
            (4, inclusion(c, r)),
            (9, Axiom::TransitiveObjectProperty(r)),
        ]);
        assert_eq!(
            rules.explain(r, &[a, b, a, b, a, b]),
            Ok(support(&[1, 4, 9]))
        );
        assert_eq!(
            rules.explain(
                r.invert(),
                &[b.invert(), a.invert(), b.invert(), a.invert()]
            ),
            Ok(support(&[1, 4, 9]))
        );
        assert_eq!(rules.explain(r, &[a, a, b]), Ok(None));
    }

    #[test]
    fn inclusion_cycles_terminate_without_inventing_terminal_words() {
        let [a, b, c] = [0, 1, 2].map(role);
        let rules = grammar(&[(2, inclusion(a, b)), (3, inclusion(b, a))]);
        assert_eq!(rules.explain(b, &[a]), Ok(support(&[2])));
        assert_eq!(rules.explain(a, &[c]), Ok(None));
        assert_eq!(rules.explain(a, &[a, a]), Ok(None));
    }

    #[test]
    fn alternative_derivations_keep_a_deterministic_valid_source() {
        let [a, b] = [0, 1].map(role);
        let rules = grammar(&[(9, inclusion(a, b)), (3, inclusion(a, b))]);
        assert_eq!(rules.explain(b, &[a]), Ok(support(&[9])));
        assert_eq!(rules.clone().explain(b, &[a]), Ok(support(&[9])));
    }

    #[test]
    fn word_item_work_and_support_limits_are_errors_not_negative_answers() {
        let [a, b] = [0, 1].map(role);
        let rules = grammar(&[
            (4, inclusion(a, b)),
            (5, Axiom::TransitiveObjectProperty(b)),
        ]);
        assert_eq!(
            rules.explain(b, &vec![a; MAX_ROLE_PROOF_WORD + 1]),
            Err(ProvenanceLimit)
        );
        for limits in [
            Limits {
                items: 1,
                ..Limits::default()
            },
            Limits {
                work: 0,
                ..Limits::default()
            },
            Limits {
                source_refs: 0,
                ..Limits::default()
            },
        ] {
            assert_eq!(
                rules.explain_with_limits(b, &[a], limits),
                Err(ProvenanceLimit)
            );
        }
        assert_eq!(rules.explain(b, &[a]), Ok(support(&[4])));
    }

    #[test]
    fn oversized_grammars_do_not_expose_partial_derivations() {
        // Each additional equivalent role contributes two inclusions and
        // their inverse twins. The first inclusion is valid even though the
        // complete declaration cannot fit: it must not escape as a partial
        // grammar's certificate.
        let equivalent = Axiom::EquivalentObjectProperties(
            (0..MAX_ROLE_PROOF_RULES / 4 + 2)
                .map(|index| role(index as u32))
                .collect(),
        );
        let rules = RoleProvenance::from_role_axioms(&[(AxiomId::from_raw(6), &equivalent)]);
        assert_eq!(rules.explain(role(0), &[role(1)]), Err(ProvenanceLimit));

        let oversized_chain = Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![role(0); MAX_ROLE_PROOF_GRAMMAR_SYMBOLS + 1]),
            role(1),
        );
        let rules = RoleProvenance::from_role_axioms(&[(AxiomId::from_raw(7), &oversized_chain)]);
        assert_eq!(rules.explain(role(1), &[role(0)]), Err(ProvenanceLimit));
        // An intrinsic role identity needs no part of the oversized grammar.
        assert_eq!(rules.explain(role(0), &[role(0)]), Ok(support(&[])));
    }
}
