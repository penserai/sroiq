//! Source and same-witness completion proposals. Nothing here is evidence.

use super::*;
use sroiq_syntax::{NodeId, Polarity, SubRoleExpression};

/// Canonical object-expression spelling for the bounded proposal language.
/// Unsupported constructors, contradictory conjunctions, and empty conjunctions
/// are omitted. This function does not claim semantic normalization.
pub fn canonical_expression(expression: &Concept) -> Option<Concept> {
    fn normalize(expression: &Concept, depth: usize) -> Option<Concept> {
        if depth > 32 {
            return None;
        }
        Some(match expression {
            Concept::Named(_) => expression.clone(),
            Concept::Not(inner) if matches!(inner.as_ref(), Concept::Named(_)) => {
                expression.clone()
            }
            Concept::Exists(role, inner) => Concept::exists(*role, normalize(inner, depth + 1)?),
            Concept::Forall(role, inner) => Concept::forall(*role, normalize(inner, depth + 1)?),
            Concept::And(parts) => {
                let mut unique = BTreeMap::new();
                for part in parts {
                    let part = normalize(part, depth + 1)?;
                    let children = match part {
                        Concept::And(parts) => parts,
                        other => vec![other],
                    };
                    for child in children {
                        if let Some(opposite) = opposite_literal(&child)
                            && unique.contains_key(&expression_key(&opposite))
                        {
                            return None;
                        }
                        unique.insert(expression_key(&child), child);
                    }
                }
                let mut children: Vec<_> = unique.into_values().collect();
                match children.len() {
                    0 => return None,
                    1 => children.pop()?,
                    _ => Concept::and(children),
                }
            }
            _ => return None,
        })
    }
    normalize(expression, 0)
}

/// Stable within the bound source snapshot (IDs are never rebound by name).
pub fn expression_key(expression: &Concept) -> String {
    format!("{expression:?}")
}

pub fn expression_cost(expression: &Concept) -> usize {
    match expression {
        Concept::Not(inner) => 1usize.saturating_add(expression_cost(inner)),
        Concept::And(parts) | Concept::Or(parts) => parts
            .iter()
            .fold(1usize, |n, p| n.saturating_add(expression_cost(p))),
        Concept::Exists(_, inner)
        | Concept::Forall(_, inner)
        | Concept::AtLeast(_, _, inner)
        | Concept::AtMost(_, _, inner) => 2usize.saturating_add(expression_cost(inner)),
        _ => 1,
    }
}

pub fn modal_depth(expression: &Concept) -> usize {
    match expression {
        Concept::Exists(_, inner)
        | Concept::Forall(_, inner)
        | Concept::AtLeast(_, _, inner)
        | Concept::AtMost(_, _, inner) => 1usize.saturating_add(modal_depth(inner)),
        Concept::And(parts) | Concept::Or(parts) => {
            parts.iter().map(modal_depth).max().unwrap_or(0)
        }
        Concept::Not(inner) => modal_depth(inner),
        _ => 0,
    }
}

fn opposite_literal(expression: &Concept) -> Option<Concept> {
    match expression {
        Concept::Named(_) => Some(Concept::not(expression.clone())),
        Concept::Not(inner) if matches!(inner.as_ref(), Concept::Named(_)) => {
            Some((**inner).clone())
        }
        _ => None,
    }
}

fn literal(expression: &Concept) -> bool {
    opposite_literal(expression).is_some()
}

fn base(expression: &Concept) -> bool {
    literal(expression)
        || matches!(expression, Concept::And(parts) if parts.len() == 2 && parts.iter().all(literal))
}

fn feature(expression: &Concept) -> bool {
    if literal(expression) {
        return true;
    }
    match expression {
        Concept::Forall(_, inner) => base(inner),
        Concept::Exists(_, inner) => {
            base(inner)
                || matches!(inner.as_ref(), Concept::Exists(_, target) if base(target))
                || matches!(inner.as_ref(), Concept::And(parts) if parts.len() == 2
                && parts.iter().any(literal)
                && parts.iter().any(|p| matches!(p, Concept::Exists(_, target) if literal(target))))
        }
        _ => false,
    }
}

fn in_grammar(expression: &Concept) -> bool {
    feature(expression)
        || matches!(expression, Concept::And(parts)
        if (2..=3).contains(&parts.len()) && parts.iter().all(feature))
}

struct Pool<'a> {
    source: &'a Ontology,
    options: ExpressionDiscoveryOptions,
    entries: BTreeMap<String, ExpressionCandidate>,
    limit: bool,
}

impl Pool<'_> {
    fn insert(&mut self, expression: &Concept, origin: ExpressionOrigin) -> Option<Concept> {
        let expression = canonical_expression(expression)?;
        if !in_grammar(&expression)
            || !valid_old_signature(self.source, &expression)
            || expression_cost(&expression) > self.options.max_expression_cost.min(12)
            || modal_depth(&expression) > self.options.max_modal_depth.min(2)
        {
            return None;
        }
        let key = expression_key(&expression);
        if let Some(entry) = self.entries.get_mut(&key) {
            if !entry.origins.contains(&origin) {
                entry.origins.push(origin);
                entry.origins.sort();
            }
            return Some(expression);
        }
        if self.entries.len() >= self.options.max_expressions {
            self.limit = true;
            return None;
        }
        self.entries.insert(
            key,
            ExpressionCandidate {
                cost: expression_cost(&expression),
                modal_depth: modal_depth(&expression),
                expression: expression.clone(),
                origins: vec![origin],
            },
        );
        Some(expression)
    }
}

fn source_expressions(source: &Ontology, pool: &mut Pool<'_>) {
    let mut stack = Vec::new();
    for (_, axiom) in source.axioms() {
        match axiom {
            Axiom::SubClassOf(a, b) => {
                stack.push(a);
                stack.push(b);
            }
            Axiom::EquivalentClasses(parts) | Axiom::DisjointClasses(parts) => stack.extend(parts),
            Axiom::ObjectPropertyDomain(_, c)
            | Axiom::ObjectPropertyRange(_, c)
            | Axiom::DataPropertyDomain(_, c)
            | Axiom::ClassAssertion(c, _)
            | Axiom::HasKey(c, _, _) => stack.push(c),
            _ => {}
        }
    }
    while let Some(expression) = stack.pop() {
        pool.insert(expression, ExpressionOrigin::Source);
        match expression {
            Concept::And(parts) | Concept::Or(parts) => stack.extend(parts),
            Concept::Not(inner)
            | Concept::Exists(_, inner)
            | Concept::Forall(_, inner)
            | Concept::AtLeast(_, _, inner)
            | Concept::AtMost(_, _, inner) => stack.push(inner),
            _ => {}
        }
    }
}

/// A fixed per-context work allowance bounds scans as well as retained output.
/// Hitting it reports feature truncation. These are proposal limits only.
struct Motifs<'a> {
    source: &'a Ontology,
    reasoner: &'a AlchReasoner,
    limit: usize,
    max_cost: usize,
    max_depth: usize,
    work_left: usize,
    truncated: bool,
}

impl Motifs<'_> {
    fn spend(&mut self) -> bool {
        if self.work_left == 0 {
            self.truncated = true;
            false
        } else {
            self.work_left -= 1;
            true
        }
    }

    fn push(&mut self, result: &mut Vec<Concept>, expression: Concept) {
        let Some(expression) = canonical_expression(&expression) else {
            return;
        };
        // Charge retained feature slots only for expressions admitted by the
        // configured grammar. Over-cost triples must not evict later eligible
        // motifs or manufacture an output-limit flag.
        if !in_grammar(&expression)
            || expression_cost(&expression) > self.max_cost
            || modal_depth(&expression) > self.max_depth
            || result.contains(&expression)
        {
            return;
        }
        if result.len() >= self.limit {
            self.truncated = true;
            return;
        }
        result.push(expression);
    }

    fn literals(&mut self, node: NodeId) -> Vec<Concept> {
        let node = self.reasoner.tableau.abox.canonical(node);
        let mut labels = self.reasoner.tableau.index.concept_labels_for(node);
        labels.sort_by_key(|(class, polarity, _)| (*class, *polarity));
        let mut result = Vec::new();
        for (class, polarity, _) in labels {
            if !self.spend() {
                break;
            }
            if public_class(self.source, class) {
                let c = Concept::Named(class);
                self.push(
                    &mut result,
                    if polarity == Polarity::Pos {
                        c
                    } else {
                        Concept::not(c)
                    },
                );
            }
        }
        result
    }

    fn edges(&mut self, node: NodeId) -> Vec<(Role, NodeId)> {
        let node = self.reasoner.tableau.abox.canonical(node);
        let mut result = Vec::new();
        // Bound collection before sorting: labels/edges are proposals, not
        // evidence, so omitting a tail cannot manufacture a consequence.
        for (role, target) in self.reasoner.tableau.abox.outgoing(node).chain(
            self.reasoner
                .tableau
                .abox
                .incoming(node)
                .map(|(from, role)| (role.invert(), from)),
        ) {
            if self.work_left == 0 {
                self.truncated = true;
                break;
            }
            self.work_left -= 1;
            if public_role(self.source, role) {
                if result.len() >= self.limit {
                    self.truncated = true;
                    break;
                }
                let target = self.reasoner.tableau.abox.canonical(target);
                if !result.contains(&(role, target)) {
                    result.push((role, target));
                }
            }
        }
        result.sort_by_key(|(role, node)| (*role, format!("{node:?}")));
        result
    }

    fn at(&mut self, node: NodeId) -> Vec<Concept> {
        let mut result = self.literals(node);
        for (role, successor) in self.edges(node) {
            let labels = self.literals(successor);
            for label in &labels {
                self.push(&mut result, Concept::exists(role, label.clone()));
            }
            for i in 0..labels.len() {
                for j in i + 1..labels.len() {
                    if !self.spend() {
                        break;
                    }
                    self.push(
                        &mut result,
                        Concept::exists(role, Concept::and([labels[i].clone(), labels[j].clone()])),
                    );
                }
            }
            for (second_role, target) in self.edges(successor) {
                // Returning immediately to the root mostly rediscovers the
                // witness used to propose the feature. Source expressions of
                // this form remain eligible; graph motifs select simple paths.
                if self.reasoner.tableau.abox.canonical(target)
                    == self.reasoner.tableau.abox.canonical(node)
                {
                    continue;
                }
                let target_labels = self.literals(target);
                for target_label in &target_labels {
                    let nested = Concept::exists(second_role, target_label.clone());
                    self.push(&mut result, Concept::exists(role, nested.clone()));
                    // Both conjuncts concern THIS successor. A separate
                    // same-role successor is never silently correlated.
                    for label in &labels {
                        if !self.spend() {
                            break;
                        }
                        self.push(
                            &mut result,
                            Concept::exists(role, Concept::and([label.clone(), nested.clone()])),
                        );
                    }
                }
                for i in 0..target_labels.len() {
                    for j in i + 1..target_labels.len() {
                        if !self.spend() {
                            break;
                        }
                        self.push(
                            &mut result,
                            Concept::exists(
                                role,
                                Concept::exists(
                                    second_role,
                                    Concept::and([
                                        target_labels[i].clone(),
                                        target_labels[j].clone(),
                                    ]),
                                ),
                            ),
                        );
                    }
                }
            }
        }
        // Root conjunctions follow the modal motifs so limited contexts retain
        // witness correlation before spending their tail on combinations.
        let factors: Vec<_> = result.iter().filter(|c| feature(c)).cloned().collect();
        for i in 0..factors.len() {
            for j in i + 1..factors.len() {
                if !self.spend() {
                    break;
                }
                self.push(
                    &mut result,
                    Concept::and([factors[i].clone(), factors[j].clone()]),
                );
                for k in j + 1..factors.len() {
                    if !self.spend() {
                        break;
                    }
                    self.push(
                        &mut result,
                        Concept::and([factors[i].clone(), factors[j].clone(), factors[k].clone()]),
                    );
                }
            }
        }
        result
    }
}

fn motif_context(
    source: &Ontology,
    reasoner: &AlchReasoner,
    node: NodeId,
    options: ExpressionDiscoveryOptions,
    origin: ExpressionOrigin,
    pool: &mut Pool<'_>,
    report: &mut ExpressionDiscoveryReport,
) {
    let mut motifs = Motifs {
        source,
        reasoner,
        limit: options.max_features_per_context,
        max_cost: options.max_expression_cost.min(12),
        max_depth: options.max_modal_depth.min(2),
        work_left: options.max_features_per_context.saturating_mul(128),
        truncated: false,
    };
    let expressions = motifs.at(node);
    report.feature_limit_reached |= motifs.truncated;
    for expression in expressions {
        pool.insert(&expression, origin);
    }
}

fn rewrites(source: &Ontology, limit: usize) -> (Vec<(Vec<Role>, Role)>, bool) {
    let mut result = BTreeSet::new();
    let mut truncated = false;
    let mut add = |word: Vec<Role>, sup: Role| {
        if word.len() <= 2
            && public_role(source, sup)
            && word.iter().all(|r| public_role(source, *r))
        {
            let inverse = (
                word.iter().rev().map(|r| r.invert()).collect(),
                sup.invert(),
            );
            for rewrite in [(word, sup), inverse] {
                if !result.contains(&rewrite) {
                    if result.len() < limit {
                        result.insert(rewrite);
                    } else {
                        truncated = true;
                    }
                }
            }
        }
    };
    for (_, axiom) in source.axioms() {
        match axiom {
            Axiom::SubObjectPropertyOf(SubRoleExpression::Role(sub), sup) => add(vec![*sub], *sup),
            Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(word), sup) => {
                add(word.clone(), *sup)
            }
            Axiom::TransitiveObjectProperty(role) => add(vec![*role, *role], *role),
            Axiom::EquivalentObjectProperties(roles) => {
                // A source-sized star selects alias rewrites without an
                // unbounded quadratic expansion of a single n-ary axiom.
                if let Some((&first, rest)) = roles.split_first() {
                    for &other in rest {
                        if first != other {
                            add(vec![first], other);
                            add(vec![other], first);
                        }
                    }
                }
            }
            Axiom::InverseObjectProperties(a, b) => {
                add(vec![*a], b.invert());
                add(vec![b.invert()], *a);
            }
            Axiom::SymmetricObjectProperty(r) => add(vec![*r], r.invert()),
            _ => {}
        }
    }
    (result.into_iter().collect(), truncated)
}

fn path_targets(expression: &Concept, word: &[Role]) -> Vec<Concept> {
    if word.is_empty() {
        return vec![expression.clone()];
    }
    match expression {
        Concept::Exists(role, inner) if *role == word[0] => path_targets(inner, &word[1..]),
        Concept::And(parts) => parts
            .iter()
            .flat_map(|part| path_targets(part, word))
            .collect(),
        _ => Vec::new(),
    }
}

struct Proposals<'a> {
    source: &'a Ontology,
    limit: usize,
    seen: BTreeSet<String>,
    queries: Vec<ExpressionConsequence>,
    truncated: bool,
}

impl Proposals<'_> {
    fn push(&mut self, query: ExpressionConsequence) {
        if matches!(&query, ExpressionConsequence::Subsumption { sub, sup }
            if projection(sub, sup)
                || matches!((sub, sup), (Concept::Named(_), Concept::Named(_)))
                // A -> (A and E) adds no connection beyond A -> E. The
                // component features have their own proposals.
                || matches!(sup, Concept::And(parts) if parts.iter().any(|p| projection(sub, p))))
            || matches!(
                &query,
                ExpressionConsequence::Instance {
                    class: Concept::Named(_),
                    ..
                }
            )
            || asserted(self.source, &query)
        {
            return;
        }
        let key = query_key(&query);
        if self.seen.contains(&key) {
            return;
        }
        if self.queries.len() >= self.limit {
            self.truncated = true;
            return;
        }
        self.seen.insert(key);
        self.queries.push(query);
    }
}

/// Correlated successor features precede simple modal paths, literals and
/// root conjunctions. This prioritizes new relationships under finite budgets;
/// it does not assert that the selected grammar has been exhaustively searched.
fn proposal_rank(expression: &Concept) -> u8 {
    match expression {
        Concept::Exists(_, inner)
            if matches!(inner.as_ref(), Concept::And(parts)
                if parts.iter().any(|p| matches!(p, Concept::Exists(_, _)))) =>
        {
            0
        }
        Concept::Exists(_, _) | Concept::Forall(_, _) => 1,
        Concept::And(_) => 3,
        _ => 2,
    }
}

type Harvest = (
    Vec<ExpressionCandidate>,
    Vec<ExpressionConsequence>,
    BTreeMap<String, ExpressionCheck>,
);

pub(super) fn harvest(
    source: &Ontology,
    options: ExpressionDiscoveryOptions,
    base: &AlchReasoner,
    report: &mut ExpressionDiscoveryReport,
    cancel: Option<&CancellationToken>,
) -> Result<Harvest, ReasonerError> {
    let mut pool = Pool {
        source,
        options,
        entries: BTreeMap::new(),
        limit: false,
    };
    source_expressions(source, &mut pool);
    let classes: Vec<_> = (0..source.interner().concept_count())
        .map(|raw| ConceptName::from_raw(raw as u32))
        .filter(|c| public_class(source, *c))
        .collect();
    let individuals: Vec<_> = (0..source.interner().individual_count())
        .map(|raw| IndividualName::from_raw(raw as u32))
        .filter(|i| source.interner().is_named_individual(*i))
        .collect();
    let mut eligibility = BTreeMap::new();
    // Named ABox contexts already have a consistent base completion; each
    // class context uses a separate fresh full-source existential probe.
    for &individual in &individuals {
        check_cancel(cancel)?;
        if report.contexts_considered >= options.max_contexts {
            report.context_limit_reached = true;
            break;
        }
        report.contexts_considered += 1;
        if let Some(node) = base.tableau.abox.node_for_individual(individual) {
            motif_context(
                source,
                base,
                node,
                options,
                ExpressionOrigin::IndividualContext(individual),
                &mut pool,
                report,
            );
        }
    }
    for &class in &classes {
        check_cancel(cancel)?;
        if report.contexts_considered >= options.max_contexts {
            report.context_limit_reached = true;
            break;
        }
        if !report.budget.consume_call() {
            break;
        }
        report.contexts_considered += 1;
        let expression = Concept::Named(class);
        let (mut reasoner, probe) = expression_probe(source, &expression)?;
        let status = match check_consistency(&mut reasoner, cancel)? {
            Consistency::Consistent => {
                if let Some(node) = reasoner.tableau.abox.node_for_individual(probe) {
                    motif_context(
                        source,
                        &reasoner,
                        node,
                        options,
                        ExpressionOrigin::ClassContext(class),
                        &mut pool,
                        report,
                    );
                }
                ExpressionCheck::Yes
            }
            Consistency::Inconsistent => {
                report.unsatisfiable_antecedents += 1;
                ExpressionCheck::No
            }
            Consistency::Unknown => {
                report.unknown_antecedents += 1;
                ExpressionCheck::Unknown
            }
        };
        eligibility.insert(expression_key(&expression), status);
    }
    let mut proposals = Proposals {
        source,
        limit: options.max_candidates,
        seen: BTreeSet::new(),
        queries: Vec::new(),
        truncated: false,
    };
    // Select only modal-root role rewrites. Root conjunction wrappers add no
    // new role connection beyond their feature components. The target is added
    // to the same pool; every selected query is still independently certified.
    let (role_rewrites, rewrite_limit) = rewrites(source, options.max_candidates);
    report.candidate_limit_reached |= rewrite_limit;
    let original: Vec<_> = pool
        .entries
        .values()
        .filter(|e| matches!(e.expression, Concept::Exists(_, _)))
        .map(|e| e.expression.clone())
        .collect();
    let mut role_queries: BTreeMap<String, Vec<ExpressionConsequence>> = BTreeMap::new();
    let mut role_query_count = 0usize;
    'rewrites: for sub in &original {
        for (word, super_role) in &role_rewrites {
            for target in path_targets(sub, word) {
                if role_query_count >= options.max_candidates {
                    report.candidate_limit_reached = true;
                    break 'rewrites;
                }
                if let Some(sup) = pool.insert(
                    &Concept::exists(*super_role, target),
                    ExpressionOrigin::RoleRewrite,
                ) {
                    role_queries.entry(expression_key(sub)).or_default().push(
                        ExpressionConsequence::Subsumption {
                            sub: sub.clone(),
                            sup,
                        },
                    );
                    role_query_count += 1;
                }
            }
        }
    }
    let mut expressions: Vec<_> = pool.entries.into_values().collect();
    expressions.sort_by_key(|e| {
        (
            proposal_rank(&e.expression),
            e.cost,
            expression_key(&e.expression),
        )
    });
    report.expression_limit_reached |= pool.limit;
    // Generalize each selected motif across source classes before moving on
    // to conjunction wrappers. Completion origin is not eligibility: a fresh
    // class probe can be blocked by an existing witness and expose fewer edges
    // than a named ABox context. Every class connection needs its own denial.
    'expressions: for entry in &expressions {
        if let Some(queries) = role_queries.remove(&expression_key(&entry.expression)) {
            for query in queries {
                proposals.push(query);
                if proposals.truncated {
                    break 'expressions;
                }
            }
        }
        for &class in &classes {
            proposals.push(ExpressionConsequence::Subsumption {
                sub: Concept::Named(class),
                sup: entry.expression.clone(),
            });
            proposals.push(ExpressionConsequence::Subsumption {
                sub: entry.expression.clone(),
                sup: Concept::Named(class),
            });
            if proposals.truncated {
                break 'expressions;
            }
        }
        for &individual in &individuals {
            proposals.push(ExpressionConsequence::Instance {
                individual,
                class: entry.expression.clone(),
            });
            if proposals.truncated {
                break 'expressions;
            }
        }
    }
    report.candidate_limit_reached |= proposals.truncated;
    Ok((expressions, proposals.queries, eligibility))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn a(n: u32) -> Concept {
        Concept::Named(ConceptName::from_raw(n))
    }

    #[test]
    fn canonical_grammar_discards_contradictions_and_preserves_shared_witnesses() {
        let role = Role::Atomic(sroiq_syntax::RoleName::from_raw(0));
        assert_eq!(
            canonical_expression(&Concept::and([a(1), a(0), a(1)])),
            Some(Concept::and([a(0), a(1)]))
        );
        assert!(canonical_expression(&Concept::and([a(0), Concept::not(a(0))])).is_none());
        let shared = Concept::exists(role, Concept::and([a(0), Concept::exists(role, a(1))]));
        assert!(in_grammar(&shared));
        assert_eq!(expression_cost(&shared), 7);
        assert_eq!(modal_depth(&shared), 2);
        assert_ne!(
            canonical_expression(&shared),
            canonical_expression(&Concept::and([
                Concept::exists(role, a(0)),
                Concept::exists(role, Concept::exists(role, a(1))),
            ]))
        );
    }
}
