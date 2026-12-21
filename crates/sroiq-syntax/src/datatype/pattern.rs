//! XML Schema regular expressions and exact regular-language products.
//!
//! XSD regexes are implicitly anchored and use a dialect that differs from
//! the Rust regex language. We translate that dialect to `regex-syntax` HIR,
//! compile the HIR to a small Thompson NFA, and keep the NFA available to both
//! literal checking and symbolic witness construction. Boolean data-range
//! operations are evaluated over a lazy product of those NFAs, so complements
//! and intersections remain exact without first constructing a potentially
//! exponential DFA.

use super::constraints::FiniteDomainUnknown;
use super::foreign::LengthSet;
use regex_syntax::ParserBuilder;
use regex_syntax::hir::{Class, Hir, HirKind, Repetition};
use rustc_hash::FxHashSet;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap};
use std::str;
use std::sync::{Arc, OnceLock};

const MAX_PATTERN_BYTES: usize = 64 * 1024;
const MAX_NFA_STATES: usize = 4_096;
const MAX_PRODUCT_STATES: usize = 65_536;

const XML_RANGES: &[(u32, u32)] = &[
    (0x09, 0x0a),
    (0x0d, 0x0d),
    (0x20, 0xd7ff),
    (0xe000, 0xfffd),
    (0x10000, 0x10ffff),
];

const NAME_START: &str = concat!(
    ":A-Z_a-z",
    "\\x{C0}-\\x{D6}\\x{D8}-\\x{F6}\\x{F8}-\\x{2FF}",
    "\\x{370}-\\x{37D}\\x{37F}-\\x{1FFF}",
    "\\x{200C}-\\x{200D}\\x{2070}-\\x{218F}",
    "\\x{2C00}-\\x{2FEF}\\x{3001}-\\x{D7FF}",
    "\\x{F900}-\\x{FDCF}\\x{FDF0}-\\x{FFFD}",
    "\\x{10000}-\\x{EFFFF}"
);
const NAME_CHAR: &str = concat!(
    ":A-Z_a-z",
    "\\x{C0}-\\x{D6}\\x{D8}-\\x{F6}\\x{F8}-\\x{2FF}",
    "\\x{370}-\\x{37D}\\x{37F}-\\x{1FFF}",
    "\\x{200C}-\\x{200D}\\x{2070}-\\x{218F}",
    "\\x{2C00}-\\x{2FEF}\\x{3001}-\\x{D7FF}",
    "\\x{F900}-\\x{FDCF}\\x{FDF0}-\\x{FFFD}",
    "\\x{10000}-\\x{EFFFF}",
    "-.0-9\\x{B7}\\x{300}-\\x{36F}\\x{203F}-\\x{2040}"
);

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct XsdPattern {
    nfa: Arc<Nfa>,
}

impl XsdPattern {
    pub(super) fn compile(source: &str) -> Result<Self, String> {
        if source.len() > MAX_PATTERN_BYTES {
            return Err(format!(
                "XSD pattern is {} bytes; limit is {MAX_PATTERN_BYTES}",
                source.len()
            ));
        }
        let translated = translate_xsd(source)?;
        let hir = ParserBuilder::new()
            .nest_limit(256)
            .octal(false)
            .utf8(true)
            .unicode(true)
            .crlf(true)
            .build()
            .parse(&translated)
            .map_err(|error| format!("invalid XSD regex {source:?}: {error}"))?;
        reject_rust_extensions(&hir)?;
        let mut builder = NfaBuilder::default();
        let fragment = builder.compile(&hir)?;
        Ok(Self {
            nfa: Arc::new(builder.finish(fragment)),
        })
    }

    pub(super) fn is_match(&self, value: &str) -> bool {
        let mut state = self.nfa.start_subset();
        for character in value.chars() {
            state = self.nfa.step(&state, character as u32);
            if state.is_empty() {
                return false;
            }
        }
        self.nfa.accepts(&state)
    }
}

/// Evaluate an unanchored XPath/SPARQL/SHACL regular expression against `value`
/// with optional flag characters (`"i"` case-insensitive, `"s"` dot matches
/// newline, `"m"` multiline `^`/`$`, `"x"` ignore whitespace).
///
/// Uses a bounded Thompson NFA (linear time in `value.len()`, immune to
/// catastrophic backtracking).
pub(super) fn regex_matches_with_flags(
    pattern: &str,
    value: &str,
    flags: Option<&str>,
) -> Result<bool, String> {
    if pattern.len() > MAX_PATTERN_BYTES {
        return Err(format!(
            "regex pattern is {} bytes; limit is {MAX_PATTERN_BYTES}",
            pattern.len()
        ));
    }
    let mut case_insensitive = false;
    let mut dot_matches_new_line = false;
    let mut multi_line = false;
    let mut ignore_whitespace = false;
    if let Some(f) = flags {
        for ch in f.chars() {
            match ch {
                'i' => case_insensitive = true,
                's' => dot_matches_new_line = true,
                'm' => multi_line = true,
                'x' => ignore_whitespace = true,
                other => return Err(format!("unsupported regex flag '{other}'")),
            }
        }
    }

    // Parse top-level `^` / `$` anchors cleanly (outside character classes /
    // escapes). For alternations like `^foo$|^bar$`, check top-level branches.
    let top_branches = split_top_level_alternation(pattern);
    if top_branches.len() > 1
        && top_branches
            .iter()
            .any(|b| b.starts_with('^') || ends_with_unescaped_dollar(b))
    {
        for branch in top_branches {
            if regex_matches_with_flags(branch, value, flags)? {
                return Ok(true);
            }
        }
        return Ok(false);
    }

    let mut body = pattern;
    let anchor_start = if let Some(rest) = body.strip_prefix('^') {
        body = rest;
        true
    } else {
        false
    };
    let anchor_end = if ends_with_unescaped_dollar(body) {
        body = &body[..body.len() - 1];
        true
    } else {
        false
    };

    let hir = ParserBuilder::new()
        .nest_limit(256)
        .octal(false)
        .utf8(true)
        .unicode(true)
        .case_insensitive(case_insensitive)
        .dot_matches_new_line(dot_matches_new_line)
        .multi_line(false)
        .ignore_whitespace(ignore_whitespace)
        .build()
        .parse(body)
        .map_err(|error| format!("invalid regex {pattern:?}: {error}"))?;

    let mut builder = NfaBuilder::default();
    let fragment = builder.compile(&hir)?;
    let nfa = builder.finish(fragment);

    let run_single = |text: &str| -> bool {
        let start = nfa.start_subset();
        if anchor_start && anchor_end {
            let mut state = start;
            for ch in text.chars() {
                state = nfa.step(&state, ch as u32);
                if state.is_empty() {
                    return false;
                }
            }
            return nfa.accepts(&state);
        }
        if anchor_start {
            let mut state = start;
            if nfa.accepts(&state) {
                return true;
            }
            for ch in text.chars() {
                state = nfa.step(&state, ch as u32);
                if state.is_empty() {
                    return false;
                }
                if nfa.accepts(&state) {
                    return true;
                }
            }
            return false;
        }
        if anchor_end {
            let mut state = start.clone();
            for ch in text.chars() {
                state = nfa.step(&state, ch as u32);
                state.extend_from_slice(&start);
                state.sort_unstable();
                state.dedup();
            }
            return nfa.accepts(&state);
        }
        // Unanchored substring search in linear time: inject `start` before
        // every character.
        let mut state = start.clone();
        if nfa.accepts(&state) {
            return true;
        }
        for ch in text.chars() {
            state = nfa.step(&state, ch as u32);
            if nfa.accepts(&state) {
                return true;
            }
            state.extend_from_slice(&start);
            state.sort_unstable();
            state.dedup();
            if nfa.accepts(&state) {
                return true;
            }
        }
        false
    };

    if multi_line && (anchor_start || anchor_end) {
        Ok(value.split('\n').any(run_single))
    } else {
        Ok(run_single(value))
    }
}

fn ends_with_unescaped_dollar(s: &str) -> bool {
    if !s.ends_with('$') {
        return false;
    }
    let mut backslashes = 0usize;
    for b in s[..s.len() - 1].bytes().rev() {
        if b == b'\\' {
            backslashes += 1;
        } else {
            break;
        }
    }
    backslashes % 2 == 0
}

fn split_top_level_alternation(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut start = 0usize;
    let mut paren_depth = 0usize;
    let mut in_class = false;
    let mut escaped = false;
    for (idx, ch) in s.char_indices() {
        if escaped {
            escaped = false;
            continue;
        }
        match ch {
            '\\' => escaped = true,
            '[' if !in_class => in_class = true,
            ']' if in_class => in_class = false,
            '(' if !in_class => paren_depth += 1,
            ')' if !in_class => paren_depth = paren_depth.saturating_sub(1),
            '|' if !in_class && paren_depth == 0 => {
                out.push(&s[start..idx]);
                start = idx + 1;
            }
            _ => {}
        }
    }
    out.push(&s[start..]);
    out
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct StringLanguage {
    expression: LanguageExpression,
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum LanguageExpression {
    Lengths(LengthSet),
    Pattern(XsdPattern),
    And(Box<Self>, Box<Self>),
    Or(Box<Self>, Box<Self>),
    Not(Box<Self>),
}

impl StringLanguage {
    pub(super) fn lengths(lengths: LengthSet) -> Self {
        Self {
            expression: LanguageExpression::Lengths(lengths),
        }
    }

    pub(super) fn pattern(pattern: XsdPattern) -> Self {
        Self {
            expression: LanguageExpression::Pattern(pattern),
        }
    }

    pub(super) fn intersection(&self, other: &Self) -> Self {
        Self {
            expression: LanguageExpression::And(
                Box::new(self.expression.clone()),
                Box::new(other.expression.clone()),
            ),
        }
    }

    pub(super) fn union(&self, other: &Self) -> Self {
        Self {
            expression: LanguageExpression::Or(
                Box::new(self.expression.clone()),
                Box::new(other.expression.clone()),
            ),
        }
    }

    pub(super) fn complement(&self) -> Self {
        Self {
            expression: LanguageExpression::Not(Box::new(self.expression.clone())),
        }
    }

    pub(super) fn contains(&self, value: &str) -> bool {
        let mut acceptances = Vec::new();
        self.expression.pattern_acceptances(value, &mut acceptances);
        let mut cursor = 0;
        self.expression
            .evaluate(value.chars().count() as u64, &acceptances, &mut cursor)
    }

    /// Return up to `limit` shortest distinct members outside `blocked`.
    /// Exhausting the finite product is a proof that no further member exists.
    pub(super) fn candidates(
        &self,
        blocked: &[String],
        limit: usize,
        byte_budget: usize,
    ) -> Result<Vec<String>, FiniteDomainUnknown> {
        let mut blocked = blocked
            .iter()
            .map(|value| value.chars().collect::<Vec<_>>())
            .collect::<Vec<_>>();
        let mut result = Vec::with_capacity(limit);
        let mut remaining_bytes = byte_budget;
        while result.len() < limit {
            let Some(value) = self.shortest_outside(&blocked, remaining_bytes)? else {
                break;
            };
            remaining_bytes = remaining_bytes
                .checked_sub(value.len())
                .ok_or(FiniteDomainUnknown::ValueLimit)?;
            blocked.push(value.chars().collect());
            result.push(value);
        }
        Ok(result)
    }

    fn shortest_outside(
        &self,
        blocked: &[Vec<char>],
        byte_budget: usize,
    ) -> Result<Option<String>, FiniteDomainUnknown> {
        let mut patterns = Vec::new();
        let mut pattern_indices = Vec::new();
        self.expression
            .collect_patterns(&mut patterns, &mut pattern_indices);
        let length_cutoff = self.expression.length_cutoff();
        let start = ProductState {
            subsets: patterns
                .iter()
                .map(|pattern| pattern.start_subset())
                .collect(),
            length: 0,
            blocked: (0..blocked.len()).collect(),
            blocked_depth: (!blocked.is_empty()).then_some(0),
        };
        let mut start_cursor = 0;
        let (start_can_accept, _) = self.expression.bounds_from(
            start.length,
            &start.subsets,
            &pattern_indices,
            &mut start_cursor,
        );
        if !start_can_accept {
            return Ok(None);
        }
        let mut heap = BinaryHeap::new();
        let mut nodes = vec![(start, String::new())];
        heap.push(Reverse((0usize, 0usize, 0usize)));
        let mut visited = FxHashSet::default();
        let mut truncated = false;

        while let Some(Reverse((_bytes, depth, node_index))) = heap.pop() {
            let (state, word) = nodes[node_index].clone();
            if !visited.insert(state.clone()) {
                continue;
            }
            if visited.len() > MAX_PRODUCT_STATES {
                return Err(FiniteDomainUnknown::ValueLimit);
            }
            let mut cursor = 0;
            let blocked_here = state
                .blocked
                .iter()
                .any(|&index| blocked[index].len() == depth);
            if !blocked_here
                && self.expression.evaluate_product(
                    state.length,
                    &state.subsets,
                    &patterns,
                    &pattern_indices,
                    &mut cursor,
                )
            {
                return Ok(Some(word));
            }

            let representatives = transition_representatives(
                &patterns,
                &state.subsets,
                blocked,
                &state.blocked,
                depth,
            );
            for character in representatives {
                let subsets: Vec<Vec<usize>> = patterns
                    .iter()
                    .zip(&state.subsets)
                    .map(|(pattern, subset)| pattern.step(subset, character as u32))
                    .collect();
                let next_length = state.length.saturating_add(1).min(length_cutoff);
                let mut bounds_cursor = 0;
                let (can_accept, _) = self.expression.bounds_from(
                    next_length,
                    &subsets,
                    &pattern_indices,
                    &mut bounds_cursor,
                );
                if !can_accept {
                    continue;
                }
                let next_bytes = word.len() + character.len_utf8();
                if next_bytes > byte_budget {
                    truncated = true;
                    continue;
                }
                let next_blocked = state
                    .blocked
                    .iter()
                    .copied()
                    .filter(|&index| blocked[index].get(depth) == Some(&character))
                    .collect::<Vec<_>>();
                let next_depth = depth + 1;
                let next = ProductState {
                    subsets,
                    length: next_length,
                    blocked_depth: (!next_blocked.is_empty()).then_some(next_depth),
                    blocked: next_blocked,
                };
                let mut next_word = word.clone();
                next_word.push(character);
                let next_index = nodes.len();
                nodes.push((next, next_word));
                heap.push(Reverse((next_bytes, next_depth, next_index)));
            }
        }
        if truncated {
            Err(FiniteDomainUnknown::ValueLimit)
        } else {
            Ok(None)
        }
    }
}

impl LanguageExpression {
    fn collect_patterns<'a>(&'a self, unique: &mut Vec<&'a Nfa>, indices: &mut Vec<usize>) {
        match self {
            Self::Lengths(_) => {}
            Self::Pattern(pattern) => {
                let nfa: &Nfa = &pattern.nfa;
                let index = unique
                    .iter()
                    .position(|existing| std::ptr::eq(*existing, nfa) || *existing == nfa)
                    .unwrap_or_else(|| {
                        let next = unique.len();
                        unique.push(nfa);
                        next
                    });
                indices.push(index);
            }
            Self::And(left, right) | Self::Or(left, right) => {
                left.collect_patterns(unique, indices);
                right.collect_patterns(unique, indices);
            }
            Self::Not(inner) => inner.collect_patterns(unique, indices),
        }
    }

    fn pattern_acceptances(&self, value: &str, output: &mut Vec<bool>) {
        match self {
            Self::Lengths(_) => {}
            Self::Pattern(pattern) => output.push(pattern.is_match(value)),
            Self::And(left, right) | Self::Or(left, right) => {
                left.pattern_acceptances(value, output);
                right.pattern_acceptances(value, output);
            }
            Self::Not(inner) => inner.pattern_acceptances(value, output),
        }
    }

    fn evaluate(&self, length: u64, patterns: &[bool], cursor: &mut usize) -> bool {
        match self {
            Self::Lengths(lengths) => lengths.contains(length),
            Self::Pattern(_) => {
                let value = patterns[*cursor];
                *cursor += 1;
                value
            }
            Self::And(left, right) => {
                // Evaluate both operands so the pattern cursor remains aligned.
                let left = left.evaluate(length, patterns, cursor);
                let right = right.evaluate(length, patterns, cursor);
                left && right
            }
            Self::Or(left, right) => {
                let left = left.evaluate(length, patterns, cursor);
                let right = right.evaluate(length, patterns, cursor);
                left || right
            }
            Self::Not(inner) => !inner.evaluate(length, patterns, cursor),
        }
    }

    fn evaluate_product(
        &self,
        length: u64,
        subsets: &[Vec<usize>],
        patterns: &[&Nfa],
        indices: &[usize],
        cursor: &mut usize,
    ) -> bool {
        match self {
            Self::Lengths(lengths) => lengths.contains(length),
            Self::Pattern(_) => {
                let index = indices[*cursor];
                *cursor += 1;
                patterns[index].accepts(&subsets[index])
            }
            Self::And(left, right) => {
                let left = left.evaluate_product(length, subsets, patterns, indices, cursor);
                let right = right.evaluate_product(length, subsets, patterns, indices, cursor);
                left && right
            }
            Self::Or(left, right) => {
                let left = left.evaluate_product(length, subsets, patterns, indices, cursor);
                let right = right.evaluate_product(length, subsets, patterns, indices, cursor);
                left || right
            }
            Self::Not(inner) => !inner.evaluate_product(length, subsets, patterns, indices, cursor),
        }
    }

    /// Conservative `(can_be_true, can_be_false)` bounds over every extension
    /// from `(length, subsets)`, where `length` is clamped at `length_cutoff`.
    fn bounds_from(
        &self,
        length: u64,
        subsets: &[Vec<usize>],
        indices: &[usize],
        cursor: &mut usize,
    ) -> (bool, bool) {
        match self {
            Self::Lengths(lengths) => (
                lengths.contains_any_at_least(length),
                !lengths.contains_all_at_least(length),
            ),
            Self::Pattern(_) => {
                let subset = &subsets[indices[*cursor]];
                *cursor += 1;
                if subset.is_empty() {
                    (false, true)
                } else {
                    (true, true)
                }
            }
            Self::And(left, right) => {
                let (left_true, left_false) = left.bounds_from(length, subsets, indices, cursor);
                let (right_true, right_false) = right.bounds_from(length, subsets, indices, cursor);
                (left_true && right_true, left_false || right_false)
            }
            Self::Or(left, right) => {
                let (left_true, left_false) = left.bounds_from(length, subsets, indices, cursor);
                let (right_true, right_false) = right.bounds_from(length, subsets, indices, cursor);
                (left_true || right_true, left_false && right_false)
            }
            Self::Not(inner) => {
                let (inner_true, inner_false) = inner.bounds_from(length, subsets, indices, cursor);
                (inner_false, inner_true)
            }
        }
    }

    fn length_cutoff(&self) -> u64 {
        match self {
            Self::Lengths(lengths) => lengths.stability_cutoff(),
            Self::Pattern(_) => 0,
            Self::And(left, right) | Self::Or(left, right) => {
                left.length_cutoff().max(right.length_cutoff())
            }
            Self::Not(inner) => inner.length_cutoff(),
        }
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct ProductState {
    subsets: Vec<Vec<usize>>,
    length: u64,
    blocked: Vec<usize>,
    // Distinguishes equal blocked-prefix sets reached at different depths.
    // Once no blocked word shares the prefix, depth is irrelevant to the DFA.
    blocked_depth: Option<usize>,
}

fn transition_representatives(
    patterns: &[&Nfa],
    subsets: &[Vec<usize>],
    blocked: &[Vec<char>],
    live_blocked: &[usize],
    depth: usize,
) -> Vec<char> {
    let mut boundaries = vec![
        0x09, 0x0b, 0x0d, 0x0e, 0x20, 0xd800, 0xe000, 0xfffe, 0x10000, 0x110000,
    ];
    for (pattern, subset) in patterns.iter().zip(subsets) {
        pattern.add_boundaries(subset, &mut boundaries);
    }
    for &index in live_blocked {
        if let Some(character) = blocked[index].get(depth) {
            let point = *character as u32;
            boundaries.push(point);
            if point < 0x10ffff {
                boundaries.push(point + 1);
            }
        }
    }
    boundaries.sort_unstable();
    boundaries.dedup();
    boundaries
        .windows(2)
        .filter_map(|window| {
            let point = window[0];
            (point < window[1] && is_xml_codepoint(point))
                .then(|| char::from_u32(point))
                .flatten()
        })
        .collect()
}

fn is_xml_codepoint(point: u32) -> bool {
    XML_RANGES
        .iter()
        .any(|&(start, end)| start <= point && point <= end)
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Nfa {
    states: Vec<NfaState>,
    live: Vec<bool>,
    start: usize,
    accept: usize,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
struct NfaState {
    epsilon: Vec<usize>,
    edges: Vec<(CharSet, usize)>,
}

impl Nfa {
    fn start_subset(&self) -> Vec<usize> {
        self.closure(&[self.start])
    }

    fn step(&self, subset: &[usize], character: u32) -> Vec<usize> {
        let mut destinations = Vec::new();
        for &state in subset {
            for (set, destination) in &self.states[state].edges {
                if set.contains(character) {
                    destinations.push(*destination);
                }
            }
        }
        destinations.sort_unstable();
        destinations.dedup();
        self.closure(&destinations)
    }

    fn accepts(&self, subset: &[usize]) -> bool {
        subset.binary_search(&self.accept).is_ok()
    }

    fn add_boundaries(&self, subset: &[usize], output: &mut Vec<u32>) {
        for &state in subset {
            for (set, _) in &self.states[state].edges {
                set.add_boundaries(output);
            }
        }
    }

    fn closure(&self, seeds: &[usize]) -> Vec<usize> {
        let mut seen = vec![false; self.states.len()];
        let mut stack = seeds.to_vec();
        while let Some(state) = stack.pop() {
            if seen[state] || !self.live[state] {
                continue;
            }
            seen[state] = true;
            stack.extend(self.states[state].epsilon.iter().copied());
        }
        seen.into_iter()
            .enumerate()
            .filter_map(|(state, seen)| {
                (seen && (state == self.accept || !self.states[state].edges.is_empty()))
                    .then_some(state)
            })
            .collect()
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct CharSet {
    ranges: Vec<(u32, u32)>,
}

impl CharSet {
    fn unicode(class: &regex_syntax::hir::ClassUnicode) -> Self {
        let source = class
            .iter()
            .map(|range| (range.start() as u32, range.end() as u32))
            .collect::<Vec<_>>();
        let mut ranges = Vec::new();
        for (start, end) in source {
            for &(xml_start, xml_end) in XML_RANGES {
                let lower = start.max(xml_start);
                let upper = end.min(xml_end);
                if lower <= upper {
                    ranges.push((lower, upper));
                }
            }
        }
        Self { ranges }
    }

    fn character(character: char) -> Self {
        let point = character as u32;
        Self {
            ranges: is_xml_codepoint(point)
                .then_some((point, point))
                .into_iter()
                .collect(),
        }
    }

    fn contains(&self, character: u32) -> bool {
        self.ranges
            .iter()
            .any(|&(start, end)| start <= character && character <= end)
    }

    fn add_boundaries(&self, output: &mut Vec<u32>) {
        for &(start, end) in &self.ranges {
            output.push(start);
            if end < 0x10ffff {
                output.push(end + 1);
            } else {
                output.push(0x110000);
            }
        }
    }
}

#[derive(Clone, Copy)]
struct Fragment {
    start: usize,
    end: usize,
}

#[derive(Default)]
struct NfaBuilder {
    states: Vec<NfaState>,
}

impl NfaBuilder {
    fn finish(self, fragment: Fragment) -> Nfa {
        let mut reverse = vec![Vec::new(); self.states.len()];
        for (source, state) in self.states.iter().enumerate() {
            for &target in &state.epsilon {
                reverse[target].push(source);
            }
            for (_, target) in &state.edges {
                reverse[*target].push(source);
            }
        }
        let mut live = vec![false; self.states.len()];
        let mut stack = vec![fragment.end];
        while let Some(state) = stack.pop() {
            if live[state] {
                continue;
            }
            live[state] = true;
            stack.extend(reverse[state].iter().copied());
        }
        Nfa {
            states: self.states,
            live,
            start: fragment.start,
            accept: fragment.end,
        }
    }

    fn state(&mut self) -> Result<usize, String> {
        if self.states.len() == MAX_NFA_STATES {
            return Err(format!("XSD pattern exceeds {MAX_NFA_STATES} NFA states"));
        }
        let state = self.states.len();
        self.states.push(NfaState::default());
        Ok(state)
    }

    fn empty(&mut self) -> Result<Fragment, String> {
        let start = self.state()?;
        let end = self.state()?;
        self.states[start].epsilon.push(end);
        Ok(Fragment { start, end })
    }

    fn edge(&mut self, set: CharSet) -> Result<Fragment, String> {
        let start = self.state()?;
        let end = self.state()?;
        if !set.ranges.is_empty() {
            self.states[start].edges.push((set, end));
        }
        Ok(Fragment { start, end })
    }

    fn concatenate(&mut self, left: Fragment, right: Fragment) -> Fragment {
        self.states[left.end].epsilon.push(right.start);
        Fragment {
            start: left.start,
            end: right.end,
        }
    }

    fn alternate(&mut self, parts: Vec<Fragment>) -> Result<Fragment, String> {
        let start = self.state()?;
        let end = self.state()?;
        for part in parts {
            self.states[start].epsilon.push(part.start);
            self.states[part.end].epsilon.push(end);
        }
        Ok(Fragment { start, end })
    }

    fn optional(&mut self, part: Fragment) -> Result<Fragment, String> {
        let empty = self.empty()?;
        self.alternate(vec![empty, part])
    }

    fn star(&mut self, part: Fragment) -> Result<Fragment, String> {
        let start = self.state()?;
        let end = self.state()?;
        self.states[start].epsilon.extend([end, part.start]);
        self.states[part.end].epsilon.extend([end, part.start]);
        Ok(Fragment { start, end })
    }

    fn compile(&mut self, hir: &Hir) -> Result<Fragment, String> {
        match hir.kind() {
            HirKind::Empty => self.empty(),
            HirKind::Literal(literal) => {
                let literal = str::from_utf8(&literal.0)
                    .map_err(|_| "XSD regex literal is not UTF-8".to_owned())?;
                let mut fragment = self.empty()?;
                for character in literal.chars() {
                    let next = self.edge(CharSet::character(character))?;
                    fragment = self.concatenate(fragment, next);
                }
                Ok(fragment)
            }
            HirKind::Class(Class::Unicode(class)) => self.edge(CharSet::unicode(class)),
            HirKind::Class(Class::Bytes(_)) => {
                Err("byte-mode expressions are not part of the XSD regex language".into())
            }
            HirKind::Look(_) => Err("look-around is not part of the XSD regex language".into()),
            HirKind::Capture(capture) => self.compile(&capture.sub),
            HirKind::Concat(parts) => {
                let mut fragment = self.empty()?;
                for part in parts {
                    let next = self.compile(part)?;
                    fragment = self.concatenate(fragment, next);
                }
                Ok(fragment)
            }
            HirKind::Alternation(parts) => {
                let parts = parts
                    .iter()
                    .map(|part| self.compile(part))
                    .collect::<Result<Vec<_>, _>>()?;
                self.alternate(parts)
            }
            HirKind::Repetition(repetition) => self.repeat(repetition),
        }
    }

    fn repeat(&mut self, repetition: &Repetition) -> Result<Fragment, String> {
        let mut result = self.empty()?;
        for _ in 0..repetition.min {
            let part = self.compile(&repetition.sub)?;
            result = self.concatenate(result, part);
        }
        match repetition.max {
            Some(max) => {
                for _ in repetition.min..max {
                    let part = self.compile(&repetition.sub)?;
                    let optional = self.optional(part)?;
                    result = self.concatenate(result, optional);
                }
            }
            None => {
                let part = self.compile(&repetition.sub)?;
                let star = self.star(part)?;
                result = self.concatenate(result, star);
            }
        }
        Ok(result)
    }
}

fn reject_rust_extensions(hir: &Hir) -> Result<(), String> {
    if let HirKind::Repetition(repetition) = hir.kind()
        && !repetition.greedy
    {
        return Err("lazy repetition is not part of the XSD regex language".into());
    }
    for child in hir.kind().subs() {
        reject_rust_extensions(child)?;
    }
    Ok(())
}

fn translate_xsd(source: &str) -> Result<String, String> {
    let characters = source.chars().collect::<Vec<_>>();
    let mut index = 0;
    let mut output = String::with_capacity(source.len());
    while index < characters.len() {
        match characters[index] {
            '[' => output.push_str(&translate_class(&characters, &mut index)?),
            '\\' => output.push_str(&translate_escape(&characters, &mut index)?),
            '^' | '$' => {
                output.push('\\');
                output.push(characters[index]);
                index += 1;
            }
            '(' if characters.get(index + 1) == Some(&'?') => {
                return Err(
                    "inline flags and look-around are not part of the XSD regex language".into(),
                );
            }
            character => {
                output.push(character);
                index += 1;
            }
        }
    }
    Ok(output)
}

fn translate_class(characters: &[char], index: &mut usize) -> Result<String, String> {
    debug_assert_eq!(characters[*index], '[');
    *index += 1;
    let mut base = String::new();
    while *index < characters.len() {
        if characters[*index] == ']' {
            *index += 1;
            return Ok(format!("[{base}]"));
        }
        if characters[*index] == '-' && characters.get(*index + 1) == Some(&'[') {
            *index += 1;
            let subtraction = translate_class(characters, index)?;
            if characters.get(*index) != Some(&']') {
                return Err("XSD character-class subtraction must be the final class term".into());
            }
            *index += 1;
            return Ok(format!("[[{base}]--{subtraction}]"));
        }
        if characters[*index] == '\\' {
            base.push_str(&translate_escape(characters, index)?);
        } else {
            base.push(characters[*index]);
            *index += 1;
        }
    }
    Err("unterminated XSD character class".into())
}

fn translate_escape(characters: &[char], index: &mut usize) -> Result<String, String> {
    debug_assert_eq!(characters[*index], '\\');
    *index += 1;
    let escaped = *characters
        .get(*index)
        .ok_or_else(|| "trailing escape in XSD regex".to_owned())?;
    *index += 1;
    let class = |body: &str| format!("[{body}]");
    match escaped {
        'i' => Ok(class(NAME_START)),
        'I' => Ok(class(&format!("^{NAME_START}"))),
        'c' => Ok(class(NAME_CHAR)),
        'C' => Ok(class(&format!("^{NAME_CHAR}"))),
        'd' => Ok(class("\\p{Nd}")),
        'D' => Ok(class("\\P{Nd}")),
        's' => Ok(class("\\x{9}\\x{A}\\x{D}\\x{20}")),
        'S' => Ok(class("^\\x{9}\\x{A}\\x{D}\\x{20}")),
        'w' => Ok(class("^\\p{P}\\p{Z}\\p{C}")),
        'W' => Ok(class("\\p{P}\\p{Z}\\p{C}")),
        'p' | 'P' => translate_property(characters, index, escaped),
        // XSD permits escaping its metacharacters and the XML whitespace
        // escapes. `regex-syntax` assigns the same meaning to these forms.
        'n' | 'r' | 't' | '\\' | '|' | '.' | '-' | '?' | '*' | '+' | '{' | '}' | '(' | ')'
        | '[' | ']' | '^' | '$' => Ok(format!("\\{escaped}")),
        _ => Err(format!("unknown XSD regex escape \\{escaped}")),
    }
}

fn translate_property(
    characters: &[char],
    index: &mut usize,
    polarity: char,
) -> Result<String, String> {
    if characters.get(*index) != Some(&'{') {
        return Err(format!("\\{polarity} must be followed by a property name"));
    }
    *index += 1;
    let start = *index;
    while *index < characters.len() && characters[*index] != '}' {
        *index += 1;
    }
    if *index == characters.len() {
        return Err("unterminated Unicode property in XSD regex".into());
    }
    let name = characters[start..*index].iter().collect::<String>();
    *index += 1;
    if let Some(block) = name.strip_prefix("Is") {
        let (start, end) = unicode_block(block)
            .ok_or_else(|| format!("unknown Unicode block {block:?} in XSD regex"))?;
        if polarity == 'P' {
            Ok(format!("[^\\x{{{start:X}}}-\\x{{{end:X}}}]"))
        } else {
            Ok(format!("[\\x{{{start:X}}}-\\x{{{end:X}}}]"))
        }
    } else if is_xsd_category(&name) {
        Ok(format!("\\{polarity}{{{name}}}"))
    } else {
        Err(format!("unknown Unicode category {name:?} in XSD regex"))
    }
}

fn is_xsd_category(name: &str) -> bool {
    matches!(
        name,
        "L" | "Lu"
            | "Ll"
            | "Lt"
            | "Lm"
            | "Lo"
            | "M"
            | "Mn"
            | "Mc"
            | "Me"
            | "N"
            | "Nd"
            | "Nl"
            | "No"
            | "P"
            | "Pc"
            | "Pd"
            | "Ps"
            | "Pe"
            | "Pi"
            | "Pf"
            | "Po"
            | "Z"
            | "Zs"
            | "Zl"
            | "Zp"
            | "S"
            | "Sm"
            | "Sc"
            | "Sk"
            | "So"
            | "C"
            | "Cc"
            | "Cf"
            | "Cs"
            | "Co"
            | "Cn"
    )
}

fn unicode_block(name: &str) -> Option<(u32, u32)> {
    static BLOCKS: OnceLock<BTreeMap<String, (u32, u32)>> = OnceLock::new();
    let blocks = BLOCKS.get_or_init(|| {
        let mut blocks = BTreeMap::new();
        for block in [
            unicode_blocks::HIGH_SURROGATES,
            unicode_blocks::HIGH_PRIVATE_USE_SURROGATES,
            unicode_blocks::LOW_SURROGATES,
        ] {
            blocks.insert(
                canonical_block_name(block.name()),
                (block.start(), block.end()),
            );
        }
        let mut point = 0u32;
        while point <= 0x10ffff {
            let Some(character) = char::from_u32(point) else {
                point += 1;
                continue;
            };
            let Some(block) = unicode_blocks::find_unicode_block(character) else {
                point += 1;
                continue;
            };
            blocks.insert(
                canonical_block_name(block.name()),
                (block.start(), block.end()),
            );
            point = block.end().saturating_add(1);
        }
        blocks
    });
    blocks.get(&canonical_block_name(name)).copied()
}

fn canonical_block_name(name: &str) -> String {
    name.chars()
        .filter(|character| character.is_ascii_alphanumeric())
        .flat_map(char::to_lowercase)
        .collect()
}

/// Complete, minimal-boundary deterministic finite automaton compiled from an
/// XSD 1.1 regular expression (`Facet::Pattern`) for kernel-replayed Lean 4
/// proof export.
///
/// States are indexed `0..num_states`. Every state's `transitions` list holds
/// sorted, disjoint inclusive Unicode scalar value intervals `(lo, hi, next)`
/// covering all non-sink edges; any code point not matched transitions to
/// `sink_state` (which is always non-accepting and self-looping).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompiledPatternDfa {
    pub num_states: usize,
    pub start: usize,
    pub sink: usize,
    pub accept: Vec<bool>,
    pub transitions: Vec<Vec<(u32, u32, usize)>>,
}

impl CompiledPatternDfa {
    /// Evaluate whether `value` is accepted by this DFA.
    #[must_use]
    pub fn is_match(&self, value: &str) -> bool {
        let mut q = self.start;
        for ch in value.chars() {
            q = self.step(q, ch as u32);
        }
        self.accept.get(q).copied().unwrap_or(false)
    }

    /// Execute one deterministic transition on Unicode scalar `code`.
    #[must_use]
    pub fn step(&self, state: usize, code: u32) -> usize {
        if let Some(edges) = self.transitions.get(state) {
            for &(lo, hi, next) in edges {
                if code >= lo && code <= hi {
                    return next;
                }
            }
        }
        self.sink
    }
}

/// Determinize an XSD 1.1 regex pattern into a bounded [`CompiledPatternDfa`].
///
/// Fails closed (`None`) if the pattern is invalid or determinization exceeds
/// `max_states`.
#[must_use]
pub fn compile_xsd_pattern_dfa(source: &str, max_states: usize) -> Option<CompiledPatternDfa> {
    if max_states < 2 {
        return None;
    }
    let pat = XsdPattern::compile(source).ok()?;
    let nfa = &pat.nfa;
    let start_sub = nfa.start_subset();

    let mut state_map: BTreeMap<Vec<usize>, usize> = BTreeMap::new();
    let mut subsets: Vec<Vec<usize>> = Vec::new();
    let mut accept: Vec<bool> = Vec::new();
    let mut transitions: Vec<Vec<(u32, u32, usize)>> = Vec::new();

    // State 0 is always the dedicated non-accepting sink state (empty NFA subset).
    state_map.insert(Vec::new(), 0);
    subsets.push(Vec::new());
    accept.push(false);
    transitions.push(Vec::new());

    let start = if let Some(&id) = state_map.get(&start_sub) {
        id
    } else {
        let id = subsets.len();
        state_map.insert(start_sub.clone(), id);
        subsets.push(start_sub);
        accept.push(nfa.accepts(&subsets[id]));
        transitions.push(Vec::new());
        id
    };

    let mut cursor = 1usize;
    while cursor < subsets.len() {
        let sub = subsets[cursor].clone();
        let mut boundaries = vec![0u32, 0x11_0000];
        nfa.add_boundaries(&sub, &mut boundaries);
        boundaries.sort_unstable();
        boundaries.dedup();

        let mut edges: Vec<(u32, u32, usize)> = Vec::new();
        for win in boundaries.windows(2) {
            let lo = win[0];
            let hi_excl = win[1];
            if lo >= hi_excl {
                continue;
            }
            let hi = hi_excl - 1;
            let next_sub = nfa.step(&sub, lo);
            let next_id = if let Some(&id) = state_map.get(&next_sub) {
                id
            } else {
                if subsets.len() >= max_states {
                    return None;
                }
                let id = subsets.len();
                let acc = nfa.accepts(&next_sub);
                state_map.insert(next_sub.clone(), id);
                subsets.push(next_sub);
                accept.push(acc);
                transitions.push(Vec::new());
                id
            };
            if next_id == 0 {
                continue;
            }
            if let Some(last) = edges.last_mut()
                && last.2 == next_id
                && last.1 + 1 == lo
            {
                last.1 = hi;
            } else {
                edges.push((lo, hi, next_id));
            }
        }
        transitions[cursor] = edges;
        cursor += 1;
    }

    Some(CompiledPatternDfa {
        num_states: subsets.len(),
        start,
        sink: 0,
        accept,
        transitions,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn xsd_patterns_are_whole_lexical_and_anchors_are_literals() {
        let digits = XsdPattern::compile("[0-9]{3}").unwrap();
        assert!(digits.is_match("123"));
        assert!(!digits.is_match("x123"));
        let anchors = XsdPattern::compile("^a$").unwrap();
        assert!(anchors.is_match("^a$"));
        assert!(!anchors.is_match("a"));
    }

    #[test]
    fn xsd_name_escapes_and_class_subtraction() {
        let name = XsdPattern::compile(r"\i\c*").unwrap();
        assert!(name.is_match("_name-2"));
        assert!(!name.is_match("2name"));
        let consonants = XsdPattern::compile("[a-z-[aeiou]]+").unwrap();
        assert!(consonants.is_match("rhythm"));
        assert!(!consonants.is_match("reasoner"));
    }

    #[test]
    fn unicode_categories_blocks_and_xsd_multicharacter_escapes() {
        assert!(XsdPattern::compile(r"\p{L}+\d+").unwrap().is_match("λ42"));
        assert!(
            XsdPattern::compile(r"\p{IsBasicLatin}+")
                .unwrap()
                .is_match("ASCII")
        );
        assert!(
            !XsdPattern::compile(r"\p{IsBasicLatin}+")
                .unwrap()
                .is_match("λ")
        );
        assert!(XsdPattern::compile(r"\I+").unwrap().is_match("123"));
        assert!(!XsdPattern::compile(r"\I+").unwrap().is_match("name"));
        assert!(XsdPattern::compile(r"\w+").unwrap().is_match("λ42"));
        assert!(!XsdPattern::compile(r"\w+").unwrap().is_match("a-b"));
    }

    #[test]
    fn non_xsd_regex_extensions_are_rejected() {
        for source in [r"(?i:a)", r"a+?", r"\p{Greek}", r"\x41"] {
            assert!(XsdPattern::compile(source).is_err(), "accepted {source:?}");
        }
    }

    #[test]
    fn dot_excludes_xml_line_breaks() {
        let dot = XsdPattern::compile(".").unwrap();
        assert!(dot.is_match("x"));
        assert!(!dot.is_match("\n"));
        assert!(!dot.is_match("\r"));
    }

    #[test]
    fn product_finds_distinct_witnesses_and_proves_exhaustion() {
        let language = StringLanguage::pattern(XsdPattern::compile("a|b").unwrap());
        assert_eq!(
            language.candidates(&[], 3, 32).unwrap(),
            vec!["a".to_owned(), "b".to_owned()]
        );
        let only_b = language.intersection(&StringLanguage::pattern(
            XsdPattern::compile("[^a]").unwrap(),
        ));
        assert_eq!(only_b.candidates(&[], 2, 32).unwrap(), vec!["b"]);
    }

    #[test]
    fn language_composes_with_length_and_complement() {
        let language = StringLanguage::pattern(XsdPattern::compile("a*").unwrap())
            .intersection(&StringLanguage::lengths(LengthSet::bounded(2, Some(2))));
        assert_eq!(language.candidates(&[], 2, 32).unwrap(), vec!["aa"]);
        assert!(language.contains("aa"));
        assert!(!language.contains("a"));
        assert!(language.complement().contains("a"));
    }

    #[test]
    fn boolean_language_product_matches_an_independent_finite_oracle() {
        let words = ["", "a", "b", "aa"];
        let leaves = words
            .iter()
            .map(|word| StringLanguage::pattern(XsdPattern::compile(word).unwrap()))
            .collect::<Vec<_>>();
        let empty = leaves[0].intersection(&leaves[0].complement());
        let language_for_mask = |mask: u8| {
            leaves
                .iter()
                .enumerate()
                .filter(|(index, _)| mask & (1 << index) != 0)
                .fold(empty.clone(), |language, (_, leaf)| language.union(leaf))
        };
        let universe = language_for_mask(0b1111);

        for left in 0..16u8 {
            for right in 0..16u8 {
                for (language, expected) in [
                    (
                        language_for_mask(left).intersection(&language_for_mask(right)),
                        left & right,
                    ),
                    (
                        language_for_mask(left).union(&language_for_mask(right)),
                        left | right,
                    ),
                    (
                        universe.intersection(&language_for_mask(left).complement()),
                        0b1111 ^ left,
                    ),
                ] {
                    let actual = language.candidates(&[], words.len() + 1, 64).unwrap();
                    let expected = words
                        .iter()
                        .enumerate()
                        .filter(|(index, _)| expected & (1 << index) != 0)
                        .map(|(_, word)| (*word).to_owned())
                        .collect::<FxHashSet<_>>();
                    assert_eq!(actual.into_iter().collect::<FxHashSet<_>>(), expected);
                }
            }
        }
    }

    #[test]
    fn dead_branches_and_duplicate_patterns_prove_emptiness_without_budget_truncation() {
        let broad = StringLanguage::pattern(XsdPattern::compile(r"\i\c*").unwrap());
        let narrow = StringLanguage::pattern(XsdPattern::compile("cal[0-9]{3}").unwrap());
        let too_short = StringLanguage::lengths(LengthSet::bounded(0, Some(2)));
        let empty = broad
            .intersection(&narrow)
            .intersection(&broad)
            .intersection(&too_short);
        // Even with a 2-byte budget, dead branches beyond length 2 or outside `cal`
        // are pruned before budget truncation so emptiness remains exact.
        assert_eq!(empty.candidates(&[], 1, 2).unwrap(), Vec::<String>::new());
    }
}
