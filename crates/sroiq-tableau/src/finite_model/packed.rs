//! Exact immutable storage for already source-validated interpretations.
//! Packing changes representation only; it never validates an ontology.
use super::{Budget, CandidateMiss, Interpretation};
use sroiq_syntax::Ontology;
use std::collections::BTreeSet;
use std::mem::size_of;

pub(super) trait ObjectView {
    fn objects(&self) -> usize;
    fn individual(&self, index: usize) -> usize;
    fn class_row(&self, index: usize) -> Vec<bool>;
    fn class_member(&self, index: usize, object: usize) -> bool;
    fn edge(&self, role: usize, x: usize, y: usize) -> bool;
    // Only the original interpretation exposes its exact relation. Retained
    // raw/packed storage keeps the existing membership-based query evaluator.
    fn original_role(&self, _role: usize) -> Option<&BTreeSet<(usize, usize)>> {
        None
    }
}
impl ObjectView for Interpretation {
    fn objects(&self) -> usize {
        self.objects
    }
    fn individual(&self, i: usize) -> usize {
        self.individuals[i]
    }
    fn class_row(&self, i: usize) -> Vec<bool> {
        self.classes[i].clone()
    }
    fn class_member(&self, i: usize, x: usize) -> bool {
        self.classes[i][x]
    }
    fn edge(&self, r: usize, x: usize, y: usize) -> bool {
        self.roles[r].contains(&(x, y))
    }
    fn original_role(&self, role: usize) -> Option<&BTreeSet<(usize, usize)>> {
        Some(&self.roles[role])
    }
}

#[derive(Debug, Eq, PartialEq)]
enum Relation {
    Sparse(Box<[u16]>),
    Dense(Box<[u64]>),
}
impl Relation {
    fn contains(&self, index: usize) -> bool {
        match self {
            Self::Sparse(xs) => xs.binary_search(&(index as u16)).is_ok(),
            Self::Dense(words) => words[index / 64] & (1 << (index % 64)) != 0,
        }
    }
    fn len(&self) -> usize {
        match self {
            Self::Sparse(xs) => xs.len(),
            Self::Dense(words) => words.iter().map(|w| w.count_ones() as usize).sum(),
        }
    }
    fn payload_bytes(&self) -> usize {
        match self {
            Self::Sparse(xs) => xs.len() * size_of::<u16>(),
            Self::Dense(xs) => xs.len() * size_of::<u64>(),
        }
    }
}

type DataRow = Box<[(u16, i128)]>;

#[derive(Debug, Eq, PartialEq)]
pub(super) struct PackedInterpretation {
    objects: usize,
    class_count: usize,
    individuals: Box<[u16]>,
    classes: Box<[u64]>,
    roles: Box<[Relation]>,
    data: Box<[DataRow]>,
}

fn allocate<T>(budget: &Budget<'_>, len: usize) -> Result<(), CandidateMiss> {
    budget.allocate(
        len.checked_mul(size_of::<T>())
            .ok_or(CandidateMiss::Budget)?,
    )
}

impl PackedInterpretation {
    pub(super) fn pack(
        m: &Interpretation,
        source: &Ontology,
        budget: &Budget<'_>,
    ) -> Result<Self, CandidateMiss> {
        budget.check()?;
        let n = m.objects;
        let signature = source.interner();
        if n == 0
            || n > 256
            || m.individuals.len() != signature.individual_count()
            || m.classes.len() != signature.concept_count()
            || m.roles.len() != signature.role_count()
            || m.data.len() != signature.data_property_count()
        {
            return Err(CandidateMiss::Rejected);
        }
        if n > budget.limits.objects {
            return Err(CandidateMiss::Budget);
        }
        let words = n.div_ceil(64);
        let class_words = words
            .checked_mul(m.classes.len())
            .ok_or(CandidateMiss::Budget)?;
        let edges = m
            .roles
            .iter()
            .map(BTreeSet::len)
            .chain(m.data.iter().map(BTreeSet::len))
            .try_fold(0usize, |sum, len| sum.checked_add(len))
            .ok_or(CandidateMiss::Budget)?;
        if m.classes.len() > budget.limits.source_nodes || edges > budget.limits.edges {
            return Err(CandidateMiss::Budget);
        }
        budget.allocate(size_of::<Self>())?;
        allocate::<u16>(budget, m.individuals.len())?;
        allocate::<u64>(budget, class_words)?;
        allocate::<Relation>(budget, m.roles.len())?;
        allocate::<DataRow>(budget, m.data.len())?;
        let mut individuals = Vec::with_capacity(m.individuals.len());
        for &x in &m.individuals {
            budget.tick()?;
            if x >= n {
                return Err(CandidateMiss::Rejected);
            }
            individuals.push(u16::try_from(x).map_err(|_| CandidateMiss::Rejected)?);
        }
        let mut classes = vec![0u64; class_words];
        for (class, row) in m.classes.iter().enumerate() {
            if row.len() != n {
                return Err(CandidateMiss::Rejected);
            }
            for (x, &member) in row.iter().enumerate() {
                budget.tick()?;
                if member {
                    classes[class * words + x / 64] |= 1 << (x % 64);
                }
            }
        }
        let relation_words = (n * n).div_ceil(64);
        let mut roles = Vec::with_capacity(m.roles.len());
        for row in &m.roles {
            budget.tick()?;
            let dense = relation_words * size_of::<u64>() <= row.len() * size_of::<u16>();
            let relation = if dense {
                allocate::<u64>(budget, relation_words)?;
                let mut bits = vec![0u64; relation_words];
                for &(x, y) in row {
                    budget.tick()?;
                    if x >= n || y >= n {
                        return Err(CandidateMiss::Rejected);
                    }
                    let index = x * n + y;
                    bits[index / 64] |= 1 << (index % 64);
                }
                Relation::Dense(bits.into_boxed_slice())
            } else {
                allocate::<u16>(budget, row.len())?;
                let mut pairs = Vec::with_capacity(row.len());
                for &(x, y) in row {
                    budget.tick()?;
                    if x >= n || y >= n {
                        return Err(CandidateMiss::Rejected);
                    }
                    pairs.push(u16::try_from(x * n + y).map_err(|_| CandidateMiss::Rejected)?);
                }
                Relation::Sparse(pairs.into_boxed_slice())
            };
            roles.push(relation);
        }
        let mut data = Vec::with_capacity(m.data.len());
        for row in &m.data {
            allocate::<(u16, i128)>(budget, row.len())?;
            let mut pairs = Vec::with_capacity(row.len());
            for &(x, value) in row {
                budget.tick()?;
                if x >= n {
                    return Err(CandidateMiss::Rejected);
                }
                pairs.push((
                    u16::try_from(x).map_err(|_| CandidateMiss::Rejected)?,
                    value,
                ));
            }
            data.push(pairs.into_boxed_slice());
        }
        budget.check()?;
        Ok(Self {
            objects: n,
            class_count: m.classes.len(),
            individuals: individuals.into_boxed_slice(),
            classes: classes.into_boxed_slice(),
            roles: roles.into_boxed_slice(),
            data: data.into_boxed_slice(),
        })
    }

    /// Exact comparison with a manually retained expanded model, without a
    /// transient expansion of this checked payload.
    pub(super) fn matches_expanded(&self, m: &Interpretation) -> bool {
        self.objects == m.objects
            && self.individuals.len() == m.individuals.len()
            && self.class_count == m.classes.len()
            && self.roles.len() == m.roles.len()
            && self.data.len() == m.data.len()
            && self
                .individuals
                .iter()
                .zip(&m.individuals)
                .all(|(&a, &b)| usize::from(a) == b)
            && m.classes.iter().enumerate().all(|(c, row)| {
                row.len() == self.objects
                    && row.iter().enumerate().all(|(x, &member)| {
                        (self.class_words(c)[x / 64] & (1 << (x % 64)) != 0) == member
                    })
            })
            && self.roles.iter().zip(&m.roles).all(|(packed, row)| {
                packed.len() == row.len()
                    && row.iter().all(|&(x, y)| {
                        x < self.objects
                            && y < self.objects
                            && packed.contains(x * self.objects + y)
                    })
            })
            && self.data.iter().zip(&m.data).all(|(packed, row)| {
                packed.len() == row.len()
                    && packed
                        .iter()
                        .zip(row)
                        .all(|(&(x, a), &(y, b))| usize::from(x) == y && a == b)
            })
    }

    pub(super) fn class_words(&self, index: usize) -> &[u64] {
        let words = self.objects.div_ceil(64);
        &self.classes[index * words..(index + 1) * words]
    }
    pub(super) fn estimated_bytes(&self) -> usize {
        size_of::<Self>()
            + self.individuals.len() * size_of::<u16>()
            + self.classes.len() * size_of::<u64>()
            + self.roles.len() * size_of::<Relation>()
            + self
                .roles
                .iter()
                .map(Relation::payload_bytes)
                .sum::<usize>()
            + self.data.len() * size_of::<DataRow>()
            + self
                .data
                .iter()
                .map(|r| r.len() * size_of::<(u16, i128)>())
                .sum::<usize>()
    }
    pub(super) fn expand(&self) -> Interpretation {
        self.expand_impl(None)
            .expect("unbudgeted diagnostic expansion")
    }
    pub(super) fn expand_with_budget(
        &self,
        budget: &Budget<'_>,
    ) -> Result<Interpretation, CandidateMiss> {
        self.expand_impl(Some(budget))
    }
    fn expand_impl(&self, budget: Option<&Budget<'_>>) -> Result<Interpretation, CandidateMiss> {
        if let Some(budget) = budget {
            budget.check()?;
        }
        let tick = |work| match budget {
            Some(b) => b.charge(work),
            None => Ok(()),
        };
        let n = self.objects;
        let mut individuals = Vec::with_capacity(self.individuals.len());
        for &x in &self.individuals {
            tick(1)?;
            individuals.push(usize::from(x));
        }
        let mut classes = Vec::with_capacity(self.class_count);
        for i in 0..self.class_count {
            tick(n)?;
            classes.push(self.class_row(i));
        }
        let mut roles = Vec::with_capacity(self.roles.len());
        for role in &self.roles {
            tick(1)?;
            let mut pairs = BTreeSet::new();
            match role {
                Relation::Sparse(encoded) => {
                    for &p in encoded {
                        tick(1)?;
                        let p = usize::from(p);
                        pairs.insert((p / n, p % n));
                    }
                }
                Relation::Dense(bits) => {
                    for (word, &bits) in bits.iter().enumerate() {
                        tick(1)?;
                        let mut remaining = bits;
                        while remaining != 0 {
                            tick(1)?;
                            let bit = remaining.trailing_zeros() as usize;
                            remaining &= remaining - 1;
                            let p = word * 64 + bit;
                            pairs.insert((p / n, p % n));
                        }
                    }
                }
            }
            roles.push(pairs);
        }
        let mut data = Vec::with_capacity(self.data.len());
        for row in &self.data {
            tick(1)?;
            let mut pairs = BTreeSet::new();
            for &(x, value) in row.iter() {
                tick(1)?;
                pairs.insert((usize::from(x), value));
            }
            data.push(pairs);
        }
        if let Some(budget) = budget {
            budget.check()?;
        }
        Ok(Interpretation {
            objects: n,
            individuals,
            classes,
            roles,
            data,
        })
    }
    /// Charge the expanded diagnostic copy separately from retained storage.
    pub(super) fn expansion_charge(&self) -> usize {
        size_of::<Interpretation>()
            .saturating_add(self.individuals.len().saturating_mul(size_of::<usize>()))
            .saturating_add(
                self.class_count
                    .saturating_mul(size_of::<Vec<bool>>() + self.objects),
            )
            .saturating_add(
                self.roles
                    .len()
                    .saturating_mul(size_of::<BTreeSet<(usize, usize)>>()),
            )
            .saturating_add(
                self.data
                    .len()
                    .saturating_mul(size_of::<BTreeSet<(usize, i128)>>()),
            )
            .saturating_add(
                self.roles
                    .iter()
                    .map(|r| match r {
                        Relation::Sparse(pairs) => pairs.len(),
                        Relation::Dense(words) => {
                            words.iter().map(|w| w.count_ones() as usize).sum()
                        }
                    })
                    .chain(self.data.iter().map(|r| r.len()))
                    .sum::<usize>()
                    .saturating_mul(128),
            )
    }
}
impl ObjectView for PackedInterpretation {
    fn objects(&self) -> usize {
        self.objects
    }
    fn individual(&self, i: usize) -> usize {
        usize::from(self.individuals[i])
    }
    fn class_row(&self, i: usize) -> Vec<bool> {
        let words = self.class_words(i);
        (0..self.objects)
            .map(|x| words[x / 64] & (1 << (x % 64)) != 0)
            .collect()
    }
    fn class_member(&self, i: usize, x: usize) -> bool {
        self.class_words(i)[x / 64] & (1 << (x % 64)) != 0
    }
    fn edge(&self, r: usize, x: usize, y: usize) -> bool {
        self.roles[r].contains(x * self.objects + y)
    }
}

#[derive(Debug)]
pub(super) enum ModelStorage {
    Expanded(Interpretation),
    Packed(PackedInterpretation),
}
impl ObjectView for ModelStorage {
    fn objects(&self) -> usize {
        match self {
            Self::Expanded(m) => m.objects(),
            Self::Packed(m) => m.objects(),
        }
    }
    fn individual(&self, i: usize) -> usize {
        match self {
            Self::Expanded(m) => m.individual(i),
            Self::Packed(m) => m.individual(i),
        }
    }
    fn class_row(&self, i: usize) -> Vec<bool> {
        match self {
            Self::Expanded(m) => m.class_row(i),
            Self::Packed(m) => m.class_row(i),
        }
    }
    fn class_member(&self, i: usize, x: usize) -> bool {
        match self {
            Self::Expanded(m) => m.class_member(i, x),
            Self::Packed(m) => m.class_member(i, x),
        }
    }
    fn edge(&self, r: usize, x: usize, y: usize) -> bool {
        match self {
            Self::Expanded(m) => m.edge(r, x, y),
            Self::Packed(m) => m.edge(r, x, y),
        }
    }
}

#[cfg(test)]
#[path = "packed_tests.rs"]
mod tests;
