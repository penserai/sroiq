use super::{Budget, CandidateMiss};
use sroiq_syntax::FxMap;

/// Immutable source clauses. No solver, assumptions or learned clauses live here.
#[derive(Debug)]
pub(super) struct BaseCnf {
    pub variables: usize,
    pub clauses: usize,
    pub flat: Vec<i32>,
}

pub(super) struct Cnf<'a> {
    pub variables: usize,
    pub clauses: usize,
    pub flat: Vec<i32>,
    gates: FxMap<Vec<i32>, i32>,
    prefix_literals: usize,
    budget: &'a Budget<'a>,
}
impl<'a> Cnf<'a> {
    pub fn new(budget: &'a Budget<'a>) -> Result<Self, CandidateMiss> {
        budget.check()?;
        if budget.limits.variables < 1
            || budget.limits.clauses < 1
            || budget.limits.cnf_literals < 2
        {
            return Err(CandidateMiss::Budget);
        }
        budget.allocate(2 * std::mem::size_of::<i32>())?;
        Ok(Self {
            variables: 1,
            clauses: 1,
            flat: vec![1, 0],
            gates: FxMap::default(),
            prefix_literals: 0,
            budget,
        })
    }
    pub fn finish(self) -> BaseCnf {
        BaseCnf {
            variables: self.variables,
            clauses: self.clauses,
            flat: self.flat,
        }
    }
    /// Private definitional extension of an existing native prefix. The flat
    /// buffer contains only new clauses; all previous clauses/literals still
    /// count against the same request's limits. Source clauses are never copied.
    pub(super) fn private_overlay(
        variables: usize,
        clauses: usize,
        literals: usize,
        budget: &'a Budget<'a>,
    ) -> Result<Self, CandidateMiss> {
        budget.check()?;
        if variables > budget.limits.variables
            || clauses > budget.limits.clauses
            || literals > budget.limits.cnf_literals
        {
            return Err(CandidateMiss::Budget);
        }
        Ok(Self {
            variables,
            clauses,
            flat: Vec::new(),
            gates: FxMap::default(),
            prefix_literals: literals,
            budget,
        })
    }
    pub fn fresh(&mut self) -> Result<i32, CandidateMiss> {
        self.budget.tick()?;
        if self.variables >= self.budget.limits.variables.min(i32::MAX as usize - 1) {
            return Err(CandidateMiss::Budget);
        }
        self.variables += 1;
        Ok(self.variables as i32)
    }
    pub fn add(&mut self, mut literals: Vec<i32>) -> Result<(), CandidateMiss> {
        self.budget.tick()?;
        if literals
            .iter()
            .any(|&v| v == 0 || v == i32::MIN || v.unsigned_abs() as usize > self.variables)
        {
            return Err(CandidateMiss::Rejected);
        }
        if literals.contains(&1) {
            return Ok(());
        }
        literals.retain(|&l| l != -1);
        literals.sort_unstable();
        literals.dedup();
        if literals.iter().any(|l| literals.binary_search(&-l).is_ok()) {
            return Ok(());
        }
        if self.clauses >= self.budget.limits.clauses
            || self
                .flat
                .len()
                .saturating_add(self.prefix_literals)
                .saturating_add(literals.len())
                .saturating_add(1)
                > self.budget.limits.cnf_literals
        {
            return Err(CandidateMiss::Budget);
        }
        self.budget.allocate(
            (literals.len() + 1)
                .checked_mul(std::mem::size_of::<i32>())
                .ok_or(CandidateMiss::Budget)?,
        )?;
        self.budget.charge(literals.len() + 1)?;
        self.flat
            .try_reserve(literals.len() + 1)
            .map_err(|_| CandidateMiss::Budget)?;
        self.flat.extend(literals);
        self.flat.push(0);
        self.clauses += 1;
        Ok(())
    }
    pub fn both(&mut self, mut literals: Vec<i32>) -> Result<i32, CandidateMiss> {
        self.budget.tick()?;
        if literals
            .iter()
            .any(|&v| v == 0 || v == i32::MIN || v.unsigned_abs() as usize > self.variables)
        {
            return Err(CandidateMiss::Rejected);
        }
        self.budget.allocate(
            literals
                .len()
                .checked_mul(2 * std::mem::size_of::<i32>())
                .and_then(|n| n.checked_add(128))
                .ok_or(CandidateMiss::Budget)?,
        )?;
        literals.retain(|&l| l != 1);
        literals.sort_unstable();
        literals.dedup();
        if literals.contains(&-1) || literals.iter().any(|l| literals.binary_search(&-l).is_ok()) {
            return Ok(-1);
        }
        match literals.as_slice() {
            [] => return Ok(1),
            [v] => return Ok(*v),
            _ => (),
        }
        if let Some(v) = self.gates.get(&literals) {
            return Ok(*v);
        }
        let v = self.fresh()?;
        for &child in &literals {
            self.add(vec![-v, child])?;
        }
        let mut reverse = vec![v];
        reverse.extend(literals.iter().map(|l| -l));
        self.add(reverse)?;
        self.gates.insert(literals, v);
        Ok(v)
    }
    pub fn either(&mut self, literals: Vec<i32>) -> Result<i32, CandidateMiss> {
        if literals.contains(&i32::MIN) {
            return Err(CandidateMiss::Rejected);
        }
        Ok(-self.both(literals.into_iter().map(|l| -l).collect())?)
    }
    /// Repeated literals represent DISTINCT counted objects. Never dedup them.
    pub fn at_least(&mut self, k: u64, mut literals: Vec<i32>) -> Result<i32, CandidateMiss> {
        let k = k.saturating_sub(literals.iter().filter(|&&l| l == 1).count() as u64);
        literals.retain(|&l| l != 1 && l != -1);
        if k == 0 {
            return Ok(1);
        }
        if k > literals.len() as u64 {
            return Ok(-1);
        }
        if k == 1 {
            return self.either(literals);
        }
        if k == literals.len() as u64 {
            return self.both(literals);
        }
        let k = k as usize;
        self.budget.allocate(
            (k + 1)
                .checked_mul(std::mem::size_of::<i32>())
                .ok_or(CandidateMiss::Budget)?,
        )?;
        let mut previous = vec![-1; k + 1];
        previous[0] = 1;
        for lit in literals {
            for j in (1..=k).rev() {
                self.budget.tick()?;
                let take = self.both(vec![lit, previous[j - 1]])?;
                previous[j] = self.either(vec![previous[j], take])?;
            }
        }
        Ok(previous[k])
    }
}
