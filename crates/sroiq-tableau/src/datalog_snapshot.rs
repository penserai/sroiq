//! Checksummed, zero-`unsafe` binary snapshot persistence (`SROIQDL1`) for
//! [`StratifiedProgram`] (OWL 2 RL + `DataPropertyStore` + Stratified Datalog /
//! SWRL rules, materialized relations, and provenance sets).

use super::*;
use crate::rl::SnapshotError;
use crate::snapshot_codec::{
    Fnv64Reader, Fnv64Writer, SNAPSHOT_IO_BUF_BYTES, invalid_data, read_bool, read_datatype,
    read_i64, read_literal, read_opt_str, read_role, read_str, read_u8, read_u16, read_u32,
    read_u64, read_usize, write_bool, write_datatype, write_i64, write_literal, write_opt_str,
    write_role, write_str, write_u8, write_u16, write_u32, write_u64,
};
use std::fs::File;
use std::io::{self, BufReader, BufWriter, Read, Write};
use std::path::Path;

const DATALOG_SNAPSHOT_MAGIC: &[u8; 8] = b"SROIQDL1";
const DATALOG_SNAPSHOT_VERSION: u32 = 1;

fn write_value(w: &mut impl Write, v: &DatalogValue) -> io::Result<()> {
    match v {
        DatalogValue::Individual(ind) => {
            write_u8(w, 0)?;
            write_u32(w, ind.as_u32())
        }
        DatalogValue::Int(n) => {
            write_u8(w, 1)?;
            write_i64(w, *n)
        }
        DatalogValue::Float(f) => {
            write_u8(w, 2)?;
            write_u64(w, f.get().to_bits())
        }
        DatalogValue::Str(s) => {
            write_u8(w, 3)?;
            write_str(w, s)
        }
        DatalogValue::Bool(b) => {
            write_u8(w, 4)?;
            write_bool(w, *b)
        }
        DatalogValue::Literal(lit) => {
            write_u8(w, 5)?;
            write_literal(w, lit)
        }
    }
}

fn read_value(r: &mut impl Read) -> io::Result<DatalogValue> {
    match read_u8(r)? {
        0 => Ok(DatalogValue::Individual(IndividualName::from_raw(
            read_u32(r)?,
        ))),
        1 => Ok(DatalogValue::Int(read_i64(r)?)),
        2 => {
            let bits = read_u64(r)?;
            let f = f64::from_bits(bits);
            OrderedF64::new(f)
                .map(DatalogValue::Float)
                .ok_or_else(|| invalid_data("non-finite float in Datalog snapshot"))
        }
        3 => Ok(DatalogValue::Str(read_str(r)?)),
        4 => Ok(DatalogValue::Bool(read_bool(r)?)),
        5 => Ok(DatalogValue::Literal(read_literal(r)?)),
        tag => Err(invalid_data(format!("invalid DatalogValue tag {tag}"))),
    }
}

fn write_tuple(w: &mut impl Write, tuple: &Tuple) -> io::Result<()> {
    write_u64(w, tuple.len() as u64)?;
    for v in tuple {
        write_value(w, v)?;
    }
    Ok(())
}

fn read_tuple(r: &mut impl Read) -> io::Result<Tuple> {
    let len = read_usize(r)?;
    let mut out = Tuple::new();
    out.try_reserve_exact(len)
        .map_err(|_| invalid_data("tuple exceeds available memory"))?;
    for _ in 0..len {
        out.push(read_value(r)?);
    }
    Ok(out)
}

fn write_dterm(w: &mut impl Write, t: &DatalogTerm) -> io::Result<()> {
    match t {
        DatalogTerm::Var(v) => {
            write_u8(w, 0)?;
            write_u16(w, *v)
        }
        DatalogTerm::Const(c) => {
            write_u8(w, 1)?;
            write_value(w, c)
        }
    }
}

fn read_dterm(r: &mut impl Read) -> io::Result<DatalogTerm> {
    match read_u8(r)? {
        0 => Ok(DatalogTerm::Var(read_u16(r)?)),
        1 => Ok(DatalogTerm::Const(read_value(r)?)),
        tag => Err(invalid_data(format!("invalid DatalogTerm tag {tag}"))),
    }
}

fn write_source_atom(w: &mut impl Write, atom: &SourceAtom) -> io::Result<()> {
    match atom {
        SourceAtom::Rel(pred, args) => {
            write_u8(w, 0)?;
            write_u32(w, pred.0)?;
            write_u64(w, args.len() as u64)?;
            for a in args {
                write_dterm(w, a)?;
            }
            Ok(())
        }
        SourceAtom::RlClass(c, x) => {
            write_u8(w, 1)?;
            write_u32(w, c.as_u32())?;
            write_dterm(w, x)
        }
        SourceAtom::RlRole(role, x, y) => {
            write_u8(w, 2)?;
            write_role(w, *role)?;
            write_dterm(w, x)?;
            write_dterm(w, y)
        }
        SourceAtom::DataProp(dp, x, y) => {
            write_u8(w, 3)?;
            write_u32(w, dp.as_u32())?;
            write_dterm(w, x)?;
            write_dterm(w, y)
        }
    }
}

fn read_source_atom(r: &mut impl Read) -> io::Result<SourceAtom> {
    match read_u8(r)? {
        0 => {
            let pred = PredicateId(read_u32(r)?);
            let n = read_usize(r)?;
            let mut args = Vec::new();
            args.try_reserve_exact(n)
                .map_err(|_| invalid_data("SourceAtom::Rel args too large"))?;
            for _ in 0..n {
                args.push(read_dterm(r)?);
            }
            Ok(SourceAtom::Rel(pred, args))
        }
        1 => Ok(SourceAtom::RlClass(
            ConceptName::from_raw(read_u32(r)?),
            read_dterm(r)?,
        )),
        2 => Ok(SourceAtom::RlRole(
            read_role(r)?,
            read_dterm(r)?,
            read_dterm(r)?,
        )),
        3 => Ok(SourceAtom::DataProp(
            DataPropertyName::from_raw(read_u32(r)?),
            read_dterm(r)?,
            read_dterm(r)?,
        )),
        tag => Err(invalid_data(format!("invalid SourceAtom tag {tag}"))),
    }
}

fn write_builtin(w: &mut impl Write, op: &BuiltinOp) -> io::Result<()> {
    match op {
        BuiltinOp::Add(a, b, o) => {
            write_u8(w, 0)?;
            write_dterm(w, a)?;
            write_dterm(w, b)?;
            write_u16(w, *o)
        }
        BuiltinOp::Sub(a, b, o) => {
            write_u8(w, 1)?;
            write_dterm(w, a)?;
            write_dterm(w, b)?;
            write_u16(w, *o)
        }
        BuiltinOp::Mul(a, b, o) => {
            write_u8(w, 2)?;
            write_dterm(w, a)?;
            write_dterm(w, b)?;
            write_u16(w, *o)
        }
        BuiltinOp::Div(a, b, o) => {
            write_u8(w, 3)?;
            write_dterm(w, a)?;
            write_dterm(w, b)?;
            write_u16(w, *o)
        }
        BuiltinOp::Mod(a, b, o) => {
            write_u8(w, 4)?;
            write_dterm(w, a)?;
            write_dterm(w, b)?;
            write_u16(w, *o)
        }
        BuiltinOp::Abs(a, o) => {
            write_u8(w, 5)?;
            write_dterm(w, a)?;
            write_u16(w, *o)
        }
        BuiltinOp::Eq(a, b) => {
            write_u8(w, 6)?;
            write_dterm(w, a)?;
            write_dterm(w, b)
        }
        BuiltinOp::Neq(a, b) => {
            write_u8(w, 7)?;
            write_dterm(w, a)?;
            write_dterm(w, b)
        }
        BuiltinOp::Lt(a, b) => {
            write_u8(w, 8)?;
            write_dterm(w, a)?;
            write_dterm(w, b)
        }
        BuiltinOp::Le(a, b) => {
            write_u8(w, 9)?;
            write_dterm(w, a)?;
            write_dterm(w, b)
        }
        BuiltinOp::Gt(a, b) => {
            write_u8(w, 10)?;
            write_dterm(w, a)?;
            write_dterm(w, b)
        }
        BuiltinOp::Ge(a, b) => {
            write_u8(w, 11)?;
            write_dterm(w, a)?;
            write_dterm(w, b)
        }
        BuiltinOp::StrLen(a, o) => {
            write_u8(w, 12)?;
            write_dterm(w, a)?;
            write_u16(w, *o)
        }
        BuiltinOp::ToLower(a, o) => {
            write_u8(w, 13)?;
            write_dterm(w, a)?;
            write_u16(w, *o)
        }
        BuiltinOp::ToUpper(a, o) => {
            write_u8(w, 14)?;
            write_dterm(w, a)?;
            write_u16(w, *o)
        }
        BuiltinOp::Concat(a, b, o) => {
            write_u8(w, 15)?;
            write_dterm(w, a)?;
            write_dterm(w, b)?;
            write_u16(w, *o)
        }
        BuiltinOp::Contains(a, b) => {
            write_u8(w, 16)?;
            write_dterm(w, a)?;
            write_dterm(w, b)
        }
        BuiltinOp::StartsWith(a, b) => {
            write_u8(w, 17)?;
            write_dterm(w, a)?;
            write_dterm(w, b)
        }
        BuiltinOp::EndsWith(a, b) => {
            write_u8(w, 18)?;
            write_dterm(w, a)?;
            write_dterm(w, b)
        }
        BuiltinOp::RegexMatch {
            input,
            pattern,
            flags,
            negated,
        } => {
            write_u8(w, 19)?;
            write_dterm(w, input)?;
            write_str(w, pattern)?;
            write_opt_str(w, flags.as_deref())?;
            write_bool(w, *negated)
        }
        BuiltinOp::DateBefore(a, b) => {
            write_u8(w, 20)?;
            write_dterm(w, a)?;
            write_dterm(w, b)
        }
        BuiltinOp::DateAfter(a, b) => {
            write_u8(w, 21)?;
            write_dterm(w, a)?;
            write_dterm(w, b)
        }
        BuiltinOp::DateEquals(a, b) => {
            write_u8(w, 22)?;
            write_dterm(w, a)?;
            write_dterm(w, b)
        }
        BuiltinOp::DateDiffDays(a, b, o) => {
            write_u8(w, 23)?;
            write_dterm(w, a)?;
            write_dterm(w, b)?;
            write_u16(w, *o)
        }
        BuiltinOp::HasDatatype(a, dt) => {
            write_u8(w, 24)?;
            write_dterm(w, a)?;
            write_datatype(w, dt)
        }
        BuiltinOp::NotHasDatatype(a, dt) => {
            write_u8(w, 25)?;
            write_dterm(w, a)?;
            write_datatype(w, dt)
        }
        BuiltinOp::IsIndividual(a) => {
            write_u8(w, 26)?;
            write_dterm(w, a)
        }
        BuiltinOp::IsLiteral(a) => {
            write_u8(w, 27)?;
            write_dterm(w, a)
        }
        BuiltinOp::LangMatches(a, pat) => {
            write_u8(w, 28)?;
            write_dterm(w, a)?;
            write_str(w, pat)
        }
        BuiltinOp::LangTag(a, o) => {
            write_u8(w, 29)?;
            write_dterm(w, a)?;
            write_u16(w, *o)
        }
        BuiltinOp::ValueIn(a, vals) => {
            write_u8(w, 30)?;
            write_dterm(w, a)?;
            write_u64(w, vals.len() as u64)?;
            for v in vals {
                write_value(w, v)?;
            }
            Ok(())
        }
        BuiltinOp::NotValueIn(a, vals) => {
            write_u8(w, 31)?;
            write_dterm(w, a)?;
            write_u64(w, vals.len() as u64)?;
            for v in vals {
                write_value(w, v)?;
            }
            Ok(())
        }
    }
}

fn read_builtin(r: &mut impl Read) -> io::Result<BuiltinOp> {
    let read_vals = |r: &mut _| -> io::Result<Vec<DatalogValue>> {
        let n = read_usize(r)?;
        let mut out = Vec::new();
        out.try_reserve_exact(n)
            .map_err(|_| invalid_data("ValueIn list too large"))?;
        for _ in 0..n {
            out.push(read_value(r)?);
        }
        Ok(out)
    };
    match read_u8(r)? {
        0 => Ok(BuiltinOp::Add(read_dterm(r)?, read_dterm(r)?, read_u16(r)?)),
        1 => Ok(BuiltinOp::Sub(read_dterm(r)?, read_dterm(r)?, read_u16(r)?)),
        2 => Ok(BuiltinOp::Mul(read_dterm(r)?, read_dterm(r)?, read_u16(r)?)),
        3 => Ok(BuiltinOp::Div(read_dterm(r)?, read_dterm(r)?, read_u16(r)?)),
        4 => Ok(BuiltinOp::Mod(read_dterm(r)?, read_dterm(r)?, read_u16(r)?)),
        5 => Ok(BuiltinOp::Abs(read_dterm(r)?, read_u16(r)?)),
        6 => Ok(BuiltinOp::Eq(read_dterm(r)?, read_dterm(r)?)),
        7 => Ok(BuiltinOp::Neq(read_dterm(r)?, read_dterm(r)?)),
        8 => Ok(BuiltinOp::Lt(read_dterm(r)?, read_dterm(r)?)),
        9 => Ok(BuiltinOp::Le(read_dterm(r)?, read_dterm(r)?)),
        10 => Ok(BuiltinOp::Gt(read_dterm(r)?, read_dterm(r)?)),
        11 => Ok(BuiltinOp::Ge(read_dterm(r)?, read_dterm(r)?)),
        12 => Ok(BuiltinOp::StrLen(read_dterm(r)?, read_u16(r)?)),
        13 => Ok(BuiltinOp::ToLower(read_dterm(r)?, read_u16(r)?)),
        14 => Ok(BuiltinOp::ToUpper(read_dterm(r)?, read_u16(r)?)),
        15 => Ok(BuiltinOp::Concat(
            read_dterm(r)?,
            read_dterm(r)?,
            read_u16(r)?,
        )),
        16 => Ok(BuiltinOp::Contains(read_dterm(r)?, read_dterm(r)?)),
        17 => Ok(BuiltinOp::StartsWith(read_dterm(r)?, read_dterm(r)?)),
        18 => Ok(BuiltinOp::EndsWith(read_dterm(r)?, read_dterm(r)?)),
        19 => Ok(BuiltinOp::RegexMatch {
            input: read_dterm(r)?,
            pattern: read_str(r)?,
            flags: read_opt_str(r)?,
            negated: read_bool(r)?,
        }),
        20 => Ok(BuiltinOp::DateBefore(read_dterm(r)?, read_dterm(r)?)),
        21 => Ok(BuiltinOp::DateAfter(read_dterm(r)?, read_dterm(r)?)),
        22 => Ok(BuiltinOp::DateEquals(read_dterm(r)?, read_dterm(r)?)),
        23 => Ok(BuiltinOp::DateDiffDays(
            read_dterm(r)?,
            read_dterm(r)?,
            read_u16(r)?,
        )),
        24 => Ok(BuiltinOp::HasDatatype(read_dterm(r)?, read_datatype(r)?)),
        25 => Ok(BuiltinOp::NotHasDatatype(read_dterm(r)?, read_datatype(r)?)),
        26 => Ok(BuiltinOp::IsIndividual(read_dterm(r)?)),
        27 => Ok(BuiltinOp::IsLiteral(read_dterm(r)?)),
        28 => Ok(BuiltinOp::LangMatches(read_dterm(r)?, read_str(r)?)),
        29 => Ok(BuiltinOp::LangTag(read_dterm(r)?, read_u16(r)?)),
        30 => Ok(BuiltinOp::ValueIn(read_dterm(r)?, read_vals(r)?)),
        31 => Ok(BuiltinOp::NotValueIn(read_dterm(r)?, read_vals(r)?)),
        tag => Err(invalid_data(format!("invalid BuiltinOp tag {tag}"))),
    }
}

fn write_rule(w: &mut impl Write, rule: &DatalogRule) -> io::Result<()> {
    write_opt_str(w, rule.name.as_deref())?;
    match &rule.head {
        DatalogHead::Rel(pred, args) => {
            write_u8(w, 0)?;
            write_u32(w, pred.0)?;
            write_u64(w, args.len() as u64)?;
            for a in args {
                write_dterm(w, a)?;
            }
        }
        DatalogHead::RlClass(c, x) => {
            write_u8(w, 1)?;
            write_u32(w, c.as_u32())?;
            write_dterm(w, x)?;
        }
        DatalogHead::RlRole(r, x, y) => {
            write_u8(w, 2)?;
            write_u32(w, r.as_u32())?;
            write_dterm(w, x)?;
            write_dterm(w, y)?;
        }
        DatalogHead::SameAs(x, y) => {
            write_u8(w, 3)?;
            write_dterm(w, x)?;
            write_dterm(w, y)?;
        }
    }
    write_u64(w, rule.body.len() as u64)?;
    for lit in &rule.body {
        match lit {
            BodyLiteral::Pos(sa) => {
                write_u8(w, 0)?;
                write_source_atom(w, sa)?;
            }
            BodyLiteral::Not(sa) => {
                write_u8(w, 1)?;
                write_source_atom(w, sa)?;
            }
            BodyLiteral::Aggregate(agg) => {
                write_u8(w, 2)?;
                let op_tag: u8 = match agg.op {
                    DatalogAggregate::Count => 0,
                    DatalogAggregate::CountDistinct => 1,
                    DatalogAggregate::Sum => 2,
                    DatalogAggregate::Min => 3,
                    DatalogAggregate::Max => 4,
                    DatalogAggregate::Avg => 5,
                };
                write_u8(w, op_tag)?;
                write_source_atom(w, &agg.source)?;
                write_u64(w, agg.group_by.len() as u64)?;
                for &v in &agg.group_by {
                    write_u16(w, v)?;
                }
                match agg.agg_var {
                    Some(v) => {
                        write_bool(w, true)?;
                        write_u16(w, v)?;
                    }
                    None => write_bool(w, false)?,
                }
                write_u16(w, agg.target)?;
                write_bool(w, agg.emit_on_empty)?;
            }
            BodyLiteral::Builtin(op) => {
                write_u8(w, 3)?;
                write_builtin(w, op)?;
            }
        }
    }
    Ok(())
}

fn read_rule(r: &mut impl Read) -> io::Result<DatalogRule> {
    let name = read_opt_str(r)?;
    let head = match read_u8(r)? {
        0 => {
            let pred = PredicateId(read_u32(r)?);
            let n = read_usize(r)?;
            let mut args = Vec::new();
            args.try_reserve_exact(n)
                .map_err(|_| invalid_data("DatalogHead::Rel args too large"))?;
            for _ in 0..n {
                args.push(read_dterm(r)?);
            }
            DatalogHead::Rel(pred, args)
        }
        1 => DatalogHead::RlClass(ConceptName::from_raw(read_u32(r)?), read_dterm(r)?),
        2 => DatalogHead::RlRole(
            RoleName::from_raw(read_u32(r)?),
            read_dterm(r)?,
            read_dterm(r)?,
        ),
        3 => DatalogHead::SameAs(read_dterm(r)?, read_dterm(r)?),
        tag => Err(invalid_data(format!("invalid DatalogHead tag {tag}")))?,
    };
    let body_len = read_usize(r)?;
    let mut body = Vec::new();
    body.try_reserve_exact(body_len)
        .map_err(|_| invalid_data("DatalogRule body too large"))?;
    for _ in 0..body_len {
        let lit = match read_u8(r)? {
            0 => BodyLiteral::Pos(read_source_atom(r)?),
            1 => BodyLiteral::Not(read_source_atom(r)?),
            2 => {
                let op = match read_u8(r)? {
                    0 => DatalogAggregate::Count,
                    1 => DatalogAggregate::CountDistinct,
                    2 => DatalogAggregate::Sum,
                    3 => DatalogAggregate::Min,
                    4 => DatalogAggregate::Max,
                    5 => DatalogAggregate::Avg,
                    tag => return Err(invalid_data(format!("invalid DatalogAggregate tag {tag}"))),
                };
                let source = read_source_atom(r)?;
                let gn = read_usize(r)?;
                let mut group_by = Vec::new();
                group_by
                    .try_reserve_exact(gn)
                    .map_err(|_| invalid_data("group_by list too large"))?;
                for _ in 0..gn {
                    group_by.push(read_u16(r)?);
                }
                let agg_var = if read_bool(r)? {
                    Some(read_u16(r)?)
                } else {
                    None
                };
                let target = read_u16(r)?;
                let emit_on_empty = read_bool(r)?;
                BodyLiteral::Aggregate(AggregateAtom {
                    op,
                    source,
                    group_by,
                    agg_var,
                    target,
                    emit_on_empty,
                })
            }
            3 => BodyLiteral::Builtin(read_builtin(r)?),
            tag => return Err(invalid_data(format!("invalid BodyLiteral tag {tag}"))),
        };
        body.push(lit);
    }
    Ok(DatalogRule { name, head, body })
}

impl StratifiedProgram {
    /// Persist this [`StratifiedProgram`] (embedded `SROIQRL1` RL/CSR state +
    /// `Interner`, `DataPropertyStore`, compiled Datalog/SWRL rules,
    /// materialized EDB/IDB relations, and SWRL provenance) into a checksummed,
    /// zero-`unsafe`, byte-deterministic `SROIQDL1` binary stream.
    pub fn save_snapshot(&self, writer: &mut impl Write) -> Result<(), SnapshotError> {
        writer.write_all(DATALOG_SNAPSHOT_MAGIC)?;
        write_u32(writer, DATALOG_SNAPSHOT_VERSION)?;

        let checksum = {
            let mut hw = Fnv64Writer::new(writer);

            // 1. Embedded `RlProgram` + optional `Interner` (`SROIQRL1`).
            match &self.interner {
                Some(int) => {
                    write_bool(&mut hw, true)?;
                    self.rl.save_snapshot(int, &mut hw)?;
                }
                None => {
                    write_bool(&mut hw, false)?;
                    let empty = Interner::new();
                    self.rl.save_snapshot(&empty, &mut hw)?;
                }
            }

            // 2. `DataPropertyStore` (deterministically sorted).
            let mut dp_entries: Vec<(DataPropertyName, IndividualName, &Literal, usize)> = self
                .data_props
                .explicit
                .iter()
                .filter(|&(_, &cnt)| cnt > 0)
                .map(|((p, s, lit), &cnt)| (*p, *s, lit, cnt))
                .collect();
            dp_entries.sort_by(|a, b| {
                a.0.cmp(&b.0)
                    .then_with(|| a.1.cmp(&b.1))
                    .then_with(|| cmp_literal_canonical(a.2, b.2))
            });
            write_u64(&mut hw, dp_entries.len() as u64)?;
            for (p, s, lit, cnt) in dp_entries {
                write_u32(&mut hw, p.as_u32())?;
                write_u32(&mut hw, s.as_u32())?;
                write_literal(&mut hw, lit)?;
                write_u64(&mut hw, cnt as u64)?;
            }

            // 3. Predicate metadata (in exact `PredicateId` order).
            write_u64(&mut hw, self.predicates.len() as u64)?;
            for meta in &self.predicates {
                write_str(&mut hw, &meta.name)?;
                write_u64(&mut hw, meta.arity as u64)?;
            }

            // 4. Datalog / SWRL rules (exact insertion order).
            write_u64(&mut hw, self.rules.len() as u64)?;
            for rule in &self.rules {
                write_rule(&mut hw, rule)?;
            }

            // 5. Materialized EDB + IDB `RelationStore`s.
            write_u64(&mut hw, self.relations.len() as u64)?;
            for rel in &self.relations {
                let mut exp: Vec<(&Tuple, usize)> = rel
                    .explicit
                    .iter()
                    .filter(|&(_, &cnt)| cnt > 0)
                    .map(|(t, &cnt)| (t, cnt))
                    .collect();
                exp.sort_by(|a, b| a.0.cmp(b.0));
                write_u64(&mut hw, exp.len() as u64)?;
                for (t, cnt) in exp {
                    write_tuple(&mut hw, t)?;
                    write_u64(&mut hw, cnt as u64)?;
                }
                write_u64(&mut hw, rel.live.len() as u64)?;
                for t in &rel.live {
                    write_tuple(&mut hw, t)?;
                }
            }

            // 6. Plan / evaluation flags & SWRL provenance sets (all BTreeSets).
            write_bool(&mut hw, self.plan.is_some())?;
            write_bool(&mut hw, self.evaluated)?;

            write_u64(&mut hw, self.swrl_derived_classes.len() as u64)?;
            for &(c, a) in &self.swrl_derived_classes {
                write_u32(&mut hw, c.as_u32())?;
                write_u32(&mut hw, a.as_u32())?;
            }
            write_u64(&mut hw, self.swrl_derived_roles.len() as u64)?;
            for &(r, a, b) in &self.swrl_derived_roles {
                write_u32(&mut hw, r.as_u32())?;
                write_u32(&mut hw, a.as_u32())?;
                write_u32(&mut hw, b.as_u32())?;
            }
            write_u64(&mut hw, self.swrl_derived_same.len() as u64)?;
            for &(a, b) in &self.swrl_derived_same {
                write_u32(&mut hw, a.as_u32())?;
                write_u32(&mut hw, b.as_u32())?;
            }

            hw.finish()
        };

        write_u64(writer, checksum)?;
        writer.flush()?;
        Ok(())
    }

    /// Restore a [`StratifiedProgram`] previously written by
    /// [`Self::save_snapshot`], validating magic, version, streaming 64-bit
    /// FNV-1a checksum, and structural invariants. Bypasses text parsing, RL
    /// saturation, and Datalog fixpoint evaluation while preserving 100%
    /// post-reload [`Self::apply_delta`] parity.
    pub fn load_snapshot(reader: &mut impl Read) -> Result<Self, SnapshotError> {
        let mut magic = [0u8; 8];
        reader.read_exact(&mut magic)?;
        if &magic != DATALOG_SNAPSHOT_MAGIC {
            return Err(SnapshotError::InvalidMagic);
        }
        let version = read_u32(reader)?;
        if version != DATALOG_SNAPSHOT_VERSION {
            return Err(SnapshotError::UnsupportedVersion(version));
        }

        let (mut prog, has_plan, computed_checksum) = {
            let mut hr = Fnv64Reader::new(reader);

            let has_interner = read_bool(&mut hr)?;
            let (rl, raw_interner) = RlProgram::load_snapshot(&mut hr)?;
            let interner = if has_interner { Some(raw_interner) } else { None };

            let mut data_props = DataPropertyStore::default();
            let dp_len = read_usize(&mut hr)?;
            for _ in 0..dp_len {
                let p = DataPropertyName::from_raw(read_u32(&mut hr)?);
                let s = IndividualName::from_raw(read_u32(&mut hr)?);
                let lit = read_literal(&mut hr)?;
                let cnt = read_usize(&mut hr)?;
                for _ in 0..cnt {
                    data_props.add(p, s, lit.clone());
                }
            }

            let pred_len = read_usize(&mut hr)?;
            let mut predicates = Vec::new();
            predicates
                .try_reserve_exact(pred_len)
                .map_err(|_| SnapshotError::CorruptData("predicate table too large".into()))?;
            let mut pred_by_name = FxMap::default();
            for i in 0..pred_len {
                let name = read_str(&mut hr)?;
                let arity = read_usize(&mut hr)?;
                let pid = PredicateId(u32::try_from(i).map_err(|_| {
                    SnapshotError::CorruptData("predicate id overflow".into())
                })?);
                pred_by_name.insert(name.clone(), pid);
                predicates.push(RelationMeta { name, arity });
            }

            let rule_len = read_usize(&mut hr)?;
            let mut rules = Vec::new();
            rules
                .try_reserve_exact(rule_len)
                .map_err(|_| SnapshotError::CorruptData("rule table too large".into()))?;
            for _ in 0..rule_len {
                rules.push(read_rule(&mut hr)?);
            }

            let rel_len = read_usize(&mut hr)?;
            if rel_len != pred_len {
                return Err(SnapshotError::CorruptData(format!(
                    "relation count ({rel_len}) does not match predicate count ({pred_len})"
                )));
            }
            let mut relations = Vec::new();
            relations
                .try_reserve_exact(rel_len)
                .map_err(|_| SnapshotError::CorruptData("relation stores too large".into()))?;
            for _ in 0..rel_len {
                let mut store = RelationStore::default();
                let exp_len = read_usize(&mut hr)?;
                for _ in 0..exp_len {
                    let t = read_tuple(&mut hr)?;
                    let cnt = read_usize(&mut hr)?;
                    if cnt > 0 {
                        store.explicit.insert(t, cnt);
                    }
                }
                let live_len = read_usize(&mut hr)?;
                for _ in 0..live_len {
                    let t = read_tuple(&mut hr)?;
                    store.insert_live(t);
                }
                relations.push(store);
            }

            let has_plan = read_bool(&mut hr)?;
            let evaluated = read_bool(&mut hr)?;

            let mut swrl_derived_classes = BTreeSet::new();
            let sc_len = read_usize(&mut hr)?;
            for _ in 0..sc_len {
                swrl_derived_classes.insert((
                    ConceptName::from_raw(read_u32(&mut hr)?),
                    IndividualName::from_raw(read_u32(&mut hr)?),
                ));
            }
            let mut swrl_derived_roles = BTreeSet::new();
            let sr_len = read_usize(&mut hr)?;
            for _ in 0..sr_len {
                swrl_derived_roles.insert((
                    RoleName::from_raw(read_u32(&mut hr)?),
                    IndividualName::from_raw(read_u32(&mut hr)?),
                    IndividualName::from_raw(read_u32(&mut hr)?),
                ));
            }
            let mut swrl_derived_same = BTreeSet::new();
            let ss_len = read_usize(&mut hr)?;
            for _ in 0..ss_len {
                swrl_derived_same.insert((
                    IndividualName::from_raw(read_u32(&mut hr)?),
                    IndividualName::from_raw(read_u32(&mut hr)?),
                ));
            }

            let prog = Self {
                rl,
                data_props,
                interner,
                predicates,
                pred_by_name,
                relations,
                rules,
                plan: None,
                evaluated,
                swrl_derived_classes,
                swrl_derived_roles,
                swrl_derived_same,
            };

            (prog, has_plan, hr.finish())
        };

        let expected_checksum = read_u64(reader)?;
        if expected_checksum != computed_checksum {
            return Err(SnapshotError::ChecksumMismatch {
                expected: expected_checksum,
                actual: computed_checksum,
            });
        }

        if has_plan || prog.evaluated {
            prog.compile().map_err(|e| {
                SnapshotError::CorruptData(format!("snapshot stratification failed: {e}"))
            })?;
        }

        Ok(prog)
    }

    /// Convenience wrapper around [`Self::save_snapshot`] writing to a file via
    /// a 256 KiB buffered writer.
    pub fn save_snapshot_file(&self, path: impl AsRef<Path>) -> Result<(), SnapshotError> {
        let file = File::create(path)?;
        let mut writer = BufWriter::with_capacity(SNAPSHOT_IO_BUF_BYTES, file);
        self.save_snapshot(&mut writer)
    }

    /// Convenience wrapper around [`Self::load_snapshot`] reading from a file
    /// via a 256 KiB buffered reader.
    pub fn load_snapshot_file(path: impl AsRef<Path>) -> Result<Self, SnapshotError> {
        let file = File::open(path)?;
        let mut reader = BufReader::with_capacity(SNAPSHOT_IO_BUF_BYTES, file);
        Self::load_snapshot(&mut reader)
    }
}
