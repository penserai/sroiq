//! Shared zero-`unsafe` little-endian binary codec and streaming 64-bit FNV-1a
//! checksumming helpers for unified SROIQ snapshots (`SROIQDL1`, `SROIQHB1`).

use sroiq_syntax::datatype::{DataRange, Datatype, Facet, Literal};
use sroiq_syntax::{
    Atom, Axiom, Concept, ConceptName, DataPropertyName, DlSafeRule, IndividualName, LiteralId,
    Polarity, Role, RoleName, SubRoleExpression, Term,
};
use std::io::{self, Read, Write};

pub(crate) const SNAPSHOT_IO_BUF_BYTES: usize = 256 * 1024;
const FNV_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0100_0000_01b3;
const MAX_NESTING_DEPTH: usize = 512;

#[inline]
fn fnv1a_update(mut state: u64, bytes: &[u8]) -> u64 {
    for &b in bytes {
        state ^= u64::from(b);
        state = state.wrapping_mul(FNV_PRIME);
    }
    state
}

pub(crate) struct Fnv64Writer<'a, W: Write> {
    inner: &'a mut W,
    hash: u64,
}

impl<'a, W: Write> Fnv64Writer<'a, W> {
    pub(crate) fn new(inner: &'a mut W) -> Self {
        Self {
            inner,
            hash: FNV_OFFSET_BASIS,
        }
    }

    pub(crate) fn finish(self) -> u64 {
        self.hash
    }
}

impl<W: Write> Write for Fnv64Writer<'_, W> {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        let n = self.inner.write(buf)?;
        self.hash = fnv1a_update(self.hash, &buf[..n]);
        Ok(n)
    }

    fn write_all(&mut self, buf: &[u8]) -> io::Result<()> {
        self.inner.write_all(buf)?;
        self.hash = fnv1a_update(self.hash, buf);
        Ok(())
    }

    fn flush(&mut self) -> io::Result<()> {
        self.inner.flush()
    }
}

pub(crate) struct Fnv64Reader<'a, R: Read> {
    inner: &'a mut R,
    hash: u64,
}

impl<'a, R: Read> Fnv64Reader<'a, R> {
    pub(crate) fn new(inner: &'a mut R) -> Self {
        Self {
            inner,
            hash: FNV_OFFSET_BASIS,
        }
    }

    pub(crate) fn finish(self) -> u64 {
        self.hash
    }
}

impl<R: Read> Read for Fnv64Reader<'_, R> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let n = self.inner.read(buf)?;
        self.hash = fnv1a_update(self.hash, &buf[..n]);
        Ok(n)
    }
}

#[inline]
pub(crate) fn invalid_data(msg: impl Into<String>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, msg.into())
}

pub(crate) fn write_u8(w: &mut impl Write, v: u8) -> io::Result<()> {
    w.write_all(&[v])
}

pub(crate) fn read_u8(r: &mut impl Read) -> io::Result<u8> {
    let mut b = [0u8; 1];
    r.read_exact(&mut b)?;
    Ok(b[0])
}

pub(crate) fn write_bool(w: &mut impl Write, v: bool) -> io::Result<()> {
    write_u8(w, u8::from(v))
}

pub(crate) fn read_bool(r: &mut impl Read) -> io::Result<bool> {
    match read_u8(r)? {
        0 => Ok(false),
        1 => Ok(true),
        other => Err(invalid_data(format!("invalid boolean byte {other}"))),
    }
}

pub(crate) fn write_u16(w: &mut impl Write, v: u16) -> io::Result<()> {
    w.write_all(&v.to_le_bytes())
}

pub(crate) fn read_u16(r: &mut impl Read) -> io::Result<u16> {
    let mut b = [0u8; 2];
    r.read_exact(&mut b)?;
    Ok(u16::from_le_bytes(b))
}

pub(crate) fn write_u32(w: &mut impl Write, v: u32) -> io::Result<()> {
    w.write_all(&v.to_le_bytes())
}

pub(crate) fn read_u32(r: &mut impl Read) -> io::Result<u32> {
    let mut b = [0u8; 4];
    r.read_exact(&mut b)?;
    Ok(u32::from_le_bytes(b))
}

pub(crate) fn write_u64(w: &mut impl Write, v: u64) -> io::Result<()> {
    w.write_all(&v.to_le_bytes())
}

pub(crate) fn read_u64(r: &mut impl Read) -> io::Result<u64> {
    let mut b = [0u8; 8];
    r.read_exact(&mut b)?;
    Ok(u64::from_le_bytes(b))
}

pub(crate) fn write_i64(w: &mut impl Write, v: i64) -> io::Result<()> {
    w.write_all(&v.to_le_bytes())
}

pub(crate) fn read_i64(r: &mut impl Read) -> io::Result<i64> {
    let mut b = [0u8; 8];
    r.read_exact(&mut b)?;
    Ok(i64::from_le_bytes(b))
}

pub(crate) fn read_usize(r: &mut impl Read) -> io::Result<usize> {
    usize::try_from(read_u64(r)?).map_err(|_| invalid_data("snapshot count overflows usize"))
}

pub(crate) fn write_str(w: &mut impl Write, s: &str) -> io::Result<()> {
    write_u64(w, s.len() as u64)?;
    w.write_all(s.as_bytes())
}

pub(crate) fn read_str(r: &mut impl Read) -> io::Result<String> {
    let len = read_usize(r)?;
    let mut buf = Vec::new();
    buf.try_reserve_exact(len)
        .map_err(|_| invalid_data("snapshot string exceeds available memory"))?;
    buf.resize(len, 0);
    r.read_exact(&mut buf)?;
    String::from_utf8(buf).map_err(|_| invalid_data("snapshot string is not valid UTF-8"))
}

pub(crate) fn write_opt_str(w: &mut impl Write, s: Option<&str>) -> io::Result<()> {
    match s {
        Some(val) => {
            write_bool(w, true)?;
            write_str(w, val)
        }
        None => write_bool(w, false),
    }
}

pub(crate) fn read_opt_str(r: &mut impl Read) -> io::Result<Option<String>> {
    if read_bool(r)? {
        Ok(Some(read_str(r)?))
    } else {
        Ok(None)
    }
}

pub(crate) fn write_role(w: &mut impl Write, role: Role) -> io::Result<()> {
    match role {
        Role::Atomic(r) => {
            write_u8(w, 0)?;
            write_u32(w, r.as_u32())
        }
        Role::Inverse(r) => {
            write_u8(w, 1)?;
            write_u32(w, r.as_u32())
        }
        Role::Top => write_u8(w, 2),
    }
}

pub(crate) fn read_role(r: &mut impl Read) -> io::Result<Role> {
    match read_u8(r)? {
        0 => Ok(Role::Atomic(RoleName::from_raw(read_u32(r)?))),
        1 => Ok(Role::Inverse(RoleName::from_raw(read_u32(r)?))),
        2 => Ok(Role::Top),
        tag => Err(invalid_data(format!("invalid Role tag {tag}"))),
    }
}

pub(crate) fn write_datatype(w: &mut impl Write, dt: &Datatype) -> io::Result<()> {
    write_str(w, dt.iri())
}

pub(crate) fn read_datatype(r: &mut impl Read) -> io::Result<Datatype> {
    let iri = read_str(r)?;
    Ok(Datatype::from_iri(&iri))
}

pub(crate) fn write_literal(w: &mut impl Write, lit: &Literal) -> io::Result<()> {
    write_str(w, &lit.lexical)?;
    write_datatype(w, &lit.datatype)?;
    write_opt_str(w, lit.lang.as_deref())
}

pub(crate) fn read_literal(r: &mut impl Read) -> io::Result<Literal> {
    let lexical = read_str(r)?;
    let datatype = read_datatype(r)?;
    let lang = read_opt_str(r)?;
    Ok(Literal {
        lexical,
        datatype,
        lang,
    })
}

fn write_facet(w: &mut impl Write, f: Facet) -> io::Result<()> {
    let tag: u8 = match f {
        Facet::MinInclusive => 0,
        Facet::MaxInclusive => 1,
        Facet::MinExclusive => 2,
        Facet::MaxExclusive => 3,
        Facet::Length => 4,
        Facet::MinLength => 5,
        Facet::MaxLength => 6,
        Facet::Pattern => 7,
        Facet::TotalDigits => 8,
        Facet::FractionDigits => 9,
        Facet::LangRange => 10,
    };
    write_u8(w, tag)
}

fn read_facet(r: &mut impl Read) -> io::Result<Facet> {
    match read_u8(r)? {
        0 => Ok(Facet::MinInclusive),
        1 => Ok(Facet::MaxInclusive),
        2 => Ok(Facet::MinExclusive),
        3 => Ok(Facet::MaxExclusive),
        4 => Ok(Facet::Length),
        5 => Ok(Facet::MinLength),
        6 => Ok(Facet::MaxLength),
        7 => Ok(Facet::Pattern),
        8 => Ok(Facet::TotalDigits),
        9 => Ok(Facet::FractionDigits),
        10 => Ok(Facet::LangRange),
        tag => Err(invalid_data(format!("invalid Facet tag {tag}"))),
    }
}

fn write_data_range(w: &mut impl Write, dr: &DataRange) -> io::Result<()> {
    match dr {
        DataRange::Datatype(dt) => {
            write_u8(w, 0)?;
            write_datatype(w, dt)
        }
        DataRange::Restriction { base, facets } => {
            write_u8(w, 1)?;
            write_datatype(w, base)?;
            write_u64(w, facets.len() as u64)?;
            for (f, lit) in facets {
                write_facet(w, *f)?;
                write_literal(w, lit)?;
            }
            Ok(())
        }
        DataRange::OneOf(lits) => {
            write_u8(w, 2)?;
            write_u64(w, lits.len() as u64)?;
            for lit in lits {
                write_literal(w, lit)?;
            }
            Ok(())
        }
        DataRange::Intersection(parts) => {
            write_u8(w, 3)?;
            write_u64(w, parts.len() as u64)?;
            for p in parts {
                write_data_range(w, p)?;
            }
            Ok(())
        }
        DataRange::Union(parts) => {
            write_u8(w, 4)?;
            write_u64(w, parts.len() as u64)?;
            for p in parts {
                write_data_range(w, p)?;
            }
            Ok(())
        }
        DataRange::Complement(inner) => {
            write_u8(w, 5)?;
            write_data_range(w, inner)
        }
    }
}

fn read_data_range(r: &mut impl Read, depth: usize) -> io::Result<DataRange> {
    if depth > MAX_NESTING_DEPTH {
        return Err(invalid_data("DataRange nesting depth exceeded"));
    }
    match read_u8(r)? {
        0 => Ok(DataRange::Datatype(read_datatype(r)?)),
        1 => {
            let base = read_datatype(r)?;
            let n = read_usize(r)?;
            let mut facets = Vec::new();
            facets
                .try_reserve_exact(n)
                .map_err(|_| invalid_data("facet list too large"))?;
            for _ in 0..n {
                facets.push((read_facet(r)?, read_literal(r)?));
            }
            Ok(DataRange::Restriction { base, facets })
        }
        2 => {
            let n = read_usize(r)?;
            let mut lits = Vec::new();
            lits.try_reserve_exact(n)
                .map_err(|_| invalid_data("OneOf list too large"))?;
            for _ in 0..n {
                lits.push(read_literal(r)?);
            }
            Ok(DataRange::OneOf(lits))
        }
        3 => {
            let n = read_usize(r)?;
            let mut parts = Vec::new();
            parts
                .try_reserve_exact(n)
                .map_err(|_| invalid_data("DataRange intersection too large"))?;
            for _ in 0..n {
                parts.push(read_data_range(r, depth + 1)?);
            }
            Ok(DataRange::Intersection(parts))
        }
        4 => {
            let n = read_usize(r)?;
            let mut parts = Vec::new();
            parts
                .try_reserve_exact(n)
                .map_err(|_| invalid_data("DataRange union too large"))?;
            for _ in 0..n {
                parts.push(read_data_range(r, depth + 1)?);
            }
            Ok(DataRange::Union(parts))
        }
        5 => Ok(DataRange::Complement(Box::new(read_data_range(
            r,
            depth + 1,
        )?))),
        tag => Err(invalid_data(format!("invalid DataRange tag {tag}"))),
    }
}

pub(crate) fn write_concept(w: &mut impl Write, c: &Concept) -> io::Result<()> {
    match c {
        Concept::Top => write_u8(w, 0),
        Concept::Bottom => write_u8(w, 1),
        Concept::Named(cn) => {
            write_u8(w, 2)?;
            write_u32(w, cn.as_u32())
        }
        Concept::Nominal(ind) => {
            write_u8(w, 3)?;
            write_u32(w, ind.as_u32())
        }
        Concept::Not(inner) => {
            write_u8(w, 4)?;
            write_concept(w, inner)
        }
        Concept::And(parts) => {
            write_u8(w, 5)?;
            write_u64(w, parts.len() as u64)?;
            for p in parts {
                write_concept(w, p)?;
            }
            Ok(())
        }
        Concept::Or(parts) => {
            write_u8(w, 6)?;
            write_u64(w, parts.len() as u64)?;
            for p in parts {
                write_concept(w, p)?;
            }
            Ok(())
        }
        Concept::Exists(role, filler) => {
            write_u8(w, 7)?;
            write_role(w, *role)?;
            write_concept(w, filler)
        }
        Concept::Forall(role, filler) => {
            write_u8(w, 8)?;
            write_role(w, *role)?;
            write_concept(w, filler)
        }
        Concept::AtLeast(n, role, filler) => {
            write_u8(w, 9)?;
            write_u32(w, *n)?;
            write_role(w, *role)?;
            write_concept(w, filler)
        }
        Concept::AtMost(n, role, filler) => {
            write_u8(w, 10)?;
            write_u32(w, *n)?;
            write_role(w, *role)?;
            write_concept(w, filler)
        }
        Concept::HasSelf(role) => {
            write_u8(w, 11)?;
            write_role(w, *role)
        }
        Concept::DataSomeValuesFrom(dp, dr) => {
            write_u8(w, 12)?;
            write_u32(w, dp.as_u32())?;
            write_data_range(w, dr)
        }
        Concept::DataAllValuesFrom(dp, dr) => {
            write_u8(w, 13)?;
            write_u32(w, dp.as_u32())?;
            write_data_range(w, dr)
        }
        Concept::DataHasValue(dp, lit) => {
            write_u8(w, 14)?;
            write_u32(w, dp.as_u32())?;
            write_literal(w, lit)
        }
        Concept::DataMinCardinality(n, dp, dr) => {
            write_u8(w, 15)?;
            write_u32(w, *n)?;
            write_u32(w, dp.as_u32())?;
            write_data_range(w, dr)
        }
        Concept::DataMaxCardinality(n, dp, dr) => {
            write_u8(w, 16)?;
            write_u32(w, *n)?;
            write_u32(w, dp.as_u32())?;
            write_data_range(w, dr)
        }
    }
}

pub(crate) fn read_concept_root(r: &mut impl Read) -> io::Result<Concept> {
    read_concept(r, 0)
}

fn read_concept(r: &mut impl Read, depth: usize) -> io::Result<Concept> {
    if depth > MAX_NESTING_DEPTH {
        return Err(invalid_data("Concept nesting depth exceeded"));
    }
    match read_u8(r)? {
        0 => Ok(Concept::Top),
        1 => Ok(Concept::Bottom),
        2 => Ok(Concept::Named(ConceptName::from_raw(read_u32(r)?))),
        3 => Ok(Concept::Nominal(IndividualName::from_raw(read_u32(r)?))),
        4 => Ok(Concept::Not(Box::new(read_concept(r, depth + 1)?))),
        5 => {
            let n = read_usize(r)?;
            let mut parts = Vec::new();
            parts
                .try_reserve_exact(n)
                .map_err(|_| invalid_data("Concept::And too large"))?;
            for _ in 0..n {
                parts.push(read_concept(r, depth + 1)?);
            }
            Ok(Concept::And(parts))
        }
        6 => {
            let n = read_usize(r)?;
            let mut parts = Vec::new();
            parts
                .try_reserve_exact(n)
                .map_err(|_| invalid_data("Concept::Or too large"))?;
            for _ in 0..n {
                parts.push(read_concept(r, depth + 1)?);
            }
            Ok(Concept::Or(parts))
        }
        7 => Ok(Concept::Exists(
            read_role(r)?,
            Box::new(read_concept(r, depth + 1)?),
        )),
        8 => Ok(Concept::Forall(
            read_role(r)?,
            Box::new(read_concept(r, depth + 1)?),
        )),
        9 => Ok(Concept::AtLeast(
            read_u32(r)?,
            read_role(r)?,
            Box::new(read_concept(r, depth + 1)?),
        )),
        10 => Ok(Concept::AtMost(
            read_u32(r)?,
            read_role(r)?,
            Box::new(read_concept(r, depth + 1)?),
        )),
        11 => Ok(Concept::HasSelf(read_role(r)?)),
        12 => Ok(Concept::DataSomeValuesFrom(
            DataPropertyName::from_raw(read_u32(r)?),
            read_data_range(r, depth + 1)?,
        )),
        13 => Ok(Concept::DataAllValuesFrom(
            DataPropertyName::from_raw(read_u32(r)?),
            read_data_range(r, depth + 1)?,
        )),
        14 => Ok(Concept::DataHasValue(
            DataPropertyName::from_raw(read_u32(r)?),
            read_literal(r)?,
        )),
        15 => Ok(Concept::DataMinCardinality(
            read_u32(r)?,
            DataPropertyName::from_raw(read_u32(r)?),
            read_data_range(r, depth + 1)?,
        )),
        16 => Ok(Concept::DataMaxCardinality(
            read_u32(r)?,
            DataPropertyName::from_raw(read_u32(r)?),
            read_data_range(r, depth + 1)?,
        )),
        tag => Err(invalid_data(format!("invalid Concept tag {tag}"))),
    }
}

fn write_polarity(w: &mut impl Write, p: Polarity) -> io::Result<()> {
    write_bool(w, p.is_pos())
}

fn read_polarity(r: &mut impl Read) -> io::Result<Polarity> {
    Ok(if read_bool(r)? {
        Polarity::Pos
    } else {
        Polarity::Neg
    })
}

fn write_term(w: &mut impl Write, t: Term) -> io::Result<()> {
    match t {
        Term::Var(v) => {
            write_u8(w, 0)?;
            write_u8(w, v)
        }
        Term::Ind(i) => {
            write_u8(w, 1)?;
            write_u32(w, i.as_u32())
        }
        Term::Literal(l) => {
            write_u8(w, 2)?;
            write_u32(w, l.as_u32())
        }
    }
}

fn read_term(r: &mut impl Read) -> io::Result<Term> {
    match read_u8(r)? {
        0 => Ok(Term::Var(read_u8(r)?)),
        1 => Ok(Term::Ind(IndividualName::from_raw(read_u32(r)?))),
        2 => Ok(Term::Literal(LiteralId::from_raw(read_u32(r)?))),
        tag => Err(invalid_data(format!("invalid Term tag {tag}"))),
    }
}

fn write_atom(w: &mut impl Write, atom: &Atom) -> io::Result<()> {
    match atom {
        Atom::Concept { c, polarity, x } => {
            write_u8(w, 0)?;
            write_u32(w, c.as_u32())?;
            write_polarity(w, *polarity)?;
            write_term(w, *x)
        }
        Atom::Role { r, x, y } => {
            write_u8(w, 1)?;
            write_role(w, *r)?;
            write_term(w, *x)?;
            write_term(w, *y)
        }
        Atom::SelfRole { r, polarity, x } => {
            write_u8(w, 2)?;
            write_role(w, *r)?;
            write_polarity(w, *polarity)?;
            write_term(w, *x)
        }
        Atom::Equal { x, y } => {
            write_u8(w, 3)?;
            write_term(w, *x)?;
            write_term(w, *y)
        }
        Atom::Nominal { o, polarity, x } => {
            write_u8(w, 4)?;
            write_u32(w, o.as_u32())?;
            write_polarity(w, *polarity)?;
            write_term(w, *x)
        }
        Atom::DataProperty { p, x, y } => {
            write_u8(w, 5)?;
            write_u32(w, p.as_u32())?;
            write_term(w, *x)?;
            write_term(w, *y)
        }
    }
}

fn read_atom(r: &mut impl Read) -> io::Result<Atom> {
    match read_u8(r)? {
        0 => Ok(Atom::Concept {
            c: ConceptName::from_raw(read_u32(r)?),
            polarity: read_polarity(r)?,
            x: read_term(r)?,
        }),
        1 => Ok(Atom::Role {
            r: read_role(r)?,
            x: read_term(r)?,
            y: read_term(r)?,
        }),
        2 => Ok(Atom::SelfRole {
            r: read_role(r)?,
            polarity: read_polarity(r)?,
            x: read_term(r)?,
        }),
        3 => Ok(Atom::Equal {
            x: read_term(r)?,
            y: read_term(r)?,
        }),
        4 => Ok(Atom::Nominal {
            o: IndividualName::from_raw(read_u32(r)?),
            polarity: read_polarity(r)?,
            x: read_term(r)?,
        }),
        5 => Ok(Atom::DataProperty {
            p: DataPropertyName::from_raw(read_u32(r)?),
            x: read_term(r)?,
            y: read_term(r)?,
        }),
        tag => Err(invalid_data(format!("invalid Atom tag {tag}"))),
    }
}

pub(crate) fn write_axiom(w: &mut impl Write, ax: &Axiom) -> io::Result<()> {
    match ax {
        Axiom::SubClassOf(a, b) => {
            write_u8(w, 0)?;
            write_concept(w, a)?;
            write_concept(w, b)
        }
        Axiom::EquivalentClasses(cs) => {
            write_u8(w, 1)?;
            write_u64(w, cs.len() as u64)?;
            for c in cs {
                write_concept(w, c)?;
            }
            Ok(())
        }
        Axiom::DisjointClasses(cs) => {
            write_u8(w, 2)?;
            write_u64(w, cs.len() as u64)?;
            for c in cs {
                write_concept(w, c)?;
            }
            Ok(())
        }
        Axiom::SubObjectPropertyOf(lhs, rhs) => {
            write_u8(w, 3)?;
            match lhs {
                SubRoleExpression::Role(r) => {
                    write_u8(w, 0)?;
                    write_role(w, *r)?;
                }
                SubRoleExpression::Chain(rs) => {
                    write_u8(w, 1)?;
                    write_u64(w, rs.len() as u64)?;
                    for r in rs {
                        write_role(w, *r)?;
                    }
                }
            }
            write_role(w, *rhs)
        }
        Axiom::EquivalentObjectProperties(rs) => {
            write_u8(w, 4)?;
            write_u64(w, rs.len() as u64)?;
            for r in rs {
                write_role(w, *r)?;
            }
            Ok(())
        }
        Axiom::DisjointObjectProperties(rs) => {
            write_u8(w, 5)?;
            write_u64(w, rs.len() as u64)?;
            for r in rs {
                write_role(w, *r)?;
            }
            Ok(())
        }
        Axiom::InverseObjectProperties(a, b) => {
            write_u8(w, 6)?;
            write_role(w, *a)?;
            write_role(w, *b)
        }
        Axiom::ObjectPropertyDomain(r, c) => {
            write_u8(w, 7)?;
            write_role(w, *r)?;
            write_concept(w, c)
        }
        Axiom::ObjectPropertyRange(r, c) => {
            write_u8(w, 8)?;
            write_role(w, *r)?;
            write_concept(w, c)
        }
        Axiom::FunctionalObjectProperty(r) => {
            write_u8(w, 9)?;
            write_role(w, *r)
        }
        Axiom::InverseFunctionalObjectProperty(r) => {
            write_u8(w, 10)?;
            write_role(w, *r)
        }
        Axiom::ReflexiveObjectProperty(r) => {
            write_u8(w, 11)?;
            write_role(w, *r)
        }
        Axiom::IrreflexiveObjectProperty(r) => {
            write_u8(w, 12)?;
            write_role(w, *r)
        }
        Axiom::SymmetricObjectProperty(r) => {
            write_u8(w, 13)?;
            write_role(w, *r)
        }
        Axiom::AsymmetricObjectProperty(r) => {
            write_u8(w, 14)?;
            write_role(w, *r)
        }
        Axiom::TransitiveObjectProperty(r) => {
            write_u8(w, 15)?;
            write_role(w, *r)
        }
        Axiom::ClassAssertion(c, a) => {
            write_u8(w, 16)?;
            write_concept(w, c)?;
            write_u32(w, a.as_u32())
        }
        Axiom::ObjectPropertyAssertion(r, a, b) => {
            write_u8(w, 17)?;
            write_role(w, *r)?;
            write_u32(w, a.as_u32())?;
            write_u32(w, b.as_u32())
        }
        Axiom::NegativeObjectPropertyAssertion(r, a, b) => {
            write_u8(w, 18)?;
            write_role(w, *r)?;
            write_u32(w, a.as_u32())?;
            write_u32(w, b.as_u32())
        }
        Axiom::SameIndividual(inds) => {
            write_u8(w, 19)?;
            write_u64(w, inds.len() as u64)?;
            for i in inds {
                write_u32(w, i.as_u32())?;
            }
            Ok(())
        }
        Axiom::DifferentIndividuals(inds) => {
            write_u8(w, 20)?;
            write_u64(w, inds.len() as u64)?;
            for i in inds {
                write_u32(w, i.as_u32())?;
            }
            Ok(())
        }
        Axiom::DataPropertyAssertion(dp, a, lit) => {
            write_u8(w, 21)?;
            write_u32(w, dp.as_u32())?;
            write_u32(w, a.as_u32())?;
            write_literal(w, lit)
        }
        Axiom::NegativeDataPropertyAssertion(dp, a, lit) => {
            write_u8(w, 22)?;
            write_u32(w, dp.as_u32())?;
            write_u32(w, a.as_u32())?;
            write_literal(w, lit)
        }
        Axiom::DataPropertyDomain(dp, c) => {
            write_u8(w, 23)?;
            write_u32(w, dp.as_u32())?;
            write_concept(w, c)
        }
        Axiom::DataPropertyRange(dp, dr) => {
            write_u8(w, 24)?;
            write_u32(w, dp.as_u32())?;
            write_data_range(w, dr)
        }
        Axiom::FunctionalDataProperty(dp) => {
            write_u8(w, 25)?;
            write_u32(w, dp.as_u32())
        }
        Axiom::SubDataPropertyOf(a, b) => {
            write_u8(w, 26)?;
            write_u32(w, a.as_u32())?;
            write_u32(w, b.as_u32())
        }
        Axiom::EquivalentDataProperties(dps) => {
            write_u8(w, 27)?;
            write_u64(w, dps.len() as u64)?;
            for dp in dps {
                write_u32(w, dp.as_u32())?;
            }
            Ok(())
        }
        Axiom::DisjointDataProperties(dps) => {
            write_u8(w, 28)?;
            write_u64(w, dps.len() as u64)?;
            for dp in dps {
                write_u32(w, dp.as_u32())?;
            }
            Ok(())
        }
        Axiom::DatatypeDefinition(dt, dr) => {
            write_u8(w, 29)?;
            write_datatype(w, dt)?;
            write_data_range(w, dr)
        }
        Axiom::HasKey(c, roles, dprops) => {
            write_u8(w, 30)?;
            write_concept(w, c)?;
            write_u64(w, roles.len() as u64)?;
            for r in roles {
                write_role(w, *r)?;
            }
            write_u64(w, dprops.len() as u64)?;
            for dp in dprops {
                write_u32(w, dp.as_u32())?;
            }
            Ok(())
        }
        Axiom::DlSafeRule(rule) => {
            write_u8(w, 31)?;
            write_u8(w, rule.num_vars)?;
            write_u64(w, rule.body.len() as u64)?;
            for atom in &rule.body {
                write_atom(w, atom)?;
            }
            write_u64(w, rule.head.len() as u64)?;
            for atom in &rule.head {
                write_atom(w, atom)?;
            }
            Ok(())
        }
    }
}

pub(crate) fn read_axiom(r: &mut impl Read) -> io::Result<Axiom> {
    let read_concepts = |r: &mut _| -> io::Result<Vec<Concept>> {
        let n = read_usize(r)?;
        let mut out = Vec::new();
        out.try_reserve_exact(n)
            .map_err(|_| invalid_data("concept list too large"))?;
        for _ in 0..n {
            out.push(read_concept(r, 0)?);
        }
        Ok(out)
    };
    let read_roles = |r: &mut _| -> io::Result<Vec<Role>> {
        let n = read_usize(r)?;
        let mut out = Vec::new();
        out.try_reserve_exact(n)
            .map_err(|_| invalid_data("role list too large"))?;
        for _ in 0..n {
            out.push(read_role(r)?);
        }
        Ok(out)
    };
    let read_inds = |r: &mut _| -> io::Result<Vec<IndividualName>> {
        let n = read_usize(r)?;
        let mut out = Vec::new();
        out.try_reserve_exact(n)
            .map_err(|_| invalid_data("individual list too large"))?;
        for _ in 0..n {
            out.push(IndividualName::from_raw(read_u32(r)?));
        }
        Ok(out)
    };
    let read_dprops = |r: &mut _| -> io::Result<Vec<DataPropertyName>> {
        let n = read_usize(r)?;
        let mut out = Vec::new();
        out.try_reserve_exact(n)
            .map_err(|_| invalid_data("data property list too large"))?;
        for _ in 0..n {
            out.push(DataPropertyName::from_raw(read_u32(r)?));
        }
        Ok(out)
    };

    match read_u8(r)? {
        0 => Ok(Axiom::SubClassOf(read_concept(r, 0)?, read_concept(r, 0)?)),
        1 => Ok(Axiom::EquivalentClasses(read_concepts(r)?)),
        2 => Ok(Axiom::DisjointClasses(read_concepts(r)?)),
        3 => {
            let lhs = match read_u8(r)? {
                0 => SubRoleExpression::Role(read_role(r)?),
                1 => SubRoleExpression::Chain(read_roles(r)?),
                tag => return Err(invalid_data(format!("invalid SubRoleExpression tag {tag}"))),
            };
            Ok(Axiom::SubObjectPropertyOf(lhs, read_role(r)?))
        }
        4 => Ok(Axiom::EquivalentObjectProperties(read_roles(r)?)),
        5 => Ok(Axiom::DisjointObjectProperties(read_roles(r)?)),
        6 => Ok(Axiom::InverseObjectProperties(read_role(r)?, read_role(r)?)),
        7 => Ok(Axiom::ObjectPropertyDomain(
            read_role(r)?,
            read_concept(r, 0)?,
        )),
        8 => Ok(Axiom::ObjectPropertyRange(
            read_role(r)?,
            read_concept(r, 0)?,
        )),
        9 => Ok(Axiom::FunctionalObjectProperty(read_role(r)?)),
        10 => Ok(Axiom::InverseFunctionalObjectProperty(read_role(r)?)),
        11 => Ok(Axiom::ReflexiveObjectProperty(read_role(r)?)),
        12 => Ok(Axiom::IrreflexiveObjectProperty(read_role(r)?)),
        13 => Ok(Axiom::SymmetricObjectProperty(read_role(r)?)),
        14 => Ok(Axiom::AsymmetricObjectProperty(read_role(r)?)),
        15 => Ok(Axiom::TransitiveObjectProperty(read_role(r)?)),
        16 => Ok(Axiom::ClassAssertion(
            read_concept(r, 0)?,
            IndividualName::from_raw(read_u32(r)?),
        )),
        17 => Ok(Axiom::ObjectPropertyAssertion(
            read_role(r)?,
            IndividualName::from_raw(read_u32(r)?),
            IndividualName::from_raw(read_u32(r)?),
        )),
        18 => Ok(Axiom::NegativeObjectPropertyAssertion(
            read_role(r)?,
            IndividualName::from_raw(read_u32(r)?),
            IndividualName::from_raw(read_u32(r)?),
        )),
        19 => Ok(Axiom::SameIndividual(read_inds(r)?)),
        20 => Ok(Axiom::DifferentIndividuals(read_inds(r)?)),
        21 => Ok(Axiom::DataPropertyAssertion(
            DataPropertyName::from_raw(read_u32(r)?),
            IndividualName::from_raw(read_u32(r)?),
            read_literal(r)?,
        )),
        22 => Ok(Axiom::NegativeDataPropertyAssertion(
            DataPropertyName::from_raw(read_u32(r)?),
            IndividualName::from_raw(read_u32(r)?),
            read_literal(r)?,
        )),
        23 => Ok(Axiom::DataPropertyDomain(
            DataPropertyName::from_raw(read_u32(r)?),
            read_concept(r, 0)?,
        )),
        24 => Ok(Axiom::DataPropertyRange(
            DataPropertyName::from_raw(read_u32(r)?),
            read_data_range(r, 0)?,
        )),
        25 => Ok(Axiom::FunctionalDataProperty(DataPropertyName::from_raw(
            read_u32(r)?,
        ))),
        26 => Ok(Axiom::SubDataPropertyOf(
            DataPropertyName::from_raw(read_u32(r)?),
            DataPropertyName::from_raw(read_u32(r)?),
        )),
        27 => Ok(Axiom::EquivalentDataProperties(read_dprops(r)?)),
        28 => Ok(Axiom::DisjointDataProperties(read_dprops(r)?)),
        29 => Ok(Axiom::DatatypeDefinition(
            read_datatype(r)?,
            read_data_range(r, 0)?,
        )),
        30 => Ok(Axiom::HasKey(
            read_concept(r, 0)?,
            read_roles(r)?,
            read_dprops(r)?,
        )),
        31 => {
            let num_vars = read_u8(r)?;
            let bn = read_usize(r)?;
            let mut body = Vec::new();
            body.try_reserve_exact(bn)
                .map_err(|_| invalid_data("DlSafeRule body too large"))?;
            for _ in 0..bn {
                body.push(read_atom(r)?);
            }
            let hn = read_usize(r)?;
            let mut head = Vec::new();
            head.try_reserve_exact(hn)
                .map_err(|_| invalid_data("DlSafeRule head too large"))?;
            for _ in 0..hn {
                head.push(read_atom(r)?);
            }
            Ok(Axiom::DlSafeRule(DlSafeRule {
                body,
                head,
                num_vars,
            }))
        }
        tag => Err(invalid_data(format!("invalid Axiom tag {tag}"))),
    }
}
