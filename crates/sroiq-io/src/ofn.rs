//! OWL 2 Functional Syntax (OFN) parser.
//!
//! Hand-written zero-copy lexer producing a pull-iterator stream of
//! [`Token<'src>`]s that borrow directly from the input source, plus
//! a recursive-descent parser with a configurable recursion depth
//! limit and a prefixed-name resolution cache.
//!
//! # Design notes
//!
//! - **Zero-copy tokens.** Token contents (identifiers, IRIs, string
//!   literals) are `&str` slices into the input. A 100 MB OFN
//!   document holds ~zero per-token heap allocations. The
//!   [`Interner`] still owns canonical `String`s, but each one is
//!   built only on the *first* sighting of a given prefixed name.
//! - **Pull-iterator lexer.** [`Lexer`] implements `Iterator`,
//!   producing tokens lazily. The parser uses a one-token lookahead
//!   buffer rather than materialising a `Vec<Token>` — important
//!   for SNOMED-class inputs where the token stream is hundreds of
//!   millions of items.
//! - **Shared expression depth limit.** [`MAX_DEPTH`] bounds class-expression
//!   and datatype-range descent together, including transitions between them.
//!   Excessive depth produces a positioned parse error; iterative recovery
//!   skips the remaining expression without recursive descent.
//! - **Prefixed-name cache.** Every prefixed-name lookup short-
//!   circuits through a `FxMap<&'src str, ConceptName>` (and
//!   parallel maps for roles and individuals) so repeated tokens
//!   like `pizza:Topping` resolve in O(1) without re-formatting
//!   the full IRI.
//! - **Prefix shadow check.** Re-declaring a prefix is a hard
//!   error — it would otherwise make name resolution depend on
//!   axiom order, breaking the determinism contract.
//!
//! # Format outline (informal)
//!
//! ```text
//! Prefix(name = <iri>)*
//! Ontology(<ontology-iri>? <version-iri>?
//!     Declaration(Class(<iri>))*
//!     SubClassOf(C D)
//!     ObjectPropertyAssertion(R a b)
//!     ...
//! )
//! ```
//!
//! Comments use `#` to end-of-line and are stripped at the lexer.
//! Whitespace is insignificant.

use sroiq_syntax::{
    Atom, Axiom, Concept, ConceptName, DlSafeRule, FxMap, IndividualName, MAX_DL_SAFE_RULE_VARS,
    Ontology, Polarity, Role, RoleName, SubRoleExpression, Term,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

/// Maximum number of class/data expression nodes along one recursive parse path.
/// The root starts at depth zero; entering depth `MAX_DEPTH` returns a parse error.
/// Object inverse syntax has a nonrecursive named argument. This limit does not
/// bound ontology size or validate programmatically constructed expressions.
pub const MAX_DEPTH: usize = 512;

// ---------------------------------------------------------------- public API

/// Parse a complete OFN document into an [`Ontology`].
///
/// Returns `Err(errors)` carrying *every* error encountered in a
/// single pass — the parser syncs to the next axiom's closing `)`
/// after each axiom-level failure and continues, so a migrating
/// user sees their full diagnostic list in one shot. Lex-level
/// errors that leave the cursor in an unrecoverable state (an
/// unterminated `<iri>` runs to EOF) still terminate the pass.
///
/// On success, the [`Ontology`] owns its content via the
/// [`sroiq_syntax::Interner`].
pub fn parse(text: &str) -> Result<Ontology, Vec<ParseError>> {
    let lexer = Lexer::new(text);
    let mut parser = Parser::new(lexer);
    parser.parse_document()
}

/// Parse logical content and retain resolved declaration IRIs for fresh-name
/// reservation. Declarations do not become logical axioms. Unlike [`parse`],
/// this also retains unused datatype, data-property and annotation-property
/// declarations that have no entry in the ontology's interned signature.
pub fn parse_with_declarations(text: &str) -> Result<(Ontology, Vec<String>), Vec<ParseError>> {
    let mut parser = Parser::new(Lexer::new(text));
    parser.declaration_iris = Some(Vec::new());
    let ontology = parser.parse_document()?;
    Ok((ontology, parser.declaration_iris.unwrap_or_default()))
}

/// Parse an OFN document from any [`std::io::BufRead`] stream in bounded
/// memory (`~4 MiB` per axiom batch), avoiding allocating the entire raw file
/// as a single contiguous `String`.
///
/// Produces an [`Ontology`] semantically identical to [`parse`] (preserving
/// document-local anonymous individual labels across chunk boundaries).
pub fn parse_reader<R: std::io::BufRead>(reader: R) -> Result<Ontology, Vec<ParseError>> {
    const STREAM_BATCH_BYTES: usize = 4 * 1024 * 1024;
    let mut stream = OfnChunkStream::new(reader);
    let prefixes_owned = stream.read_prelude()?;
    let prefix_refs: FxMap<&str, &str> = prefixes_owned
        .iter()
        .map(|(k, v)| (k.as_str(), v.as_str()))
        .collect();

    let mut master = Ontology::new();
    let mut errors: Vec<ParseError> = Vec::new();
    while let Some(batch) = stream.next_batch(STREAM_BATCH_BYTES).map_err(|e| vec![e])? {
        if batch.text.trim().is_empty() {
            continue;
        }
        match parse_chunk_body(&batch.text, &prefix_refs) {
            Ok(chunk_ont) => {
                crate::parallel::merge_chunk_into_preserving_anonymous_labels(
                    &mut master,
                    chunk_ont,
                );
            }
            Err(mut errs) => {
                for error in &mut errs {
                    if error.line > 0 {
                        if error.line == 1 {
                            error.col += batch.col.saturating_sub(1);
                        }
                        error.line += batch.line.saturating_sub(1);
                    }
                }
                errors.append(&mut errs);
            }
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    Ok(master)
}

/// A self-contained, owned batch of complete top-level OFN axioms streamed
/// from an [`std::io::BufRead`] source.
#[derive(Debug)]
pub(crate) struct OwnedOfnChunk {
    pub text: String,
    pub line: usize,
    pub col: usize,
}

/// Rolling `BufRead` chunker for OFN documents. Streams the prelude
/// (`Prefix(...)* Ontology(<iri>? <iri>?`) first, then yields balanced
/// top-level axiom batches up to a configurable byte target without holding
/// the entire raw document in RAM.
pub(crate) struct OfnChunkStream<R> {
    reader: R,
    buf: Vec<u8>,
    pos: usize,
    eof: bool,
    line: usize,
    col: usize,
    finished: bool,
}

impl<R: std::io::BufRead> OfnChunkStream<R> {
    const COMPACT_THRESHOLD: usize = 128 * 1024;

    pub(crate) fn new(reader: R) -> Self {
        Self {
            reader,
            buf: Vec::with_capacity(256 * 1024),
            pos: 0,
            eof: false,
            line: 1,
            col: 1,
            finished: false,
        }
    }

    fn compact_if_needed(&mut self) {
        if self.pos >= Self::COMPACT_THRESHOLD {
            self.buf.drain(..self.pos);
            self.pos = 0;
        }
    }

    fn ensure(&mut self, needed: usize) -> Result<bool, ParseError> {
        self.compact_if_needed();
        while self.buf.len() - self.pos < needed && !self.eof {
            let chunk = self
                .reader
                .fill_buf()
                .map_err(|e| err_at(self.line, self.col, format!("I/O read error: {e}")))?;
            if chunk.is_empty() {
                self.eof = true;
                break;
            }
            let take = chunk.len();
            self.buf.extend_from_slice(chunk);
            self.reader.consume(take);
        }
        Ok(self.buf.len() - self.pos >= needed)
    }

    fn peek_byte(&mut self) -> Result<Option<u8>, ParseError> {
        if !self.ensure(1)? {
            return Ok(None);
        }
        Ok(Some(self.buf[self.pos]))
    }

    fn bump(&mut self) -> Option<u8> {
        if self.pos >= self.buf.len() {
            return None;
        }
        let b = self.buf[self.pos];
        self.pos += 1;
        if b == b'\n' {
            self.line += 1;
            self.col = 1;
        } else {
            self.col += 1;
        }
        Some(b)
    }

    fn skip_trivia(&mut self) -> Result<(), ParseError> {
        loop {
            while let Some(b) = self.peek_byte()? {
                if b.is_ascii_whitespace() {
                    self.bump();
                } else {
                    break;
                }
            }
            if self.peek_byte()? == Some(b'#') {
                while let Some(b) = self.peek_byte()? {
                    self.bump();
                    if b == b'\n' {
                        break;
                    }
                }
                continue;
            }
            return Ok(());
        }
    }

    /// Consume and append one `<...>` IRI token into `out`.
    fn read_iri_into(&mut self, out: &mut Vec<u8>) -> Result<(), ParseError> {
        let start_line = self.line;
        let start_col = self.col;
        let b0 = self.bump().expect("caller checked '<'");
        out.push(b0);
        while let Some(b) = self.peek_byte()? {
            self.bump();
            out.push(b);
            if b == b'>' {
                return Ok(());
            }
            if b == b'\n' || b == b'\r' {
                return Err(err_at(start_line, start_col, "unterminated `<iri>`"));
            }
        }
        Err(err_at(start_line, start_col, "unterminated `<iri>`"))
    }

    /// Consume and append one `"..."` string literal (respecting `\` escapes) into `out`.
    fn read_string_into(&mut self, out: &mut Vec<u8>) -> Result<(), ParseError> {
        let start_line = self.line;
        let start_col = self.col;
        let b0 = self.bump().expect("caller checked '\"'");
        out.push(b0);
        let mut escaped = false;
        while let Some(b) = self.peek_byte()? {
            self.bump();
            out.push(b);
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == b'"' {
                return Ok(());
            }
        }
        Err(err_at(start_line, start_col, "unterminated string literal"))
    }

    /// Read from `(` at depth 1 until its matching `)` back to depth 0,
    /// appending all bytes into `out`.
    fn read_balanced_parens_into(&mut self, out: &mut Vec<u8>) -> Result<(), ParseError> {
        let start_line = self.line;
        let start_col = self.col;
        let b0 = self.bump().expect("caller checked '('");
        out.push(b0);
        let mut depth: usize = 1;
        while depth > 0 {
            let Some(b) = self.peek_byte()? else {
                return Err(err_at(start_line, start_col, "unclosed `(`"));
            };
            match b {
                b'#' => {
                    while let Some(cb) = self.peek_byte()? {
                        self.bump();
                        out.push(cb);
                        if cb == b'\n' {
                            break;
                        }
                    }
                }
                b'<' => self.read_iri_into(out)?,
                b'"' => self.read_string_into(out)?,
                b'(' => {
                    self.bump();
                    out.push(b'(');
                    depth += 1;
                }
                b')' => {
                    self.bump();
                    out.push(b')');
                    depth -= 1;
                }
                _ => {
                    self.bump();
                    out.push(b);
                }
            }
            self.compact_if_needed();
        }
        Ok(())
    }

    /// Read `Prefix(...)* Ontology(<iri>? <iri>?` and return owned prefix bindings.
    pub(crate) fn read_prelude(&mut self) -> Result<FxMap<String, String>, Vec<ParseError>> {
        // Skip optional UTF-8 BOM.
        if self.ensure(3).map_err(|e| vec![e])?
            && self.buf[self.pos..self.pos + 3] == [0xEF, 0xBB, 0xBF]
        {
            self.pos += 3;
        }
        let mut prelude_bytes: Vec<u8> = Vec::with_capacity(4096);
        loop {
            self.skip_trivia().map_err(|e| vec![e])?;
            let Some(_b) = self.peek_byte().map_err(|e| vec![e])? else {
                return Err(vec![err_at(self.line, self.col, "expected `Ontology(`")]);
            };
            // Read keyword token.
            let kw_start = prelude_bytes.len();
            while let Some(kb) = self.peek_byte().map_err(|e| vec![e])? {
                if kb.is_ascii_alphanumeric() || kb == b'_' || kb == b'-' {
                    self.bump();
                    prelude_bytes.push(kb);
                } else {
                    break;
                }
            }
            let kw = std::str::from_utf8(&prelude_bytes[kw_start..])
                .unwrap_or("")
                .to_owned();
            if kw == "Prefix" {
                self.skip_trivia().map_err(|e| vec![e])?;
                if self.peek_byte().map_err(|e| vec![e])? != Some(b'(') {
                    return Err(vec![err_at(
                        self.line,
                        self.col,
                        "expected `(` after `Prefix`",
                    )]);
                }
                self.read_balanced_parens_into(&mut prelude_bytes)
                    .map_err(|e| vec![e])?;
                prelude_bytes.push(b'\n');
                continue;
            }
            if kw != "Ontology" {
                return Err(vec![err_at(self.line, self.col, "expected `Ontology(`")]);
            }
            self.skip_trivia().map_err(|e| vec![e])?;
            if self.peek_byte().map_err(|e| vec![e])? != Some(b'(') {
                return Err(vec![err_at(
                    self.line,
                    self.col,
                    "expected `(` after `Ontology`",
                )]);
            }
            self.bump();
            prelude_bytes.push(b'(');
            // Consume up to 2 optional ontology / version IRIs.
            for _ in 0..2 {
                self.skip_trivia().map_err(|e| vec![e])?;
                if self.peek_byte().map_err(|e| vec![e])? == Some(b'<') {
                    prelude_bytes.push(b' ');
                    self.read_iri_into(&mut prelude_bytes).map_err(|e| vec![e])?;
                } else {
                    break;
                }
            }
            break;
        }
        let prelude_str = std::str::from_utf8(&prelude_bytes)
            .map_err(|e| vec![err_at(1, 1, format!("invalid UTF-8 in prelude: {e}"))])?;
        let captured = parse_prelude_capture(prelude_str).map_err(|e| vec![e])?;
        let owned: FxMap<String, String> = captured
            .prefixes
            .into_iter()
            .map(|(k, v)| (k.to_owned(), v.to_owned()))
            .collect();
        Ok(owned)
    }

    /// Read the next batch of complete top-level OFN axioms up to `target_bytes`.
    /// Returns `Ok(None)` cleanly once the closing `)` of `Ontology(...)` has
    /// been consumed and verified to have no trailing tokens.
    pub(crate) fn next_batch(
        &mut self,
        target_bytes: usize,
    ) -> Result<Option<OwnedOfnChunk>, ParseError> {
        if self.finished {
            return Ok(None);
        }
        self.skip_trivia()?;
        let batch_line = self.line;
        let batch_col = self.col;
        let mut out: Vec<u8> = Vec::with_capacity(target_bytes.min(4 * 1024 * 1024));
        let mut has_axioms = false;

        loop {
            self.skip_trivia()?;
            let Some(b) = self.peek_byte()? else {
                return Err(err_at(
                    self.line,
                    self.col,
                    "expected axiom or Ontology closing parenthesis",
                ));
            };
            if b == b')' {
                self.bump();
                self.skip_trivia()?;
                if self.peek_byte()?.is_some() {
                    return Err(err_at(
                        self.line,
                        self.col,
                        "unexpected token after Ontology closing parenthesis",
                    ));
                }
                self.finished = true;
                break;
            }
            if has_axioms && out.len() >= target_bytes {
                break;
            }
            // Read one top-level axiom: `Keyword(...)`.
            let ax_line = self.line;
            let ax_col = self.col;
            if has_axioms {
                out.push(b'\n');
            }
            let kw_start = out.len();
            while let Some(kb) = self.peek_byte()? {
                if kb.is_ascii_alphanumeric() || kb == b'_' || kb == b'-' {
                    self.bump();
                    out.push(kb);
                } else {
                    break;
                }
            }
            if out.len() == kw_start {
                return Err(err_at(
                    ax_line,
                    ax_col,
                    "expected axiom or Ontology closing parenthesis",
                ));
            }
            self.skip_trivia()?;
            if self.peek_byte()? != Some(b'(') {
                return Err(err_at(
                    self.line,
                    self.col,
                    "expected '(' after axiom keyword",
                ));
            }
            self.read_balanced_parens_into(&mut out)?;
            has_axioms = true;
        }

        if !has_axioms {
            return Ok(None);
        }
        let text = String::from_utf8(out)
            .map_err(|e| err_at(batch_line, batch_col, format!("invalid UTF-8: {e}")))?;
        Ok(Some(OwnedOfnChunk {
            text,
            line: batch_line,
            col: batch_col,
        }))
    }
}

/// Output of [`parse_prelude_capture`]: the byte offset where the
/// axiom list begins, plus the prefix bindings to share with each
/// chunk parser.
pub(crate) struct PreludeCapture<'src> {
    pub body_start: usize,
    pub prefixes: FxMap<&'src str, &'src str>,
}

/// Sequentially parse `Prefix(...)` declarations and the
/// `Ontology(<iri>?<iri>?` header, returning the byte offset where
/// axioms begin and the prefix map. Used by the parallel path
/// before dispatching chunked body parsers.
pub(crate) fn parse_prelude_capture(text: &str) -> Result<PreludeCapture<'_>, ParseError> {
    let lexer = Lexer::new(text);
    let mut parser = Parser::new(lexer);
    parser.parse_prelude()?;
    // Lookahead may contain any token, including the closing parenthesis
    // of an empty ontology. Preserve its source position for the body scan.
    let body_start = if parser.peeked.is_some() {
        parser.peeked_start
    } else {
        parser.lexer.pos
    };
    let prefixes = std::mem::take(&mut parser.prefixes);
    Ok(PreludeCapture {
        body_start,
        prefixes,
    })
}

/// A complete-axiom slice and its document coordinates.
#[derive(Debug)]
pub(crate) struct AxiomChunk {
    pub start: usize,
    pub end: usize,
    pub line: usize,
    pub col: usize,
}

/// Validate the complete wrapper and choose boundaries outside nested expressions,
/// strings, IRIs and comments. Keep only O(worker count) boundary metadata.
pub(crate) fn split_axiom_chunks(
    text: &str,
    body_start: usize,
    num_chunks: usize,
) -> Result<Vec<AxiomChunk>, ParseError> {
    let mut lexer = Lexer::new(text);
    lexer.pos = body_start;
    lexer.line = 1 + text.as_bytes()[..body_start]
        .iter()
        .filter(|&&b| b == b'\n')
        .count();
    lexer.line_start = text.as_bytes()[..body_start]
        .iter()
        .rposition(|&b| b == b'\n')
        .map_or(0, |p| p + 1);
    let chunk_size = ((text.len() - body_start) / num_chunks.max(1)).max(64 * 1024);
    let mut chunks = Vec::new();
    let mut start = body_start;
    let mut line = lexer.line;
    let mut col = lexer.col();
    loop {
        lexer.skip_trivia();
        let token_start = lexer.pos;
        let token_line = lexer.line;
        let token_col = lexer.col();
        match lexer.next_token()? {
            Some(Token {
                kind: TokenKind::Ident(_),
                ..
            }) => {
                if token_start >= start + chunk_size && chunks.len() + 1 < num_chunks {
                    chunks.push(AxiomChunk {
                        start,
                        end: token_start,
                        line,
                        col,
                    });
                    start = token_start;
                    line = token_line;
                    col = token_col;
                }
                match lexer.next_token()? {
                    Some(Token {
                        kind: TokenKind::LParen,
                        ..
                    }) => {}
                    _ => {
                        return Err(ParseError {
                            line: lexer.line,
                            col: lexer.col(),
                            message: "expected '(' after axiom keyword".into(),
                        });
                    }
                }
                lexer.skip_to_depth(1, 0)?;
            }
            Some(Token {
                kind: TokenKind::RParen,
                ..
            }) => {
                chunks.push(AxiomChunk {
                    start,
                    end: token_start,
                    line,
                    col,
                });
                if let Some(t) = lexer.next_token()? {
                    return Err(ParseError {
                        line: t.line,
                        col: t.col,
                        message: "unexpected token after Ontology closing parenthesis".into(),
                    });
                }
                return Ok(chunks);
            }
            _ => {
                return Err(ParseError {
                    line: token_line,
                    col: token_col,
                    message: "expected axiom or Ontology closing parenthesis".into(),
                });
            }
        }
    }
}

/// Parse `chunk_text` as a sequence of OFN axioms (no enclosing
/// `Ontology(...)` wrapper). `prefixes` carries the prefix
/// bindings collected from the prelude — entries borrow from the
/// original input text, so callers must keep that buffer alive
/// for the lifetime of `chunk_text`.
pub(crate) fn parse_chunk_body<'src>(
    chunk_text: &'src str,
    prefixes: &FxMap<&'src str, &'src str>,
) -> Result<Ontology, Vec<ParseError>> {
    let lexer = Lexer::new(chunk_text);
    let mut parser = Parser::new(lexer);
    parser.prefixes = prefixes.clone();
    parser.parse_chunk_axioms()
}

// ---------------------------------------------------------------- errors

/// A parse error with source-location context.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParseError {
    pub line: usize,
    pub col: usize,
    pub message: String,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}: {}", self.line, self.col, self.message)
    }
}

impl std::error::Error for ParseError {}

fn err_at(line: usize, col: usize, msg: impl Into<String>) -> ParseError {
    ParseError {
        line,
        col,
        message: msg.into(),
    }
}

// ---------------------------------------------------------------- tokens

/// One lexical unit. Identifier / IRI / string contents are `&str`
/// slices into the parser's source — zero-copy.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
enum TokenKind<'src> {
    LParen,
    RParen,
    Equals,
    /// An identifier — keyword or prefixed-name. Prefixed names
    /// keep their colon (`pizza:Topping`).
    Ident(&'src str),
    /// `<iri>` literal, with the brackets stripped.
    Iri(&'src str),
    /// Raw quoted text and optional language tag, borrowing the input.
    /// Escapes are validated by the lexer and decoded when materialized.
    String(&'src str, Option<&'src str>),
    /// Decimal integer literal (used by cardinality restrictions).
    Integer(u32),
    /// `^^` literal-typed-as suffix.
    DoubleCaret,
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
struct Token<'src> {
    kind: TokenKind<'src>,
    line: usize,
    col: usize,
}

// ---------------------------------------------------------------- lexer

/// Pull-iterator lexer. Holds the input slice and the byte cursor;
/// produces one token at a time on demand.
struct Lexer<'src> {
    src: &'src str,
    bytes: &'src [u8],
    pos: usize,
    line: usize,
    line_start: usize,
}

impl<'src> Lexer<'src> {
    fn new(src: &'src str) -> Self {
        Self {
            src,
            bytes: src.as_bytes(),
            pos: 0,
            line: 1,
            line_start: 0,
        }
    }

    /// Consume whitespace + `#`-to-EOL comments. Returns when the
    /// cursor sits on a non-whitespace, non-comment character or
    /// the end of input.
    #[inline]
    fn skip_trivia(&mut self) {
        loop {
            if self.pos >= self.bytes.len() {
                return;
            }
            let b = self.bytes[self.pos];
            match b {
                b' ' | b'\t' | b'\r' => {
                    self.pos += 1;
                }
                b'\n' => {
                    self.pos += 1;
                    self.line += 1;
                    self.line_start = self.pos;
                }
                b'#' => {
                    while self.pos < self.bytes.len() && self.bytes[self.pos] != b'\n' {
                        self.pos += 1;
                    }
                }
                _ => return,
            }
        }
    }

    fn col(&self) -> usize {
        self.pos - self.line_start + 1
    }

    /// Try to lex one token. `Ok(None)` means EOF was reached
    /// cleanly; `Ok(Some(_))` is a token; `Err` is a lex error.
    #[inline]
    fn next_token(&mut self) -> Result<Option<Token<'src>>, ParseError> {
        self.skip_trivia();
        if self.pos >= self.bytes.len() {
            return Ok(None);
        }
        let line = self.line;
        let col = self.col();
        let b = self.bytes[self.pos];

        match b {
            b'(' => {
                self.pos += 1;
                Ok(Some(Token {
                    kind: TokenKind::LParen,
                    line,
                    col,
                }))
            }
            b')' => {
                self.pos += 1;
                Ok(Some(Token {
                    kind: TokenKind::RParen,
                    line,
                    col,
                }))
            }
            b'=' => {
                self.pos += 1;
                Ok(Some(Token {
                    kind: TokenKind::Equals,
                    line,
                    col,
                }))
            }
            b'<' => self.lex_iri(line, col).map(Some),
            b'"' => self.lex_string(line, col).map(Some),
            b'^' => {
                self.pos += 1;
                if self.pos < self.bytes.len() && self.bytes[self.pos] == b'^' {
                    self.pos += 1;
                    Ok(Some(Token {
                        kind: TokenKind::DoubleCaret,
                        line,
                        col,
                    }))
                } else {
                    Err(err_at(line, col, "expected `^^` after `^`"))
                }
            }
            c if c.is_ascii_digit() => self.lex_integer(line, col).map(Some),
            c if is_ident_start_byte(c) => Ok(Some(self.lex_ident(line, col))),
            other => Err(err_at(
                line,
                col,
                format!("unexpected character `{}`", other as char),
            )),
        }
    }

    fn lex_iri(&mut self, line: usize, col: usize) -> Result<Token<'src>, ParseError> {
        // self.bytes[self.pos] == '<'
        self.pos += 1; // consume `<`
        let start = self.pos;
        let rest = &self.bytes[self.pos..];
        // Vectorisable single-byte search; LLVM lowers
        // `iter().position(|&b| b == X)` to a `memchr`-shaped scan
        // on arm64 / x86. IRIs are typically short and on a single
        // line — if there are no embedded newlines we skip the
        // line tracker pass entirely.
        let body_len = rest
            .iter()
            .position(|&b| b == b'>')
            .ok_or_else(|| err_at(line, col, "unterminated <IRI>"))?;
        let body = &rest[..body_len];
        if body.contains(&b'\n') {
            // Rare: IRI literal with embedded newlines. Fold newline
            // tracking in a second pass — still cheaper than the
            // per-byte branchy scan because each pass vectorises.
            for (i, &b) in body.iter().enumerate() {
                if b == b'\n' {
                    self.line += 1;
                    self.line_start = self.pos + i + 1;
                }
            }
        }
        let inner = &self.src[start..start + body_len];
        self.pos = start + body_len + 1; // consume `>`
        Ok(Token {
            kind: TokenKind::Iri(inner),
            line,
            col,
        })
    }

    fn lex_string(&mut self, line: usize, col: usize) -> Result<Token<'src>, ParseError> {
        // self.bytes[self.pos] == '"'
        self.pos += 1;
        let start = self.pos;
        // Common-case fast path: scan to the next `"` / `\\` / `\n`
        // via position(), which LLVM lowers to a vector compare on
        // arm64 NEON. For OWL2Bench-DL's 1.28M `xx/xx/xx`-shape
        // literals the inner loop becomes a single SIMD memchr-3.
        // Fall through to the byte loop for the rare slow paths
        // (escapes, embedded newlines).
        if let Some(off) = self.bytes[self.pos..]
            .iter()
            .position(|&b| b == b'"' || b == b'\\' || b == b'\n')
            && self.bytes[self.pos + off] == b'"'
        {
            let end = self.pos + off;
            let inner = &self.src[start..end];
            self.pos = end + 1;
            let lang = self.lex_language_tag()?;
            return Ok(Token {
                kind: TokenKind::String(inner, lang),
                line,
                col,
            });
        }
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'\\' {
                if !matches!(self.bytes.get(self.pos + 1), Some(b'\\' | b'"')) {
                    return Err(err_at(
                        self.line,
                        self.col(),
                        "invalid OFN string escape: only escaped quote and backslash are allowed",
                    ));
                }
                self.pos += 2;
                continue;
            }
            if b == b'"' {
                let inner = &self.src[start..self.pos];
                self.pos += 1;
                let lang = self.lex_language_tag()?;
                return Ok(Token {
                    kind: TokenKind::String(inner, lang),
                    line,
                    col,
                });
            }
            if b == b'\n' {
                self.line += 1;
                self.line_start = self.pos + 1;
            }
            self.pos += 1;
        }
        Err(err_at(line, col, "unterminated string literal"))
    }

    fn lex_language_tag(&mut self) -> Result<Option<&'src str>, ParseError> {
        if self.bytes.get(self.pos) != Some(&b'@') {
            return Ok(None);
        }
        let line = self.line;
        let col = self.col();
        self.pos += 1;
        let start = self.pos;
        while self.pos < self.bytes.len()
            && (self.bytes[self.pos].is_ascii_alphanumeric() || self.bytes[self.pos] == b'-')
        {
            self.pos += 1;
        }
        let tag = &self.src[start..self.pos];
        oxrdf::Literal::new_language_tagged_literal("", tag)
            .map_err(|e| err_at(line, col, format!("invalid language tag: {e}")))?;
        Ok(Some(tag))
    }

    fn lex_integer(&mut self, line: usize, col: usize) -> Result<Token<'src>, ParseError> {
        let start = self.pos;
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
            self.pos += 1;
        }
        let text = &self.src[start..self.pos];
        let value: u32 = text
            .parse()
            .map_err(|_| err_at(line, col, format!("integer overflow at `{text}`")))?;
        Ok(Token {
            kind: TokenKind::Integer(value),
            line,
            col,
        })
    }

    #[inline]
    fn lex_ident(&mut self, line: usize, col: usize) -> Token<'src> {
        let start = self.pos;
        // `Iterator::position` over a byte slice gives LLVM more
        // freedom to autovectorize than the per-byte while-loop:
        // the closure is pure, the slice bounds are visible, and
        // the loop carry chain is just an index. Empirically a
        // small win on arm64 NEON for the long-tail of prefixed-
        // name idents in OWL2Bench-DL.
        let rest = &self.bytes[self.pos..];
        let len = rest
            .iter()
            .position(|&b| !is_ident_continue_byte(b))
            .unwrap_or(rest.len());
        self.pos += len;
        let inner = &self.src[start..self.pos];
        Token {
            kind: TokenKind::Ident(inner),
            line,
            col,
        }
    }

    /// Scan through a balanced expression without allocating nested tokens.
    /// Used for inert annotations, error recovery and parallel chunk boundaries.
    /// Parentheses inside IRIs, strings and comments do not affect depth.
    /// Returns the final depth and tracks source lines for diagnostics.
    fn skip_to_depth(&mut self, mut depth: usize, target: usize) -> Result<usize, ParseError> {
        while depth > target && self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            match b {
                b'(' => {
                    depth += 1;
                    self.pos += 1;
                }
                b')' => {
                    depth -= 1;
                    self.pos += 1;
                }
                b'\n' => {
                    self.pos += 1;
                    self.line += 1;
                    self.line_start = self.pos;
                }
                b'<' => {
                    // IRI body — skip to matching `>`.
                    self.pos += 1;
                    while self.pos < self.bytes.len() && self.bytes[self.pos] != b'>' {
                        if self.bytes[self.pos] == b'\n' {
                            self.line += 1;
                            self.line_start = self.pos + 1;
                        }
                        self.pos += 1;
                    }
                    if self.pos < self.bytes.len() {
                        self.pos += 1;
                    }
                }
                b'"' => {
                    // Share lexical validation with materialized literals.
                    self.lex_string(self.line, self.col())?;
                }
                b'#' => {
                    // Skip to EOL.
                    while self.pos < self.bytes.len() && self.bytes[self.pos] != b'\n' {
                        self.pos += 1;
                    }
                }
                _ => self.pos += 1,
            }
        }
        if depth > target {
            return Err(err_at(
                self.line,
                self.col(),
                "unexpected EOF inside skipped expression",
            ));
        }
        Ok(depth)
    }
}

impl<'src> Iterator for Lexer<'src> {
    type Item = Result<Token<'src>, ParseError>;
    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.next_token().transpose()
    }
}

#[inline]
fn is_ident_start_byte(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_' || b == b':'
}

#[inline]
fn is_ident_continue_byte(b: u8) -> bool {
    is_ident_start_byte(b) || b.is_ascii_digit() || b == b'-' || b == b'.'
}

// ---------------------------------------------------------------- parser

/// In-progress parser state.
struct Parser<'src> {
    lexer: Lexer<'src>,
    /// One-token lookahead buffer and the cursor before that token's trivia.
    peeked: Option<Token<'src>>,
    peeked_start: usize,
    prefixes: FxMap<&'src str, &'src str>,
    /// Per-name caches: prefixed-name slice → interned ID. Every
    /// repeated occurrence after the first costs an O(1) hash
    /// lookup and zero allocations.
    concept_cache: FxMap<&'src str, ConceptName>,
    role_cache: FxMap<&'src str, RoleName>,
    individual_cache: FxMap<&'src str, IndividualName>,
    data_property_cache: FxMap<&'src str, sroiq_syntax::DataPropertyName>,
    ontology: Ontology,
    declaration_iris: Option<Vec<String>>,
    /// Number of `(`s consumed without a matching `)`. Tracked so
    /// error recovery can sync back to the depth at which the
    /// failed axiom started, regardless of how deeply nested the
    /// error was.
    paren_depth: usize,
    /// Errors collected during recovery. The parser continues past
    /// each axiom-level failure; these are all returned together
    /// so migrating users see one full diagnostic pass.
    errors: Vec<ParseError>,
}

impl<'src> Parser<'src> {
    fn new(lexer: Lexer<'src>) -> Self {
        // OFN axioms in OWL2Bench-DL average ~100 bytes; sizing the
        // axiom vec from the byte length avoids the doubling-Vec
        // realloc cascade that shows up as `realloc` samples on
        // million-axiom inputs. The per-kind name caches grow on
        // demand — pre-sizing them to multi-million entries hurt
        // cache locality more than reallocation hurt.
        let cap_hint = lexer.bytes.len() / 100;
        Self {
            lexer,
            peeked: None,
            peeked_start: 0,
            prefixes: FxMap::default(),
            concept_cache: FxMap::default(),
            role_cache: FxMap::default(),
            individual_cache: FxMap::default(),
            data_property_cache: FxMap::default(),
            ontology: Ontology::with_capacity(cap_hint),
            declaration_iris: None,
            paren_depth: 0,
            errors: Vec::new(),
        }
    }

    // ---- token-stream helpers ----

    #[inline]
    fn peek(&mut self) -> Result<Option<&Token<'src>>, ParseError> {
        if self.peeked.is_none() {
            self.peeked_start = self.lexer.pos;
            self.peeked = self.lexer.next_token()?;
        }
        Ok(self.peeked.as_ref())
    }

    #[inline]
    fn next(&mut self) -> Result<Option<Token<'src>>, ParseError> {
        if let Some(t) = self.peeked.take() {
            return Ok(Some(t));
        }
        self.lexer.next_token()
    }

    fn expect_lparen(&mut self) -> Result<(), ParseError> {
        match self.next()? {
            Some(Token {
                kind: TokenKind::LParen,
                ..
            }) => {
                self.paren_depth += 1;
                Ok(())
            }
            Some(t) => Err(err_at(
                t.line,
                t.col,
                format!("expected `(`, got {:?}", t.kind),
            )),
            None => Err(err_at(0, 0, "expected `(`, got EOF")),
        }
    }

    fn expect_rparen(&mut self) -> Result<(), ParseError> {
        match self.next()? {
            Some(Token {
                kind: TokenKind::RParen,
                ..
            }) => {
                self.paren_depth = self.paren_depth.saturating_sub(1);
                Ok(())
            }
            Some(t) => Err(err_at(
                t.line,
                t.col,
                format!("expected `)`, got {:?}", t.kind),
            )),
            None => Err(err_at(0, 0, "expected `)`, got EOF")),
        }
    }

    /// Consume tokens until [`Self::paren_depth`] drops to
    /// `target`. Used by error recovery and by the existing
    /// "skip an axiom we don't support" path. `(` / `)` tokens
    /// adjust `paren_depth` so the counter stays accurate.
    fn sync_to_depth(&mut self, target: usize) -> Result<(), ParseError> {
        while self.paren_depth > target {
            match self.next()? {
                Some(Token {
                    kind: TokenKind::LParen,
                    ..
                }) => self.paren_depth += 1,
                Some(Token {
                    kind: TokenKind::RParen,
                    ..
                }) => self.paren_depth = self.paren_depth.saturating_sub(1),
                Some(_) => {}
                None => {
                    return Err(err_at(0, 0, "unexpected EOF during recovery sync"));
                }
            }
        }
        Ok(())
    }

    fn at_rparen(&mut self) -> Result<bool, ParseError> {
        Ok(matches!(
            self.peek()?,
            Some(Token {
                kind: TokenKind::RParen,
                ..
            })
        ))
    }

    fn eat_ident(&mut self, want: &str) -> Result<bool, ParseError> {
        if let Some(Token {
            kind: TokenKind::Ident(name),
            ..
        }) = self.peek()?
            && *name == want
        {
            self.peeked = None;
            return Ok(true);
        }
        Ok(false)
    }

    fn expect_ident(&mut self) -> Result<(&'src str, usize, usize), ParseError> {
        match self.next()? {
            Some(Token {
                kind: TokenKind::Ident(name),
                line,
                col,
            }) => Ok((name, line, col)),
            Some(t) => Err(err_at(
                t.line,
                t.col,
                format!("expected identifier, got {:?}", t.kind),
            )),
            None => Err(err_at(0, 0, "expected identifier, got EOF")),
        }
    }

    // ---- name resolution ----

    /// Resolve a prefixed-name slice (`pizza:Topping`) to its full
    /// IRI by consulting the prefix table.
    fn resolve_prefixed(
        &self,
        name: &'src str,
        line: usize,
        col: usize,
    ) -> Result<String, ParseError> {
        let Some(colon) = name.find(':') else {
            return Err(err_at(
                line,
                col,
                format!("expected prefixed name or full IRI, got bare `{name}`"),
            ));
        };
        let prefix = &name[..colon];
        let local = &name[colon + 1..];
        let base = self
            .prefixes
            .get(prefix)
            .copied()
            .ok_or_else(|| err_at(line, col, format!("unknown prefix `{prefix}:`")))?;
        Ok(format!("{base}{local}"))
    }

    fn parse_iri_token(&mut self) -> Result<(&'src str, usize, usize, bool), ParseError> {
        // Returns (text, line, col, is_full_iri).
        match self.next()? {
            Some(Token {
                kind: TokenKind::Iri(iri),
                line,
                col,
            }) => Ok((iri, line, col, true)),
            Some(Token {
                kind: TokenKind::Ident(name),
                line,
                col,
            }) => Ok((name, line, col, false)),
            Some(t) => Err(err_at(
                t.line,
                t.col,
                format!("expected IRI, got {:?}", t.kind),
            )),
            None => Err(err_at(0, 0, "expected IRI, got EOF")),
        }
    }

    fn parse_concept_name(&mut self) -> Result<ConceptName, ParseError> {
        let (text, line, col, is_full) = self.parse_iri_token()?;
        if is_full {
            // Full <iri>: slice borrows from the source — same key
            // shape as the prefixed-name path so the cache works.
            if let Some(&id) = self.concept_cache.get(text) {
                return Ok(id);
            }
            let id = self.ontology.interner_mut().intern_concept(text);
            self.concept_cache.insert(text, id);
            return Ok(id);
        }
        // Prefixed name. The slice itself is the cache key.
        if let Some(&id) = self.concept_cache.get(text) {
            return Ok(id);
        }
        let full = self.resolve_prefixed(text, line, col)?;
        let id = self.ontology.interner_mut().intern_concept_owned(full);
        self.concept_cache.insert(text, id);
        Ok(id)
    }

    fn parse_role_name(&mut self) -> Result<RoleName, ParseError> {
        let (text, line, col, is_full) = self.parse_iri_token()?;
        if is_full {
            if let Some(&id) = self.role_cache.get(text) {
                return Ok(id);
            }
            let id = self.ontology.interner_mut().intern_role(text);
            self.role_cache.insert(text, id);
            return Ok(id);
        }
        if let Some(&id) = self.role_cache.get(text) {
            return Ok(id);
        }
        let full = self.resolve_prefixed(text, line, col)?;
        let id = self.ontology.interner_mut().intern_role_owned(full);
        self.role_cache.insert(text, id);
        Ok(id)
    }

    fn parse_individual_name(&mut self) -> Result<IndividualName, ParseError> {
        // OWL 2 Functional Syntax uses a bare nodeID (`_:label`) for an
        // anonymous individual: https://www.w3.org/TR/owl2-syntax/#Anonymous_Individuals
        // Recognize it before prefixed-IRI resolution and keep its label in
        // the separate anonymous namespace. The legacy wrapper below shares
        // that namespace so both spellings identify the same document node.
        let bare_node_id = match self.peek()? {
            Some(Token {
                kind: TokenKind::Ident(node_id),
                line,
                col,
            }) if node_id.starts_with("_:") => Some((*node_id, *line, *col)),
            _ => None,
        };
        if let Some((node_id, line, col)) = bare_node_id {
            self.next()?;
            let label = &node_id[2..];
            if label.is_empty() {
                return Err(err_at(line, col, "blank-node identifier is empty"));
            }
            // BLANK_NODE_LABEL within the existing ASCII identifier lexer's
            // coverage. Dots are permitted internally, not at either end;
            // a digit or underscore may start the label, but a hyphen may not.
            if !label
                .as_bytes()
                .first()
                .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_')
                || label.ends_with('.')
                || !label
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.'))
            {
                return Err(err_at(line, col, "invalid blank-node identifier label"));
            }
            return Ok(self
                .ontology
                .interner_mut()
                .intern_anonymous_individual_with_label(label));
        }

        // Retain compatibility with the historical wrapper, including the
        // internal labels emitted by earlier versions of the OFN writer.
        let is_anonymous = matches!(
            self.peek()?,
            Some(Token {
                kind: TokenKind::Ident(name),
                ..
            }) if *name == "AnonymousIndividual"
        );
        if is_anonymous {
            let (_, line, col) = self.expect_ident()?;
            self.expect_lparen()?;
            let token = self.next()?.ok_or_else(|| {
                err_at(
                    line,
                    col,
                    "expected blank-node identifier after AnonymousIndividual",
                )
            })?;
            let (node_id, node_line, node_col) = match token.kind {
                TokenKind::Ident(node_id) => (node_id, token.line, token.col),
                other => {
                    return Err(err_at(
                        token.line,
                        token.col,
                        format!("expected blank-node identifier, got {other:?}"),
                    ));
                }
            };
            let label = node_id.strip_prefix("_:").ok_or_else(|| {
                err_at(
                    node_line,
                    node_col,
                    format!("blank-node identifier must start with `_:`, got `{node_id}`"),
                )
            })?;
            if label.is_empty() {
                return Err(err_at(
                    node_line,
                    node_col,
                    "blank-node identifier is empty",
                ));
            }
            self.expect_rparen()?;
            return Ok(self
                .ontology
                .interner_mut()
                .intern_anonymous_individual_with_label(label));
        }
        let (text, line, col, is_full) = self.parse_iri_token()?;
        if is_full {
            if let Some(&id) = self.individual_cache.get(text) {
                return Ok(id);
            }
            let id = self.ontology.interner_mut().intern_individual(text);
            self.individual_cache.insert(text, id);
            return Ok(id);
        }
        if let Some(&id) = self.individual_cache.get(text) {
            return Ok(id);
        }
        let full = self.resolve_prefixed(text, line, col)?;
        let id = self.ontology.interner_mut().intern_individual_owned(full);
        self.individual_cache.insert(text, id);
        Ok(id)
    }

    /// Parse a data-property IRI into the interner's data-property
    /// pool (disjoint from object-property names).
    fn parse_data_property_name(&mut self) -> Result<sroiq_syntax::DataPropertyName, ParseError> {
        let (text, line, col, is_full) = self.parse_iri_token()?;
        if is_full {
            if let Some(&id) = self.data_property_cache.get(text) {
                return Ok(id);
            }
            let id = self.ontology.interner_mut().intern_data_property(text);
            self.data_property_cache.insert(text, id);
            return Ok(id);
        }
        if let Some(&id) = self.data_property_cache.get(text) {
            return Ok(id);
        }
        let full = self.resolve_prefixed(text, line, col)?;
        let id = self.ontology.interner_mut().intern_data_property(&full);
        self.data_property_cache.insert(text, id);
        Ok(id)
    }

    fn parse_data_property_list(
        &mut self,
    ) -> Result<Vec<sroiq_syntax::DataPropertyName>, ParseError> {
        let mut list = Vec::new();
        while !self.at_rparen()? {
            list.push(self.parse_data_property_name()?);
        }
        Ok(list)
    }

    /// Parse a DataRange (Phase 9 chunk 3). Forms recognised:
    ///
    /// - **Bare datatype** `xsd:integer` or `<...#integer>` —
    ///   resolves to `Datatype::from_iri(...)`.
    /// - **DatatypeRestriction(Datatype FacetRestriction+)** —
    ///   facet-restricted datatype. Each FacetRestriction is
    ///   `<facet-iri> "value"^^<datatype>` or its prefix-resolved
    ///   form.
    /// - **DataIntersectionOf(DataRange DataRange ...)** /
    ///   **DataUnionOf(DataRange DataRange ...)** — set operations.
    /// - **DataComplementOf(DataRange)** — complement.
    /// - **DataOneOf(Literal+)** — enumerated literal set.
    fn parse_data_range(
        &mut self,
        depth: usize,
    ) -> Result<sroiq_syntax::datatype::DataRange, ParseError> {
        self.check_expression_depth(depth, "data-range expression")?;
        // Look at the next token. If it's an Ident, it's a constructor;
        // otherwise it's a bare datatype IRI.
        let peek = self.peek()?.copied();
        match peek {
            Some(Token {
                kind: TokenKind::Ident(name),
                ..
            }) if matches!(
                name,
                "DatatypeRestriction"
                    | "DataIntersectionOf"
                    | "DataUnionOf"
                    | "DataComplementOf"
                    | "DataOneOf"
            ) =>
            {
                // Consume the constructor ident.
                self.next()?;
                self.expect_lparen()?;
                let dr = match name {
                    "DatatypeRestriction" => {
                        let base_iri = self.parse_datatype_iri_string()?;
                        let base = sroiq_syntax::datatype::Datatype::from_iri(&base_iri);
                        let mut facets = Vec::new();
                        while !self.at_rparen()? {
                            let facet_iri = self.parse_datatype_iri_string()?;
                            let facet = sroiq_syntax::datatype::Facet::from_iri(&facet_iri)
                                .ok_or_else(|| {
                                    err_at(0, 0, format!("unknown facet IRI: {facet_iri}"))
                                })?;
                            let value = self.parse_literal()?;
                            facets.push((facet, value));
                        }
                        self.require_min_operands(name, facets.len(), 1)?;
                        sroiq_syntax::datatype::DataRange::Restriction { base, facets }
                    }
                    "DataIntersectionOf" => {
                        let mut parts = Vec::new();
                        while !self.at_rparen()? {
                            parts.push(self.parse_data_range(depth + 1)?);
                        }
                        self.require_min_operands(name, parts.len(), 2)?;
                        sroiq_syntax::datatype::DataRange::Intersection(parts)
                    }
                    "DataUnionOf" => {
                        let mut parts = Vec::new();
                        while !self.at_rparen()? {
                            parts.push(self.parse_data_range(depth + 1)?);
                        }
                        self.require_min_operands(name, parts.len(), 2)?;
                        sroiq_syntax::datatype::DataRange::Union(parts)
                    }
                    "DataComplementOf" => {
                        let inner = self.parse_data_range(depth + 1)?;
                        sroiq_syntax::datatype::DataRange::Complement(Box::new(inner))
                    }
                    "DataOneOf" => {
                        let mut literals = Vec::new();
                        while !self.at_rparen()? {
                            literals.push(self.parse_literal()?);
                        }
                        self.require_min_operands(name, literals.len(), 1)?;
                        sroiq_syntax::datatype::DataRange::OneOf(literals)
                    }
                    _ => unreachable!("matched on the constructor name"),
                };
                self.expect_rparen()?;
                Ok(dr)
            }
            _ => {
                // Bare datatype IRI.
                let iri = self.parse_datatype_iri_string()?;
                Ok(sroiq_syntax::datatype::DataRange::Datatype(
                    sroiq_syntax::datatype::Datatype::from_iri(&iri),
                ))
            }
        }
    }

    /// Helper: parse the next IRI token and return its string form
    /// (full IRI for `<...>` form, prefix-resolved string for
    /// `prefix:short`). Used by DataRange parsing where we need the
    /// resolved IRI rather than an interned name.
    fn parse_datatype_iri_string(&mut self) -> Result<String, ParseError> {
        let (text, line, col, is_full) = self.parse_iri_token()?;
        if is_full {
            Ok(text.to_string())
        } else {
            self.resolve_prefixed(text, line, col)
        }
    }

    /// Parse decoded text and retain language identity using the same
    /// rdf:langString representation as the RDF reader.
    fn parse_literal(&mut self) -> Result<sroiq_syntax::datatype::Literal, ParseError> {
        let (raw, lang) = match self.next()? {
            Some(Token {
                kind: TokenKind::String(s, lang),
                ..
            }) => (s, lang),
            Some(t) => {
                return Err(err_at(
                    t.line,
                    t.col,
                    format!("expected string literal, got {:?}", t.kind),
                ));
            }
            None => return Err(err_at(0, 0, "expected string literal, got EOF")),
        };
        let lexical = if raw.contains('\\') {
            let mut decoded = String::with_capacity(raw.len());
            let mut chars = raw.chars();
            while let Some(c) = chars.next() {
                decoded.push(if c == '\\' {
                    chars.next().expect("lexer validated escape")
                } else {
                    c
                });
            }
            decoded
        } else {
            raw.to_string()
        };
        if let Some(tag) = lang {
            if let Some(Token {
                kind: TokenKind::DoubleCaret,
                line,
                col,
            }) = self.peek()?.copied()
            {
                return Err(err_at(
                    line,
                    col,
                    "language-tagged literal cannot also have a datatype suffix",
                ));
            }
            return Ok(sroiq_syntax::datatype::Literal {
                lexical,
                datatype: sroiq_syntax::datatype::Datatype::from_iri(
                    "http://www.w3.org/1999/02/22-rdf-syntax-ns#langString",
                ),
                lang: Some(tag.to_ascii_lowercase()),
            });
        }
        // Peek for `^^<datatype-iri>`.
        let datatype = if let Some(Token {
            kind: TokenKind::DoubleCaret,
            ..
        }) = self.peek()?
        {
            // Consume `^^`.
            self.next()?;
            // The datatype IRI follows. Reuse the parse_iri_token
            // path (handles full `<...>` IRIs and prefixed names).
            let (iri_text, dt_line, dt_col, is_full) = self.parse_iri_token()?;
            let resolved: String = if is_full {
                iri_text.to_string()
            } else {
                self.resolve_prefixed(iri_text, dt_line, dt_col)?
            };
            sroiq_syntax::datatype::Datatype::from_iri(&resolved)
        } else {
            // Untagged plain literals denote xsd:string values.
            sroiq_syntax::datatype::Datatype::String
        };
        Ok(sroiq_syntax::datatype::Literal {
            lexical,
            datatype,
            lang: None,
        })
    }

    // ---- top level ----

    fn parse_document(&mut self) -> Result<Ontology, Vec<ParseError>> {
        // Prefix declarations.
        match self.parse_prelude() {
            Ok(()) => {}
            Err(e) => {
                self.errors.push(e);
                // Prelude failures are pre-axiom-list — we can't
                // meaningfully recover. Bail with the collected
                // errors.
                return Err(std::mem::take(&mut self.errors));
            }
        }
        // Axiom list with per-axiom error recovery.
        loop {
            match self.at_rparen() {
                Ok(true) => break,
                Ok(false) => {}
                Err(e) => {
                    self.errors.push(e);
                    // Lex error during axiom-list peek — unrecoverable.
                    return Err(std::mem::take(&mut self.errors));
                }
            }
            let axiom_start_depth = self.paren_depth;
            if let Err(e) = self.parse_one_axiom_with_close() {
                self.errors.push(e);
                // Sync past the axiom's outer `)` so the next
                // iteration sees a fresh axiom.
                if self.paren_depth > axiom_start_depth {
                    if let Err(sync_err) = self.sync_to_depth(axiom_start_depth) {
                        self.errors.push(sync_err);
                        return Err(std::mem::take(&mut self.errors));
                    }
                } else {
                    // The error fired before any `(` was consumed
                    // (e.g., expect_ident on a non-ident token).
                    // Advance one token to make progress and
                    // avoid an infinite loop.
                    let advanced = match self.next() {
                        Ok(Some(_)) => true,
                        Ok(None) => false,
                        Err(e) => {
                            self.errors.push(e);
                            return Err(std::mem::take(&mut self.errors));
                        }
                    };
                    if !advanced {
                        // Truly EOF — give up on the axiom list.
                        break;
                    }
                }
            }
        }
        if let Err(e) = self.expect_rparen() {
            self.errors.push(e);
        }
        match self.next() {
            Ok(None) => {}
            Ok(Some(t)) => self.errors.push(ParseError {
                line: t.line,
                col: t.col,
                message: "unexpected token after Ontology closing parenthesis".into(),
            }),
            Err(e) => self.errors.push(e),
        }
        if self.errors.is_empty() {
            Ok(std::mem::take(&mut self.ontology))
        } else {
            Err(std::mem::take(&mut self.errors))
        }
    }

    /// Parse complete axioms through EOF; chunks exclude the ontology wrapper.
    pub(crate) fn parse_chunk_axioms(mut self) -> Result<Ontology, Vec<ParseError>> {
        loop {
            match self.peek() {
                Ok(None) => break,
                Ok(Some(t)) if matches!(t.kind, TokenKind::RParen) => {
                    let error = ParseError {
                        line: t.line,
                        col: t.col,
                        message: "unexpected top-level closing parenthesis in axiom chunk".into(),
                    };
                    self.errors.push(error);
                    return Err(self.errors);
                }
                Ok(Some(_)) => {}
                Err(e) => {
                    self.errors.push(e);
                    return Err(std::mem::take(&mut self.errors));
                }
            }
            let axiom_start_depth = self.paren_depth;
            if let Err(e) = self.parse_one_axiom_with_close() {
                self.errors.push(e);
                if self.paren_depth > axiom_start_depth {
                    if let Err(sync_err) = self.sync_to_depth(axiom_start_depth) {
                        self.errors.push(sync_err);
                        return Err(std::mem::take(&mut self.errors));
                    }
                } else {
                    let advanced = match self.next() {
                        Ok(Some(_)) => true,
                        Ok(None) => false,
                        Err(e) => {
                            self.errors.push(e);
                            return Err(std::mem::take(&mut self.errors));
                        }
                    };
                    if !advanced {
                        break;
                    }
                }
            }
        }
        if self.errors.is_empty() {
            Ok(std::mem::take(&mut self.ontology))
        } else {
            Err(std::mem::take(&mut self.errors))
        }
    }

    /// Pre-axiom-list portion of the document: prefix declarations
    /// and the `Ontology(...)` header up through the optional IRIs.
    /// Errors here aren't recoverable (we can't position to a
    /// stable sync point), so this returns a single `ParseError`.
    fn parse_prelude(&mut self) -> Result<(), ParseError> {
        while self.eat_ident("Prefix")? {
            self.parse_prefix_body()?;
        }
        if !self.eat_ident("Ontology")? {
            let (line, col) = match self.peek()? {
                Some(t) => (t.line, t.col),
                None => (0, 0),
            };
            return Err(err_at(line, col, "expected `Ontology(`"));
        }
        self.expect_lparen()?;
        if matches!(
            self.peek()?,
            Some(Token {
                kind: TokenKind::Iri(_),
                ..
            })
        ) {
            self.next()?;
        }
        if matches!(
            self.peek()?,
            Some(Token {
                kind: TokenKind::Iri(_),
                ..
            })
        ) {
            self.next()?;
        }
        Ok(())
    }

    /// Parse one axiom — including its closing `)`. Used in the
    /// recovery loop in [`parse_document`]: on error, the caller
    /// syncs back to the depth that held when this was called.
    fn parse_one_axiom_with_close(&mut self) -> Result<(), ParseError> {
        self.parse_axiom_or_skip()?;
        Ok(())
    }

    fn parse_prefix_body(&mut self) -> Result<(), ParseError> {
        self.expect_lparen()?;
        // Format: `name = <iri>`, with name potentially the empty
        // string (the leading `:`) for the default prefix.
        let prefix_token_text: &'src str;
        let prefix_line;
        let prefix_col;
        match self.peek()?.copied() {
            Some(Token {
                kind: TokenKind::Ident(name),
                line,
                col,
            }) => {
                prefix_token_text = name;
                prefix_line = line;
                prefix_col = col;
                self.next()?;
            }
            Some(t) if matches!(t.kind, TokenKind::Equals) => {
                prefix_token_text = "";
                prefix_line = t.line;
                prefix_col = t.col;
            }
            other => {
                let (line, col) = other.map(|t| (t.line, t.col)).unwrap_or((0, 0));
                return Err(err_at(line, col, "expected prefix name"));
            }
        }
        // Strip trailing `:` if present (`prefix:` style).
        let prefix_name = prefix_token_text.trim_end_matches(':');
        // Consume `=`.
        match self.next()? {
            Some(Token {
                kind: TokenKind::Equals,
                ..
            }) => {}
            Some(t) => return Err(err_at(t.line, t.col, "expected `=` in prefix")),
            None => return Err(err_at(0, 0, "expected `=`, got EOF")),
        }
        // Consume `<iri>`.
        let iri = match self.next()? {
            Some(Token {
                kind: TokenKind::Iri(iri),
                ..
            }) => iri,
            Some(t) => return Err(err_at(t.line, t.col, "expected <IRI> in prefix")),
            None => return Err(err_at(0, 0, "expected <IRI>, got EOF")),
        };
        self.expect_rparen()?;
        // Determinism: forbid prefix shadowing. A re-declaration is
        // a hard error rather than a silent overwrite.
        if let Some(prior) = self.prefixes.get(prefix_name) {
            if *prior != iri {
                return Err(err_at(
                    prefix_line,
                    prefix_col,
                    format!("prefix `{prefix_name}:` redeclared from <{prior}> to <{iri}>"),
                ));
            }
            // Identical re-declaration is harmless.
            return Ok(());
        }
        self.prefixes.insert(prefix_name, iri);
        Ok(())
    }

    fn parse_axiom_or_skip(&mut self) -> Result<(), ParseError> {
        let (head, line, col) = self.expect_ident()?;
        self.expect_lparen()?;
        self.skip_inline_annotations()?;
        match head {
            "Declaration" => {
                self.parse_declaration()?;
            }
            "SubClassOf" => {
                let lhs = self.parse_class_expression(0)?;
                let rhs = self.parse_class_expression(0)?;
                self.ontology.add_axiom(Axiom::SubClassOf(lhs, rhs));
            }
            "EquivalentClasses" => {
                let parts = self.parse_class_expression_list(0)?;
                self.require_min_operands(head, parts.len(), 2)?;
                self.ontology.add_axiom(Axiom::EquivalentClasses(parts));
            }
            "DisjointClasses" => {
                let parts = self.parse_class_expression_list(0)?;
                self.require_min_operands(head, parts.len(), 2)?;
                self.ontology.add_axiom(Axiom::DisjointClasses(parts));
            }
            "DisjointUnion" => {
                let name = self.parse_concept_name()?;
                let head_class = match self.ontology.interner().resolve_concept(name) {
                    Some("http://www.w3.org/2002/07/owl#Thing") => Concept::Top,
                    Some("http://www.w3.org/2002/07/owl#Nothing") => Concept::Bottom,
                    _ => Concept::Named(name),
                };
                let parts = self.parse_class_expression_list(0)?;
                self.require_min_operands(head, parts.len(), 2)?;
                let union = Concept::or(parts.iter().cloned());
                self.ontology
                    .add_axiom(Axiom::EquivalentClasses(vec![head_class, union]));
                self.ontology.add_axiom(Axiom::DisjointClasses(parts));
            }
            "SubObjectPropertyOf" => {
                let lhs = self.parse_object_property_chain_or_role()?;
                let rhs = self.parse_role()?;
                self.ontology
                    .add_axiom(Axiom::SubObjectPropertyOf(lhs, rhs));
            }
            "EquivalentObjectProperties" => {
                let roles = self.parse_role_list()?;
                self.require_min_operands(head, roles.len(), 2)?;
                self.ontology
                    .add_axiom(Axiom::EquivalentObjectProperties(roles));
            }
            "DisjointObjectProperties" => {
                let roles = self.parse_role_list()?;
                self.require_min_operands(head, roles.len(), 2)?;
                self.ontology
                    .add_axiom(Axiom::DisjointObjectProperties(roles));
            }
            "InverseObjectProperties" => {
                let r1 = self.parse_role()?;
                let r2 = self.parse_role()?;
                self.ontology
                    .add_axiom(Axiom::InverseObjectProperties(r1, r2));
            }
            "ObjectPropertyDomain" => {
                let r = self.parse_role()?;
                let c = self.parse_class_expression(0)?;
                self.ontology.add_axiom(Axiom::ObjectPropertyDomain(r, c));
            }
            "ObjectPropertyRange" => {
                let r = self.parse_role()?;
                let c = self.parse_class_expression(0)?;
                self.ontology.add_axiom(Axiom::ObjectPropertyRange(r, c));
            }
            "FunctionalObjectProperty" => {
                let r = self.parse_role()?;
                self.ontology.add_axiom(Axiom::FunctionalObjectProperty(r));
            }
            "InverseFunctionalObjectProperty" => {
                let r = self.parse_role()?;
                self.ontology
                    .add_axiom(Axiom::InverseFunctionalObjectProperty(r));
            }
            "ReflexiveObjectProperty" => {
                let r = self.parse_role()?;
                self.ontology.add_axiom(Axiom::ReflexiveObjectProperty(r));
            }
            "IrreflexiveObjectProperty" => {
                let r = self.parse_role()?;
                self.ontology.add_axiom(Axiom::IrreflexiveObjectProperty(r));
            }
            "SymmetricObjectProperty" => {
                let r = self.parse_role()?;
                self.ontology.add_axiom(Axiom::SymmetricObjectProperty(r));
            }
            "AsymmetricObjectProperty" => {
                let r = self.parse_role()?;
                self.ontology.add_axiom(Axiom::AsymmetricObjectProperty(r));
            }
            "TransitiveObjectProperty" => {
                let r = self.parse_role()?;
                self.ontology.add_axiom(Axiom::TransitiveObjectProperty(r));
            }
            "ClassAssertion" => {
                let c = self.parse_class_expression(0)?;
                let i = self.parse_individual_name()?;
                self.ontology.add_axiom(Axiom::ClassAssertion(c, i));
            }
            "ObjectPropertyAssertion" => {
                let r = self.parse_role()?;
                let a = self.parse_individual_name()?;
                let b = self.parse_individual_name()?;
                // OWL 2 semantics: `ObjectPropertyAssertion(R⁻, a, b)`
                // is equivalent to `ObjectPropertyAssertion(R, b, a)`.
                // Rewrite to the atomic form so the abox + matcher
                // never see Role::Inverse in role-assertion position.
                let (r, a, b) = match r {
                    Role::Inverse(rn) => (Role::Atomic(rn), b, a),
                    other => (other, a, b),
                };
                self.ontology
                    .add_axiom(Axiom::ObjectPropertyAssertion(r, a, b));
            }
            "NegativeObjectPropertyAssertion" => {
                let r = self.parse_role()?;
                let a = self.parse_individual_name()?;
                let b = self.parse_individual_name()?;
                // Same rewrite for NPA.
                let (r, a, b) = match r {
                    Role::Inverse(rn) => (Role::Atomic(rn), b, a),
                    other => (other, a, b),
                };
                self.ontology
                    .add_axiom(Axiom::NegativeObjectPropertyAssertion(r, a, b));
            }
            "SameIndividual" => {
                let inds = self.parse_individual_list()?;
                self.require_min_operands(head, inds.len(), 2)?;
                self.ontology.add_axiom(Axiom::SameIndividual(inds));
            }
            "DifferentIndividuals" => {
                let inds = self.parse_individual_list()?;
                self.require_min_operands(head, inds.len(), 2)?;
                self.ontology.add_axiom(Axiom::DifferentIndividuals(inds));
            }
            "AnnotationAssertion"
            | "SubAnnotationPropertyOf"
            | "AnnotationPropertyDomain"
            | "AnnotationPropertyRange"
            | "Annotation" => {
                // `Annotation(...)` at axiom level is an ontology-
                // level annotation (e.g. `Annotation(owl:versionInfo
                // "1.0")`); semantically inert for reasoning. Skip.
                self.skip_until_matching_rparen()?;
                return Ok(());
            }
            "Import" => {
                // `Import(<iri>)` records an external ontology
                // dependency. Storing the IRI lets callers
                // resolve and merge imports separately
                // (see `load_with_imports`).
                let (text, _line, _col, is_full) = self.parse_iri_token()?;
                let iri = if is_full {
                    text.to_string()
                } else {
                    self.resolve_prefixed(text, _line, _col)?
                };
                self.ontology.add_import(iri);
            }
            // Phase 9 follow-up — structural data-property axioms
            // (no literal-value parsing required). The data-property
            // tableau hooks (Phase 10 chunk 7 absorption) consume
            // these directly.
            "FunctionalDataProperty" => {
                let p = self.parse_data_property_name()?;
                self.ontology.add_axiom(Axiom::FunctionalDataProperty(p));
            }
            "SubDataPropertyOf" => {
                let sub = self.parse_data_property_name()?;
                let sup = self.parse_data_property_name()?;
                self.ontology.add_axiom(Axiom::SubDataPropertyOf(sub, sup));
            }
            "EquivalentDataProperties" => {
                let parts = self.parse_data_property_list()?;
                self.require_min_operands(head, parts.len(), 2)?;
                self.ontology
                    .add_axiom(Axiom::EquivalentDataProperties(parts));
            }
            "DisjointDataProperties" => {
                let parts = self.parse_data_property_list()?;
                self.require_min_operands(head, parts.len(), 2)?;
                self.ontology
                    .add_axiom(Axiom::DisjointDataProperties(parts));
            }
            "DataPropertyDomain" => {
                let p = self.parse_data_property_name()?;
                let c = self.parse_class_expression(0)?;
                self.ontology.add_axiom(Axiom::DataPropertyDomain(p, c));
            }
            // Phase 9 chunk 2 — typed-literal data-property axioms.
            "DataPropertyAssertion" => {
                let p = self.parse_data_property_name()?;
                let ind = self.parse_individual_name()?;
                let value = self.parse_literal()?;
                self.ontology
                    .add_axiom(Axiom::DataPropertyAssertion(p, ind, value));
            }
            "NegativeDataPropertyAssertion" => {
                let p = self.parse_data_property_name()?;
                let ind = self.parse_individual_name()?;
                let value = self.parse_literal()?;
                self.ontology
                    .add_axiom(Axiom::NegativeDataPropertyAssertion(p, ind, value));
            }
            "DataPropertyRange" => {
                let p = self.parse_data_property_name()?;
                let dr = self.parse_data_range(0)?;
                self.ontology.add_axiom(Axiom::DataPropertyRange(p, dr));
            }
            "DatatypeDefinition" => {
                let dt_iri = self.parse_datatype_iri_string()?;
                let dt = sroiq_syntax::datatype::Datatype::from_iri(&dt_iri);
                let dr = self.parse_data_range(0)?;
                self.ontology.add_axiom(Axiom::DatatypeDefinition(dt, dr));
            }
            "HasKey" => {
                // HasKey(C ( OPE* ) ( DPE* )) — uniqueness constraint.
                let class = self.parse_class_expression(0)?;
                self.expect_lparen()?;
                let roles = self.parse_role_list()?;
                self.expect_rparen()?;
                self.expect_lparen()?;
                let dprops = self.parse_data_property_list()?;
                self.expect_rparen()?;
                self.ontology.add_axiom(Axiom::HasKey(class, roles, dprops));
            }
            "DLSafeRule" => {
                let rule = self.parse_dl_safe_rule(line, col)?;
                self.ontology.add_axiom(Axiom::DlSafeRule(rule));
            }
            other => {
                return Err(err_at(line, col, format!("unsupported axiom `{other}`")));
            }
        }
        self.expect_rparen()?;
        Ok(())
    }

    fn parse_dl_safe_rule(
        &mut self,
        rule_line: usize,
        rule_col: usize,
    ) -> Result<DlSafeRule, ParseError> {
        let mut variables = BTreeMap::<String, u8>::new();
        let (body_name, line, col) = self.expect_ident()?;
        if body_name != "Body" {
            return Err(err_at(line, col, "DLSafeRule requires Body before Head"));
        }
        self.expect_lparen()?;
        let body = self.parse_dl_safe_atom_list(&mut variables)?;
        self.expect_rparen()?;

        let (head_name, line, col) = self.expect_ident()?;
        if head_name != "Head" {
            return Err(err_at(line, col, "DLSafeRule requires Head after Body"));
        }
        self.expect_lparen()?;
        let head = self.parse_dl_safe_atom_list(&mut variables)?;
        self.expect_rparen()?;

        if body.is_empty() || head.is_empty() {
            return Err(err_at(
                rule_line,
                rule_col,
                "DLSafeRule Body and Head must both be nonempty",
            ));
        }
        let body_vars: BTreeSet<_> = body.iter().flat_map(Atom::vars).collect();
        let head_vars: BTreeSet<_> = head.iter().flat_map(Atom::vars).collect();
        if !head_vars.is_subset(&body_vars) {
            return Err(err_at(
                rule_line,
                rule_col,
                "DLSafeRule head variables must occur in the body",
            ));
        }
        Ok(DlSafeRule {
            body,
            head,
            num_vars: u8::try_from(variables.len()).expect("rule variable bound checked"),
        })
    }

    fn parse_dl_safe_atom_list(
        &mut self,
        variables: &mut BTreeMap<String, u8>,
    ) -> Result<Vec<Atom>, ParseError> {
        let mut atoms = Vec::new();
        while !self.at_rparen()? {
            let (kind, line, col) = self.expect_ident()?;
            self.expect_lparen()?;
            let atom = match kind {
                "ClassAtom" => {
                    let c = self.parse_concept_name()?;
                    let x = self.parse_dl_safe_term(variables)?;
                    Atom::Concept {
                        c,
                        polarity: Polarity::Pos,
                        x,
                    }
                }
                "ObjectPropertyAtom" => {
                    let r = self.parse_role()?;
                    let x = self.parse_dl_safe_term(variables)?;
                    let y = self.parse_dl_safe_term(variables)?;
                    Atom::Role { r, x, y }
                }
                other => {
                    return Err(err_at(
                        line,
                        col,
                        format!(
                            "unsupported DLSafeRule atom `{other}`; only ClassAtom and ObjectPropertyAtom are supported"
                        ),
                    ));
                }
            };
            self.expect_rparen()?;
            atoms.push(atom);
        }
        Ok(atoms)
    }

    fn parse_dl_safe_term(
        &mut self,
        variables: &mut BTreeMap<String, u8>,
    ) -> Result<Term, ParseError> {
        if self.eat_ident("Variable")? {
            self.expect_lparen()?;
            let (text, line, col, is_full) = self.parse_iri_token()?;
            let iri = if is_full {
                text.to_owned()
            } else {
                self.resolve_prefixed(text, line, col)?
            };
            self.expect_rparen()?;
            let next = variables.len();
            let var = if let Some(&var) = variables.get(&iri) {
                var
            } else {
                if next >= MAX_DL_SAFE_RULE_VARS {
                    return Err(err_at(
                        line,
                        col,
                        format!(
                            "DLSafeRule exceeds the supported {MAX_DL_SAFE_RULE_VARS}-variable limit"
                        ),
                    ));
                }
                let var = u8::try_from(next).expect("rule variable bound checked");
                variables.insert(iri, var);
                var
            };
            Ok(Term::Var(var))
        } else {
            let individual = self.parse_individual_name()?;
            if !self.ontology.interner().is_named_individual(individual) {
                return Err(err_at(
                    0,
                    0,
                    "DLSafeRule constants must be named individuals",
                ));
            }
            Ok(Term::Ind(individual))
        }
    }

    fn parse_declaration(&mut self) -> Result<(), ParseError> {
        let (kind, line, col) = self.expect_ident()?;
        self.expect_lparen()?;
        let iri = match kind {
            "Class" => {
                let name = self.parse_concept_name()?;
                self.declaration_iris.as_ref().and_then(|_| {
                    self.ontology
                        .interner()
                        .resolve_concept(name)
                        .map(str::to_owned)
                })
            }
            "ObjectProperty" => {
                let name = self.parse_role_name()?;
                self.declaration_iris.as_ref().and_then(|_| {
                    self.ontology
                        .interner()
                        .resolve_role(name)
                        .map(str::to_owned)
                })
            }
            "NamedIndividual" => {
                let name = self.parse_individual_name()?;
                self.declaration_iris.as_ref().and_then(|_| {
                    self.ontology
                        .interner()
                        .resolve_individual(name)
                        .map(str::to_owned)
                })
            }
            "Datatype" | "DataProperty" | "AnnotationProperty" => {
                let (text, line, col, is_full) = self.parse_iri_token()?;
                if self.declaration_iris.is_some() {
                    Some(if is_full {
                        text.to_owned()
                    } else {
                        self.resolve_prefixed(text, line, col)?
                    })
                } else {
                    None
                }
            }
            other => {
                return Err(err_at(
                    line,
                    col,
                    format!("unsupported declaration kind `{other}`"),
                ));
            }
        };
        if let (Some(declarations), Some(iri)) = (&mut self.declaration_iris, iri) {
            declarations.push(iri);
        }
        self.expect_rparen()?;
        Ok(())
    }

    fn skip_inline_annotations(&mut self) -> Result<(), ParseError> {
        loop {
            let is_annotation = matches!(
                self.peek()?,
                Some(Token { kind: TokenKind::Ident(name), .. }) if *name == "Annotation"
            );
            if !is_annotation {
                return Ok(());
            }
            self.next()?;
            self.expect_lparen()?;
            self.skip_until_matching_rparen()?;
        }
    }

    /// Skip tokens until the *current outermost unmatched* `(` is
    /// closed — i.e., consume one matching `)`. Used by the
    /// "skip an axiom we don't materialise" path (annotations,
    /// data axioms) and as the per-axiom error-recovery sync.
    fn skip_until_matching_rparen(&mut self) -> Result<(), ParseError> {
        let target = self.paren_depth.saturating_sub(1);
        // Drain the one-token lookahead before handing off to the
        // byte-level scan, since `skip_to_depth` reads raw bytes
        // starting at `self.lexer.pos` and would otherwise miss
        // (or double-consume) whatever's already in `peeked`.
        if let Some(t) = self.peeked.take() {
            match t.kind {
                TokenKind::LParen => self.paren_depth += 1,
                TokenKind::RParen => self.paren_depth = self.paren_depth.saturating_sub(1),
                _ => {}
            }
            if self.paren_depth <= target {
                return Ok(());
            }
        }
        let new_depth = self.lexer.skip_to_depth(self.paren_depth, target)?;
        self.paren_depth = new_depth;
        Ok(())
    }

    // ---- class expressions ----

    fn check_expression_depth(&mut self, depth: usize, kind: &str) -> Result<(), ParseError> {
        if depth >= MAX_DEPTH {
            let (line, col) = match self.peek()? {
                Some(t) => (t.line, t.col),
                None => (0, 0),
            };
            return Err(err_at(
                line,
                col,
                format!("{kind} nesting exceeded MAX_DEPTH = {MAX_DEPTH}"),
            ));
        }
        Ok(())
    }

    fn parse_class_expression(&mut self, depth: usize) -> Result<Concept, ParseError> {
        self.check_expression_depth(depth, "class-expression")?;
        let next_token = match self.peek()?.copied() {
            Some(t) => t,
            None => return Err(err_at(0, 0, "EOF in class expression")),
        };
        match next_token.kind {
            TokenKind::Iri("http://www.w3.org/2002/07/owl#Thing") => {
                self.next()?;
                Ok(Concept::Top)
            }
            TokenKind::Iri("http://www.w3.org/2002/07/owl#Nothing") => {
                self.next()?;
                Ok(Concept::Bottom)
            }
            TokenKind::Iri(_) => Ok(Concept::Named(self.parse_concept_name()?)),
            TokenKind::Ident(name) => {
                if let Some(constructor_kind) = class_constructor(name) {
                    self.next()?;
                    self.expect_lparen()?;
                    let result = self.parse_constructor_body(constructor_kind, depth + 1)?;
                    self.expect_rparen()?;
                    Ok(result)
                } else if self.matches_owl_iri(name, "Thing") {
                    self.next()?;
                    Ok(Concept::Top)
                } else if self.matches_owl_iri(name, "Nothing") {
                    self.next()?;
                    Ok(Concept::Bottom)
                } else {
                    Ok(Concept::Named(self.parse_concept_name()?))
                }
            }
            _ => Err(err_at(
                next_token.line,
                next_token.col,
                format!("expected class expression, got {:?}", next_token.kind),
            )),
        }
    }

    fn require_min_operands(
        &mut self,
        constructor: &str,
        count: usize,
        minimum: usize,
    ) -> Result<(), ParseError> {
        if count >= minimum {
            return Ok(());
        }
        let (line, col) = self.peek()?.map_or((0, 0), |t| (t.line, t.col));
        Err(err_at(
            line,
            col,
            format!("{constructor} requires at least {minimum} operands, got {count}"),
        ))
    }

    fn parse_class_expression_list(&mut self, depth: usize) -> Result<Vec<Concept>, ParseError> {
        let mut out = Vec::new();
        while !self.at_rparen()? {
            out.push(self.parse_class_expression(depth)?);
        }
        Ok(out)
    }

    fn parse_constructor_body(
        &mut self,
        kind: ClassCtor,
        depth: usize,
    ) -> Result<Concept, ParseError> {
        match kind {
            ClassCtor::IntersectionOf => {
                let parts = self.parse_class_expression_list(depth)?;
                self.require_min_operands("ObjectIntersectionOf", parts.len(), 2)?;
                Ok(Concept::And(parts))
            }
            ClassCtor::UnionOf => {
                let parts = self.parse_class_expression_list(depth)?;
                self.require_min_operands("ObjectUnionOf", parts.len(), 2)?;
                Ok(Concept::Or(parts))
            }
            ClassCtor::ComplementOf => {
                let inner = self.parse_class_expression(depth)?;
                Ok(Concept::not(inner))
            }
            ClassCtor::SomeValuesFrom => {
                let r = self.parse_role()?;
                let c = self.parse_class_expression(depth)?;
                Ok(Concept::exists(r, c))
            }
            ClassCtor::AllValuesFrom => {
                let r = self.parse_role()?;
                let c = self.parse_class_expression(depth)?;
                Ok(Concept::forall(r, c))
            }
            ClassCtor::MinCardinality => {
                let n = self.expect_integer()?;
                let r = self.parse_role()?;
                let c = if self.at_rparen()? {
                    Concept::Top
                } else {
                    self.parse_class_expression(depth)?
                };
                Ok(Concept::at_least(n, r, c))
            }
            ClassCtor::MaxCardinality => {
                let n = self.expect_integer()?;
                let r = self.parse_role()?;
                let c = if self.at_rparen()? {
                    Concept::Top
                } else {
                    self.parse_class_expression(depth)?
                };
                Ok(Concept::at_most(n, r, c))
            }
            ClassCtor::ExactCardinality => {
                let n = self.expect_integer()?;
                let r = self.parse_role()?;
                let c = if self.at_rparen()? {
                    Concept::Top
                } else {
                    self.parse_class_expression(depth)?
                };
                Ok(Concept::exactly(n, r, c))
            }
            ClassCtor::HasSelf => {
                let r = self.parse_role()?;
                Ok(Concept::has_self(r))
            }
            ClassCtor::OneOf => {
                let mut inds = Vec::new();
                while !self.at_rparen()? {
                    let ind = self.parse_individual_name()?;
                    inds.push(Concept::Nominal(ind));
                }
                self.require_min_operands("ObjectOneOf", inds.len(), 1)?;
                Ok(Concept::Or(inds))
            }
            ClassCtor::HasValue => {
                // `ObjectHasValue(R, a)` ≡ `∃R.{a}` (some R-successor
                // equals individual a). Common shape in OWL ontologies
                // — e.g., `ObjectHasValue(:hasNationality :USA)`.
                let r = self.parse_role()?;
                let ind = self.parse_individual_name()?;
                Ok(Concept::exists(r, Concept::nominal(ind)))
            }
            ClassCtor::DataSomeValuesFrom => {
                // `DataSomeValuesFrom(P D)` ≡ ∃P.D — at least one literal
                // value satisfying D.
                let p = self.parse_data_property_name()?;
                let dr = self.parse_data_range(depth)?;
                Ok(Concept::data_exists(p, dr))
            }
            ClassCtor::DataAllValuesFrom => {
                let p = self.parse_data_property_name()?;
                let dr = self.parse_data_range(depth)?;
                Ok(Concept::data_forall(p, dr))
            }
            ClassCtor::DataHasValue => {
                let p = self.parse_data_property_name()?;
                let lit = self.parse_literal()?;
                Ok(Concept::data_has_value(p, lit))
            }
            ClassCtor::DataMinCardinality => {
                let n = self.expect_integer()?;
                let p = self.parse_data_property_name()?;
                let dr = if self.at_rparen()? {
                    sroiq_syntax::datatype::DataRange::Datatype(
                        sroiq_syntax::datatype::Datatype::RdfsLiteral,
                    )
                } else {
                    self.parse_data_range(depth)?
                };
                Ok(Concept::data_at_least(n, p, dr))
            }
            ClassCtor::DataMaxCardinality => {
                let n = self.expect_integer()?;
                let p = self.parse_data_property_name()?;
                let dr = if self.at_rparen()? {
                    sroiq_syntax::datatype::DataRange::Datatype(
                        sroiq_syntax::datatype::Datatype::RdfsLiteral,
                    )
                } else {
                    self.parse_data_range(depth)?
                };
                Ok(Concept::data_at_most(n, p, dr))
            }
            ClassCtor::DataExactCardinality => {
                let n = self.expect_integer()?;
                let p = self.parse_data_property_name()?;
                let dr = if self.at_rparen()? {
                    sroiq_syntax::datatype::DataRange::Datatype(
                        sroiq_syntax::datatype::Datatype::RdfsLiteral,
                    )
                } else {
                    self.parse_data_range(depth)?
                };
                // Exact ≡ ≥n ⊓ ≤n.
                Ok(Concept::data_exactly(n, p, dr))
            }
        }
    }

    fn expect_integer(&mut self) -> Result<u32, ParseError> {
        match self.next()? {
            Some(Token {
                kind: TokenKind::Integer(n),
                ..
            }) => Ok(n),
            Some(t) => Err(err_at(
                t.line,
                t.col,
                format!("expected integer, got {:?}", t.kind),
            )),
            None => Err(err_at(0, 0, "expected integer, got EOF")),
        }
    }

    // ---- role expressions ----

    fn parse_role(&mut self) -> Result<Role, ParseError> {
        let next_token = match self.peek()?.copied() {
            Some(t) => t,
            None => return Err(err_at(0, 0, "EOF in role")),
        };
        match next_token.kind {
            TokenKind::Iri(_) => {
                let r = self.parse_role_name()?;
                if self.ontology.interner().resolve_role(r)
                    == Some("http://www.w3.org/2002/07/owl#topObjectProperty")
                {
                    Ok(Role::Top)
                } else {
                    Ok(Role::Atomic(r))
                }
            }
            TokenKind::Ident(name) => {
                if name == "ObjectInverseOf" {
                    self.next()?;
                    self.expect_lparen()?;
                    let rn = self.parse_role_name()?;
                    let r = if self.ontology.interner().resolve_role(rn)
                        == Some("http://www.w3.org/2002/07/owl#topObjectProperty")
                    {
                        Role::Top
                    } else {
                        Role::Atomic(rn)
                    };
                    self.expect_rparen()?;
                    Ok(r.invert())
                } else if self.matches_owl_iri(name, "topObjectProperty") {
                    self.next()?;
                    Ok(Role::Top)
                } else {
                    Ok(Role::Atomic(self.parse_role_name()?))
                }
            }
            _ => Err(err_at(
                next_token.line,
                next_token.col,
                format!("expected role, got {:?}", next_token.kind),
            )),
        }
    }

    fn parse_role_list(&mut self) -> Result<Vec<Role>, ParseError> {
        let mut out = Vec::new();
        while !self.at_rparen()? {
            out.push(self.parse_role()?);
        }
        Ok(out)
    }

    fn parse_individual_list(&mut self) -> Result<Vec<IndividualName>, ParseError> {
        let mut out = Vec::new();
        while !self.at_rparen()? {
            out.push(self.parse_individual_name()?);
        }
        Ok(out)
    }

    fn parse_object_property_chain_or_role(&mut self) -> Result<SubRoleExpression, ParseError> {
        if let Some(Token {
            kind: TokenKind::Ident(name),
            ..
        }) = self.peek()?
            && *name == "ObjectPropertyChain"
        {
            self.next()?;
            self.expect_lparen()?;
            let mut roles = Vec::new();
            while !self.at_rparen()? {
                roles.push(self.parse_role()?);
            }
            self.require_min_operands("ObjectPropertyChain", roles.len(), 2)?;
            self.expect_rparen()?;
            return Ok(SubRoleExpression::Chain(roles));
        }
        Ok(SubRoleExpression::Role(self.parse_role()?))
    }

    fn matches_owl_iri(&self, name: &str, local: &str) -> bool {
        const OWL: &str = "http://www.w3.org/2002/07/owl#";
        let Some(colon) = name.find(':') else {
            return false;
        };
        let prefix = &name[..colon];
        let local_in_name = &name[colon + 1..];
        if local_in_name != local {
            return false;
        }
        matches!(self.prefixes.get(prefix), Some(base) if *base == OWL)
    }
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
enum ClassCtor {
    IntersectionOf,
    UnionOf,
    ComplementOf,
    SomeValuesFrom,
    AllValuesFrom,
    MinCardinality,
    MaxCardinality,
    ExactCardinality,
    HasSelf,
    OneOf,
    HasValue,
    // Data-property class expressions (Phase 10 follow-up).
    DataSomeValuesFrom,
    DataAllValuesFrom,
    DataMinCardinality,
    DataMaxCardinality,
    DataExactCardinality,
    DataHasValue,
}

fn class_constructor(name: &str) -> Option<ClassCtor> {
    Some(match name {
        "ObjectIntersectionOf" => ClassCtor::IntersectionOf,
        "ObjectUnionOf" => ClassCtor::UnionOf,
        "ObjectComplementOf" => ClassCtor::ComplementOf,
        "ObjectSomeValuesFrom" => ClassCtor::SomeValuesFrom,
        "ObjectAllValuesFrom" => ClassCtor::AllValuesFrom,
        "ObjectMinCardinality" => ClassCtor::MinCardinality,
        "ObjectMaxCardinality" => ClassCtor::MaxCardinality,
        "ObjectExactCardinality" => ClassCtor::ExactCardinality,
        "ObjectHasSelf" => ClassCtor::HasSelf,
        "ObjectOneOf" => ClassCtor::OneOf,
        "ObjectHasValue" => ClassCtor::HasValue,
        "DataSomeValuesFrom" => ClassCtor::DataSomeValuesFrom,
        "DataAllValuesFrom" => ClassCtor::DataAllValuesFrom,
        "DataMinCardinality" => ClassCtor::DataMinCardinality,
        "DataMaxCardinality" => ClassCtor::DataMaxCardinality,
        "DataExactCardinality" => ClassCtor::DataExactCardinality,
        "DataHasValue" => ClassCtor::DataHasValue,
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use sroiq_syntax::Axiom;

    #[test]
    fn parses_alc_toy_corpus_fixture() {
        let text = include_str!("../../../corpus/alc-toy/ontology.ofn");
        let o = parse(text).unwrap();
        assert_eq!(o.len(), 6);
        let n_assertions = o
            .axioms()
            .filter(|(_, a)| matches!(a, Axiom::ClassAssertion(_, _)))
            .count();
        assert_eq!(n_assertions, 2);
    }

    #[test]
    fn parses_existentials_toy_corpus_fixture() {
        let text = include_str!("../../../corpus/existentials-toy/ontology.ofn");
        let o = parse(text).unwrap();
        assert_eq!(o.len(), 5);
    }

    #[test]
    fn round_trip_existentials_toy_matches_constructor() {
        let text = include_str!("../../../corpus/existentials-toy/ontology.ofn");
        let parsed = parse(text).unwrap();
        let i = parsed.interner();
        let iri = |s: &str| format!("http://sroiq-corpus/existentials-toy#{s}");
        assert!(i.get_concept(&iri("Person")).is_some());
        assert!(i.get_concept(&iri("HasFriend")).is_some());
        assert!(i.get_role(&iri("hasFriend")).is_some());
        for ind in ["alice", "bob", "carol"] {
            assert!(i.get_individual(&iri(ind)).is_some(), "missing {ind}");
        }
    }

    #[test]
    fn rejects_unterminated_iri() {
        let text = "Ontology(<http://incomplete";
        let errs = parse(text).unwrap_err();
        assert!(
            errs.iter().any(|e| e.message.contains("unterminated")),
            "{errs:?}"
        );
    }

    #[test]
    fn parses_intersection_with_existential() {
        let text = "Prefix(:=<http://x.org/>)
Ontology(
SubClassOf(:A ObjectIntersectionOf(:B ObjectSomeValuesFrom(:R :C)))
)";
        let o = parse(text).unwrap();
        let (_, axiom) = o.axioms().next().unwrap();
        match axiom {
            Axiom::SubClassOf(_, rhs) => {
                assert!(matches!(rhs, Concept::And(parts) if parts.len() == 2));
            }
            other => panic!("expected SubClassOf, got {other:?}"),
        }
    }

    #[test]
    fn anonymous_individuals_reuse_labels_and_stay_disjoint_from_named_iris() {
        let text = "Prefix(:=<http://x.org/>)
Ontology(
ClassAssertion(:Person AnonymousIndividual(_:b0))
ObjectPropertyAssertion(:knows AnonymousIndividual(_:b0) AnonymousIndividual(_:b1))
Declaration(NamedIndividual(<b0>))
)";
        let o = parse(text).expect("anonymous OFN must parse");
        let axioms: Vec<_> = o.axioms().map(|(_, axiom)| axiom).collect();
        let first = match axioms[0] {
            Axiom::ClassAssertion(_, individual) => *individual,
            other => panic!("unexpected first axiom: {other:?}"),
        };
        let (subject, object) = match axioms[1] {
            Axiom::ObjectPropertyAssertion(_, subject, object) => (*subject, *object),
            other => panic!("unexpected second axiom: {other:?}"),
        };
        assert_eq!(first, subject);
        assert!(o.interner().is_anonymous_individual(first));
        assert!(o.interner().is_anonymous_individual(object));
        assert_ne!(first, object);
        let named = o
            .interner()
            .get_individual("b0")
            .expect("named declaration");
        assert_ne!(first, named);
        assert!(!o.interner().is_anonymous_individual(named));
    }

    #[test]
    fn rejects_anonymous_individual_without_node_id_prefix() {
        let text = "Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(ClassAssertion(owl:Thing AnonymousIndividual(b0)))";
        let errors = parse(text).expect_err("missing _: prefix must be rejected");
        assert!(
            errors
                .iter()
                .any(|error| error.message.contains("must start"))
        );
    }

    #[test]
    fn parses_disjoint_classes_axiom() {
        let text = "Prefix(:=<http://x.org/>)
Ontology(
DisjointClasses(:A :B :C)
)";
        let o = parse(text).unwrap();
        let (_, axiom) = o.axioms().next().unwrap();
        match axiom {
            Axiom::DisjointClasses(parts) => assert_eq!(parts.len(), 3),
            other => panic!("expected DisjointClasses, got {other:?}"),
        }
    }

    #[test]
    fn parses_role_chain_subobjectpropertyof() {
        let text = "Prefix(:=<http://x.org/>)
Ontology(
SubObjectPropertyOf(ObjectPropertyChain(:R1 :R2) :S)
)";
        let o = parse(text).unwrap();
        let (_, axiom) = o.axioms().next().unwrap();
        match axiom {
            Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(rs), _) => {
                assert_eq!(rs.len(), 2);
            }
            other => panic!("expected chain axiom, got {other:?}"),
        }
    }

    #[test]
    fn parses_inverse_role_in_existential() {
        let text = "Prefix(:=<http://x.org/>)
Ontology(
SubClassOf(:A ObjectSomeValuesFrom(ObjectInverseOf(:R) :B))
)";
        let o = parse(text).unwrap();
        let (_, axiom) = o.axioms().next().unwrap();
        match axiom {
            Axiom::SubClassOf(_, Concept::Exists(r, _)) => {
                assert!(matches!(r, Role::Inverse(_)));
            }
            other => panic!("expected SubClassOf with inverse role, got {other:?}"),
        }
    }

    #[test]
    fn parses_at_least_with_qualified_class() {
        let text = "Prefix(:=<http://x.org/>)
Ontology(
SubClassOf(:A ObjectMinCardinality(2 :R :B))
)";
        let o = parse(text).unwrap();
        let (_, axiom) = o.axioms().next().unwrap();
        match axiom {
            Axiom::SubClassOf(_, Concept::AtLeast(n, _, _)) => assert_eq!(*n, 2),
            other => panic!("expected ≥2 R B, got {other:?}"),
        }
    }

    #[test]
    fn parses_functional_data_property_axiom() {
        let text = "Prefix(:=<http://x.org/>)
Ontology(
FunctionalDataProperty(:age)
)";
        let o = parse(text).unwrap();
        let (_, axiom) = o.axioms().next().unwrap();
        match axiom {
            Axiom::FunctionalDataProperty(_) => {}
            other => panic!("expected FunctionalDataProperty, got {other:?}"),
        }
    }

    #[test]
    fn parses_sub_and_disjoint_data_properties() {
        let text = "Prefix(:=<http://x.org/>)
Ontology(
SubDataPropertyOf(:age :year)
DisjointDataProperties(:age :height)
EquivalentDataProperties(:age :years)
)";
        let o = parse(text).unwrap();
        let kinds: Vec<_> = o.axioms().map(|(_, a)| a.kind()).collect();
        assert!(kinds.contains(&"SubDataPropertyOf"));
        assert!(kinds.contains(&"DisjointDataProperties"));
        assert!(kinds.contains(&"EquivalentDataProperties"));
    }

    #[test]
    fn parses_data_property_range_with_bare_datatype() {
        let text = "Prefix(:=<http://x.org/>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
DataPropertyRange(:age xsd:integer)
)";
        let o = parse(text).unwrap();
        let (_, axiom) = o.axioms().next().unwrap();
        match axiom {
            Axiom::DataPropertyRange(_, dr) => {
                assert!(matches!(
                    dr,
                    sroiq_syntax::datatype::DataRange::Datatype(
                        sroiq_syntax::datatype::Datatype::Integer
                    )
                ));
            }
            other => panic!("expected DataPropertyRange, got {other:?}"),
        }
    }

    #[test]
    fn parses_data_property_range_with_datatype_restriction() {
        let text = "Prefix(:=<http://x.org/>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
DataPropertyRange(:age DatatypeRestriction(xsd:integer xsd:minInclusive \"0\"^^xsd:integer xsd:maxInclusive \"150\"^^xsd:integer))
)";
        let o = parse(text).unwrap();
        let (_, axiom) = o.axioms().next().unwrap();
        match axiom {
            Axiom::DataPropertyRange(_, dr) => match dr {
                sroiq_syntax::datatype::DataRange::Restriction { base, facets } => {
                    assert!(matches!(base, sroiq_syntax::datatype::Datatype::Integer));
                    assert_eq!(facets.len(), 2);
                }
                other => panic!("expected Restriction, got {other:?}"),
            },
            other => panic!("expected DataPropertyRange, got {other:?}"),
        }
    }

    #[test]
    fn parses_data_one_of_data_range() {
        let text = "Prefix(:=<http://x.org/>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
DataPropertyRange(:status DataOneOf(\"active\"^^xsd:string \"inactive\"^^xsd:string))
)";
        let o = parse(text).unwrap();
        let (_, axiom) = o.axioms().next().unwrap();
        match axiom {
            Axiom::DataPropertyRange(_, sroiq_syntax::datatype::DataRange::OneOf(lits)) => {
                assert_eq!(lits.len(), 2);
            }
            other => panic!("expected DataPropertyRange/OneOf, got {other:?}"),
        }
    }

    #[test]
    fn parses_datatype_definition() {
        let text = "Prefix(:=<http://x.org/>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
DatatypeDefinition(:AgeRange DatatypeRestriction(xsd:integer xsd:minInclusive \"0\"^^xsd:integer))
)";
        let o = parse(text).unwrap();
        let (_, axiom) = o.axioms().next().unwrap();
        match axiom {
            Axiom::DatatypeDefinition(dt, _) => match dt {
                sroiq_syntax::datatype::Datatype::Custom(iri) => {
                    assert_eq!(iri, "http://x.org/AgeRange");
                }
                other => panic!("expected Custom datatype, got {other:?}"),
            },
            other => panic!("expected DatatypeDefinition, got {other:?}"),
        }
    }

    #[test]
    fn parses_data_property_assertion_with_typed_literal() {
        let text = "Prefix(:=<http://x.org/>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
DataPropertyAssertion(:age :alice \"42\"^^xsd:integer)
)";
        let o = parse(text).unwrap();
        let (_, axiom) = o.axioms().next().unwrap();
        match axiom {
            Axiom::DataPropertyAssertion(_, _, lit) => {
                assert_eq!(lit.lexical, "42");
                assert!(matches!(
                    lit.datatype,
                    sroiq_syntax::datatype::Datatype::Integer
                ));
            }
            other => panic!("expected DataPropertyAssertion, got {other:?}"),
        }
    }

    #[test]
    fn parses_data_property_assertion_with_full_iri_datatype() {
        let text = "Prefix(:=<http://x.org/>)
Ontology(
DataPropertyAssertion(:label :alice \"hello\"^^<http://www.w3.org/2001/XMLSchema#string>)
)";
        let o = parse(text).unwrap();
        let (_, axiom) = o.axioms().next().unwrap();
        match axiom {
            Axiom::DataPropertyAssertion(_, _, lit) => {
                assert_eq!(lit.lexical, "hello");
                assert!(matches!(
                    lit.datatype,
                    sroiq_syntax::datatype::Datatype::String
                ));
            }
            other => panic!("expected DataPropertyAssertion, got {other:?}"),
        }
    }

    #[test]
    fn parses_negative_data_property_assertion() {
        let text = "Prefix(:=<http://x.org/>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
NegativeDataPropertyAssertion(:age :alice \"99\"^^xsd:integer)
)";
        let o = parse(text).unwrap();
        let (_, axiom) = o.axioms().next().unwrap();
        match axiom {
            Axiom::NegativeDataPropertyAssertion(_, _, lit) => {
                assert_eq!(lit.lexical, "99");
            }
            other => panic!("expected NegativeDataPropertyAssertion, got {other:?}"),
        }
    }

    #[test]
    fn parses_plain_string_literal_defaults_to_xsd_string() {
        let text = "Prefix(:=<http://x.org/>)
Ontology(
DataPropertyAssertion(:label :alice \"plain\")
)";
        let o = parse(text).unwrap();
        let (_, axiom) = o.axioms().next().unwrap();
        match axiom {
            Axiom::DataPropertyAssertion(_, _, lit) => {
                assert_eq!(lit.lexical, "plain");
                assert!(matches!(
                    lit.datatype,
                    sroiq_syntax::datatype::Datatype::String
                ));
            }
            other => panic!("expected DataPropertyAssertion, got {other:?}"),
        }
    }

    #[test]
    fn parses_data_property_domain() {
        let text = "Prefix(:=<http://x.org/>)
Ontology(
DataPropertyDomain(:age :Person)
)";
        let o = parse(text).unwrap();
        let (_, axiom) = o.axioms().next().unwrap();
        match axiom {
            Axiom::DataPropertyDomain(_, _) => {}
            other => panic!("expected DataPropertyDomain, got {other:?}"),
        }
    }

    #[test]
    fn parses_object_has_value_as_exists_nominal() {
        // `ObjectHasValue(R, a)` ≡ `∃R.{a}`.
        let text = "Prefix(:=<http://x.org/>)
Ontology(
SubClassOf(:A ObjectHasValue(:R :alice))
)";
        let o = parse(text).unwrap();
        let (_, axiom) = o.axioms().next().unwrap();
        match axiom {
            Axiom::SubClassOf(_, Concept::Exists(_, inner)) => match inner.as_ref() {
                Concept::Nominal(_) => {} // OK
                other => panic!("expected nominal inner, got {other:?}"),
            },
            other => panic!("expected ∃R.{{alice}}, got {other:?}"),
        }
    }

    #[test]
    fn parses_owl_thing_and_nothing() {
        let text = "Prefix(:=<http://x.org/>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(
SubClassOf(:A owl:Thing)
SubClassOf(:B owl:Nothing)
)";
        let o = parse(text).unwrap();
        let mut axioms = o.axioms();
        match axioms.next().unwrap().1 {
            Axiom::SubClassOf(_, Concept::Top) => {}
            other => panic!("expected ⊤, got {other:?}"),
        }
        match axioms.next().unwrap().1 {
            Axiom::SubClassOf(_, Concept::Bottom) => {}
            other => panic!("expected ⊥, got {other:?}"),
        }
    }

    #[test]
    fn builtin_classes_have_identical_meaning_under_every_iri_spelling() {
        for source in [
            "Ontology(SubClassOf(<http://www.w3.org/2002/07/owl#Thing> <http://www.w3.org/2002/07/owl#Nothing>))",
            "Prefix(owl:=<http://www.w3.org/2002/07/owl#>) Ontology(SubClassOf(owl:Thing owl:Nothing))",
            "Prefix(vocab:=<http://www.w3.org/2002/07/owl#>) Ontology(SubClassOf(vocab:Thing vocab:Nothing))",
            "Prefix(:=<http://www.w3.org/2002/07/owl#>) Ontology(SubClassOf(:Thing :Nothing))",
        ] {
            let ontology = parse(source).unwrap();
            assert_eq!(
                ontology.axioms().next().unwrap().1,
                &Axiom::SubClassOf(Concept::Top, Concept::Bottom),
                "{source}",
            );
            assert_eq!(ontology.interner().individual_count(), 0);
            assert_eq!(ontology.interner().concept_count(), 0);
        }
    }

    #[test]
    fn full_iri_builtin_classes_are_recognized_inside_restrictions() {
        let full = parse(
            "Ontology(SubClassOf(<http://www.w3.org/2002/07/owl#Thing> ObjectSomeValuesFrom(<http://example.com/r> <http://www.w3.org/2002/07/owl#Nothing>)))",
        )
        .unwrap();
        let prefixed = parse(
            "Prefix(v:=<http://www.w3.org/2002/07/owl#>) Ontology(SubClassOf(v:Thing ObjectSomeValuesFrom(<http://example.com/r> v:Nothing)))",
        )
        .unwrap();
        assert_eq!(full.axioms_slice(), prefixed.axioms_slice());
        assert!(matches!(
            full.axioms().next().unwrap().1,
            Axiom::SubClassOf(Concept::Top, Concept::Exists(_, filler))
                if **filler == Concept::Bottom
        ));
    }

    #[test]
    fn builtin_class_local_names_in_other_namespaces_remain_ordinary() {
        for source in [
            "Ontology(SubClassOf(<http://example.com/Thing> <http://example.com/Nothing>))",
            "Prefix(owl:=<http://example.com/>) Ontology(SubClassOf(owl:Thing owl:Nothing))",
        ] {
            let ontology = parse(source).unwrap();
            assert!(matches!(
                ontology.axioms().next().unwrap().1,
                Axiom::SubClassOf(Concept::Named(_), Concept::Named(_))
            ));
        }
    }

    #[test]
    fn skips_annotation_axiom_silently() {
        let text = "Prefix(:=<http://x.org/>)
Ontology(
SubClassOf(:A :B)
AnnotationAssertion(rdfs:label :A \"A\")
SubClassOf(:B :C)
)";
        let o = parse(text).unwrap();
        assert_eq!(o.len(), 2);
    }

    #[test]
    fn skips_inline_annotations_on_axioms() {
        let text = "Prefix(:=<http://x.org/>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Ontology(
SubClassOf(Annotation(rdfs:label \"a\") :A :B)
)";
        let o = parse(text).unwrap();
        assert_eq!(o.len(), 1);
    }

    #[test]
    fn comment_lines_are_stripped() {
        let text = "# this is a comment
Prefix(:=<http://x.org/>)
Ontology(
# axiom comment
SubClassOf(:A :B)
)";
        let o = parse(text).unwrap();
        assert_eq!(o.len(), 1);
    }

    // ----------------------------------------------- hardening tests

    #[test]
    fn rejects_prefix_redeclaration_with_different_iri() {
        let text = "Prefix(:=<http://a.org/>)
Prefix(:=<http://b.org/>)
Ontology()";
        let errs = parse(text).unwrap_err();
        assert!(
            errs.iter().any(|e| e.message.contains("redeclared")),
            "{errs:?}"
        );
    }

    #[test]
    fn accepts_identical_prefix_redeclaration() {
        // Idempotent re-declaration is harmless.
        let text = "Prefix(:=<http://a.org/>)
Prefix(:=<http://a.org/>)
Ontology()";
        assert!(parse(text).is_ok());
    }

    #[test]
    fn rejects_class_expression_too_deep() {
        // Build a deeply-nested ObjectIntersectionOf: depth >> MAX_DEPTH.
        let mut text = String::from("Prefix(:=<http://x.org/>)\nOntology(\nSubClassOf(:A ");
        for _ in 0..(MAX_DEPTH + 8) {
            text.push_str("ObjectIntersectionOf(:B ");
        }
        text.push_str(":B");
        for _ in 0..(MAX_DEPTH + 8) {
            text.push(')');
        }
        text.push_str(")\n)");
        let errs = parse(&text).unwrap_err();
        assert!(
            errs.iter().any(|e| e.message.contains("MAX_DEPTH")),
            "{errs:?}"
        );
    }

    #[test]
    fn deeply_nested_but_within_limit_succeeds() {
        // depth = MAX_DEPTH - 16 — well within the budget.
        let mut text = String::from("Prefix(:=<http://x.org/>)\nOntology(\nSubClassOf(:A ");
        let depth = MAX_DEPTH.saturating_sub(16);
        for _ in 0..depth {
            text.push_str("ObjectIntersectionOf(:B ");
        }
        text.push_str(":B");
        for _ in 0..depth {
            text.push(')');
        }
        text.push_str(")\n)");
        let o = parse(&text).expect("within MAX_DEPTH");
        assert_eq!(o.len(), 1);
    }

    #[test]
    fn prefixed_name_cache_dedupes_repeated_lookups() {
        // Repeated `:Topping` references should map to the same
        // ConceptName and trigger only one Interner allocation.
        let text = "Prefix(:=<http://x.org/>)
Ontology(
SubClassOf(:Topping :Food)
SubClassOf(:Topping :Edible)
SubClassOf(:Topping :Topping)
)";
        let o = parse(text).unwrap();
        // Three distinct concepts: Topping, Food, Edible.
        assert_eq!(o.interner().concept_count(), 3);
    }

    #[test]
    fn error_recovery_reports_multiple_errors_in_one_pass() {
        // Three failures across three axioms; the parser should
        // recover from each and surface all three. Plus three
        // valid axioms in between.
        let text = "Prefix(:=<http://x.org/>)
Ontology(
SubClassOf(:A :B)
SubClassOf(unknown:NoPrefix :B)
SubClassOf(:C :D)
WeirdAxiom(:Z :Y)
SubClassOf(:E :F)
SubClassOf(:G whoops:NoPrefix2)
)";
        let errs = parse(text).unwrap_err();
        // Exactly the three errors above.
        assert_eq!(errs.len(), 3, "expected 3 errors, got {errs:#?}");
        let messages: Vec<String> = errs.iter().map(|e| e.message.clone()).collect();
        assert!(
            messages
                .iter()
                .any(|m| m.contains("unknown prefix `unknown:`")),
            "{messages:?}"
        );
        assert!(
            messages
                .iter()
                .any(|m| m.contains("unsupported axiom `WeirdAxiom`")),
            "{messages:?}"
        );
        assert!(
            messages
                .iter()
                .any(|m| m.contains("unknown prefix `whoops:`")),
            "{messages:?}"
        );
    }

    #[test]
    fn error_recovery_preserves_axioms_outside_failures() {
        // Even with a broken axiom in the middle, the surrounding
        // SubClassOf axioms should populate the Ontology... but the
        // overall parse still fails (Err).
        let text = "Prefix(:=<http://x.org/>)
Ontology(
SubClassOf(:A :B)
WeirdAxiom(:Z :Y)
SubClassOf(:C :D)
)";
        let errs = parse(text).unwrap_err();
        assert_eq!(errs.len(), 1);
        // The two valid SubClassOf axioms aren't visible because
        // we returned Err — by design, a partial Ontology with
        // missing context is more dangerous than re-parsing once
        // the user fixes the input.
        assert!(errs[0].message.contains("WeirdAxiom"));
    }

    #[test]
    fn error_recovery_handles_consecutive_failures() {
        // Two adjacent broken axioms — recovery from the first
        // shouldn't swallow the second.
        let text = "Prefix(:=<http://x.org/>)
Ontology(
WeirdA(:X)
WeirdB(:Y)
)";
        let errs = parse(text).unwrap_err();
        assert_eq!(errs.len(), 2, "{errs:#?}");
    }

    #[test]
    fn error_recovery_survives_deeply_nested_failure() {
        // The inner ObjectIntersectionOf has an unknown prefix.
        // Recovery should still close every paren and continue.
        let text = "Prefix(:=<http://x.org/>)
Ontology(
SubClassOf(:A ObjectIntersectionOf(:B ObjectSomeValuesFrom(:R bad:NoPrefix)))
SubClassOf(:C :D)
)";
        let errs = parse(text).unwrap_err();
        assert_eq!(errs.len(), 1);
        assert!(errs[0].message.contains("unknown prefix `bad:`"));
    }

    #[test]
    fn import_directive_recorded_on_ontology() {
        let text = "Prefix(:=<http://x.org/>)
Ontology(
Import(<http://x.org/codes.owl>)
SubClassOf(:A :B)
)";
        let o = parse(text).unwrap();
        assert_eq!(o.imports(), &["http://x.org/codes.owl".to_string()]);
        assert_eq!(o.len(), 1, "non-import axioms still parsed");
    }

    #[test]
    fn import_directive_dedupes() {
        let text = "Prefix(:=<http://x.org/>)
Ontology(
Import(<http://x.org/a.owl>)
Import(<http://x.org/a.owl>)
SubClassOf(:A :B)
)";
        let o = parse(text).unwrap();
        assert_eq!(o.imports().len(), 1);
    }

    #[test]
    fn has_key_parses_object_and_data_property_lists() {
        // OWL 2 OFN: `HasKey(C ( OPE* ) ( DPE* ))`.
        let text = "Prefix(:=<http://x.org/>)
Ontology(
Declaration(DataProperty(:ssn))
HasKey(:Person ( :hasPassport :hasNationalId ) ( :ssn ))
)";
        let o = parse(text).unwrap();
        let axioms: Vec<&Axiom> = o.axioms().map(|(_, a)| a).collect();
        let key = axioms
            .iter()
            .find_map(|a| match a {
                Axiom::HasKey(c, r, p) => Some((c, r, p)),
                _ => None,
            })
            .expect("HasKey axiom");
        let (_, roles, dprops) = key;
        assert_eq!(roles.len(), 2);
        assert_eq!(dprops.len(), 1);
    }

    #[test]
    fn has_key_with_no_object_or_data_properties() {
        // Trivial / boundary: empty sub-lists allowed in OWL 2.
        let text = "Prefix(:=<http://x.org/>)
Ontology(
HasKey(:Person ( ) ( ))
)";
        let o = parse(text).unwrap();
        let has = o
            .axioms()
            .any(|(_, a)| matches!(a, Axiom::HasKey(_, r, p) if r.is_empty() && p.is_empty()));
        assert!(has);
    }

    #[test]
    fn lex_does_not_overrun_on_string_with_escaped_close_quote() {
        let text = "Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Ontology(
AnnotationAssertion(rdfs:label rdfs:label \"escaped quote: \\\" still inside\")
)";
        // Should parse without error; the AnnotationAssertion is
        // skipped, so the resulting Ontology is empty of axioms.
        let o = parse(text).unwrap();
        assert_eq!(o.len(), 0);
    }
}

#[cfg(test)]
mod dl_safe_rule_tests {
    use super::*;

    #[test]
    fn parses_positive_range_restricted_rule_with_conjunctive_head() {
        let ontology = parse(
            "Prefix(:=<urn:test:>) Ontology(\n\
             DLSafeRule(Body(ClassAtom(:A Variable(:x)) ObjectPropertyAtom(:r Variable(:x) Variable(:y)))\n\
             Head(ClassAtom(:B Variable(:y)) ObjectPropertyAtom(:s Variable(:x) Variable(:y))))\n\
             )",
        )
        .unwrap();
        let (_, Axiom::DlSafeRule(rule)) = ontology.axioms().next().unwrap() else {
            panic!("expected DL-safe rule");
        };
        assert_eq!(rule.num_vars, 2);
        assert_eq!(rule.body.len(), 2);
        assert_eq!(rule.head.len(), 2);
    }

    #[test]
    fn rejects_head_only_variables_and_unsupported_atoms() {
        for source in [
            "Prefix(:=<urn:test:>) Ontology(DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ClassAtom(:B Variable(:y)))))",
            "Prefix(:=<urn:test:>) Ontology(DLSafeRule(Body(DataPropertyAtom(:p Variable(:x) Variable(:y))) Head(ClassAtom(:B Variable(:x)))))",
        ] {
            assert!(parse(source).is_err(), "{source}");
        }
    }
}

#[cfg(test)]
mod document_boundary_tests {
    use super::*;

    #[test]
    fn lexical_chunks_contain_complete_axioms_without_layout_assumptions() {
        let axiom = r#" Annotation(:note "escaped \" ) #
ClassAssertion(:Fake :ghost)" ) ClassAssertion(ObjectIntersectionOf(:A
ObjectSomeValuesFrom(<urn:r(#)> :B)) :a) # ) discarded
"#;
        let text = format!(
            "Prefix(:=<urn:test:>) Ontology({}) # tail",
            axiom.repeat(6000)
        );
        let prelude = parse_prelude_capture(&text).unwrap();
        let chunks = split_axiom_chunks(&text, prelude.body_start, 4).unwrap();
        assert_eq!(chunks.len(), 4);
        let mut count = 0;
        for chunk in &chunks {
            let prefix = &text[..chunk.start];
            assert_eq!(
                chunk.line,
                prefix.bytes().filter(|&b| b == b'\n').count() + 1
            );
            assert_eq!(
                chunk.col,
                prefix.len() - prefix.rfind('\n').map_or(0, |p| p + 1) + 1
            );
            count += parse_chunk_body(&text[chunk.start..chunk.end], &prelude.prefixes)
                .unwrap()
                .len();
        }
        assert_eq!(count, 6000);
        for pair in chunks.windows(2) {
            assert_eq!(pair[0].end, pair[1].start);
        }
    }

    #[test]
    fn lookahead_preserves_empty_wrapper_and_invalid_first_tokens() {
        for text in ["Ontology()", "Ontology( # body\n )"] {
            let prelude = parse_prelude_capture(text).unwrap();
            let chunks = split_axiom_chunks(text, prelude.body_start, 4).unwrap();
            assert_eq!(chunks.len(), 1);
            assert!(
                parse_chunk_body(&text[chunks[0].start..chunks[0].end], &prelude.prefixes)
                    .unwrap()
                    .is_empty()
            );
        }
        for text in [
            "Ontology(\"bad\")",
            "Ontology(()",
            "Ontology(",
            "Ontology())",
        ] {
            let prelude = parse_prelude_capture(text).unwrap();
            assert!(
                split_axiom_chunks(text, prelude.body_start, 4).is_err(),
                "{text}"
            );
        }
    }

    #[test]
    fn chunk_parser_rejects_wrapper_or_discarded_tail() {
        for text in [")", ") ClassAssertion(:A :a)"] {
            assert!(parse_chunk_body(text, &FxMap::default()).is_err());
        }
    }

    #[test]
    fn declaration_capture_resolves_unused_names_without_changing_logical_content() {
        let text = "Prefix(n:=<urn:reserved:>) Ontology(
            Declaration(Datatype(n:1)) Declaration(DataProperty(n:2))
            Declaration(AnnotationProperty(<urn:reserved:3>))
            Declaration(Class(n:4)) Declaration(ObjectProperty(n:5))
            Declaration(NamedIndividual(n:6)) ClassAssertion(n:4 n:6))";
        let ordinary = parse(text).unwrap();
        let (captured, declarations) = parse_with_declarations(text).unwrap();
        assert_eq!(
            declarations,
            (1..=6)
                .map(|i| format!("urn:reserved:{i}"))
                .collect::<Vec<_>>()
        );
        assert_eq!(format!("{ordinary:?}"), format!("{captured:?}"));
        assert_eq!(captured.len(), 1);
        assert_eq!(captured.interner().data_property_count(), 0);
        assert!(parse_with_declarations("Ontology(Declaration(Datatype(missing:x)))").is_err());
    }
}
