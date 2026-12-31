//! `fixpt-read` — one reader, three lexical syntaxes.
//!
//! Scheme, FX-87 and FX-91 differ at the character level, not merely in their
//! special forms: case folding, whether `#t` is a boolean or a symbol, whether
//! `#u` exists at all and under what name, and whether `[…]` is a parenthesis,
//! a pair of symbol characters, or projection sugar. [`SyntaxProfile`] captures
//! exactly those differences, so the tokeniser, the list reader, the number
//! parser and the string parser are shared rather than triplicated.
//!
//! The reader yields Rust-side [`Syntax`] trees carrying [`Span`]s, and,
//! given a [`Build`], a node of the builder's for each datum as it reads it:
//! FX-26's front end builds its `syn` in the heap so (`docs/research/
//! heap-syntax.md`).

pub mod datum;
pub mod intern;
pub mod partial;
pub mod profile;
pub mod reader;
pub mod span;
pub mod writer;

pub use datum::{Datum, Num, Syntax};
pub use intern::{Interner, Sym};
pub use profile::{internal_text, ordinary_text, shown_name, Brackets, SyntaxProfile, UnitSyntax, ESCAPE, INTERNAL};
pub use reader::{Build, SyntaxBuild, Place, ReadError, ReadResult, Reader, form_status, FormStatus};
pub use span::{describe_source, expansion, expansion_placed_in, expansion_trace, note_source, record_expansion, Expansion, FileId, SourceMap, Span};
pub use reader::{match_delimiter, tokens, Token, TokenKind};
pub use writer::{display_syntax, escape_symbol, literal_tag, write_atom, write_syntax, write_syntax_mapped};

/// Read every datum in `text` under `profile`. The common entry point.
pub fn read_string(
    sources: &mut SourceMap,
    interner: &mut Interner,
    name: &str,
    text: &str,
    profile: SyntaxProfile,
) -> ReadResult<Vec<Syntax>> {
    let file = sources.add(name, text);
    Reader::new(text, file, profile, interner).read_all()
}
