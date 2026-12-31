//! The reader: source text to spanned [`Syntax`], under a [`SyntaxProfile`].

use crate::datum::{Datum, Num, Syntax};
use crate::intern::Interner;
use crate::profile::{Brackets, SyntaxProfile, UnitSyntax};
use crate::span::{FileId, Span};
use fixpt_hash::HashMap;

#[derive(Clone, Debug, PartialEq)]
pub struct ReadError {
    pub span: Span,
    pub message: String,
    /// The input simply stopped in the middle of a datum, rather than being
    /// wrong.
    ///
    /// The distinction is what lets an interactive reader tell "keep typing"
    /// from "that is a mistake" — and it has to come from the reader, because
    /// only the reader knows that the `)` inside `#| ) |#` or `|a(b|` is not a
    /// delimiter. A separate paren-counter in the REPL would have to duplicate
    /// every one of those rules, and would get them wrong.
    pub incomplete: bool,
}

impl ReadError {
    fn at(span: Span, message: impl Into<String>) -> ReadError {
        ReadError { span, message: message.into(), incomplete: false }
    }

    /// An error that more input could still fix.
    fn truncated(span: Span, message: impl Into<String>) -> ReadError {
        ReadError { span, message: message.into(), incomplete: true }
    }
}

/// Whether a piece of text is a whole form yet.
#[derive(Debug)]
pub enum FormStatus {
    /// Reads as zero or more complete data.
    Complete,
    /// Ran out in the middle of something; more input could complete it.
    Incomplete,
    /// Wrong in a way more input cannot fix.
    Invalid(ReadError),
}

/// Ask the real reader whether `text` is a complete form.
///
/// Used by the REPL to decide whether `Enter` submits or opens a new line. It
/// re-reads from the start each time, which is why no parser state has to be
/// kept between keystrokes: for a REPL-sized form that costs microseconds.
/// Symbols are interned into a scratch table so that probing half-typed input
/// leaves nothing behind.
pub fn form_status(text: &str, profile: SyntaxProfile) -> FormStatus {
    let mut interner = crate::Interner::new();
    match Reader::new(text, FileId(0), profile, &mut interner).read_all() {
        Ok(_) => FormStatus::Complete,
        Err(e) if e.incomplete => FormStatus::Incomplete,
        Err(e) => FormStatus::Invalid(e),
    }
}

impl std::fmt::Display for ReadError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}
impl std::error::Error for ReadError {}

pub type ReadResult<T> = Result<T, ReadError>;

/// Where a datum read is: its span, in bytes, as the Rust front ends place
/// it; and its characters, start and end, counted from the start of the
/// text read, as FX-26's reader places its `syn` (`docs/research/
/// heap-syntax.md`).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Place {
    pub span: Span,
    pub start: u32,
    pub end: u32,
}

/// What the reader builds, besides its [`Syntax`]: a node for each datum,
/// made as the datum is read, from its parts' nodes (`docs/research/
/// heap-syntax.md`: FX-26's `syn`, in the heap). An atom's datum is given
/// whole; a list's and a vector's, as their items' nodes.
pub trait Build {
    type Node: Clone;
    /// Whether the nodes want the characters' places ([`Place::start`]):
    /// a reader that builds none counts none.
    const CHARS: bool = true;
    fn atom(&mut self, interner: &mut Interner, at: Place, datum: &Datum) -> Self::Node;
    fn list(&mut self, interner: &mut Interner, at: Place, items: Vec<Self::Node>, tail: Option<Self::Node>) -> Self::Node;
    fn vector(&mut self, interner: &mut Interner, at: Place, items: Vec<Self::Node>) -> Self::Node;
}

/// The builder of the reader's own trees, [`Syntax`]: what [`Reader::new`]
/// reads.
pub struct SyntaxBuild;

impl Build for SyntaxBuild {
    type Node = Syntax;
    const CHARS: bool = false;
    fn atom(&mut self, _: &mut Interner, at: Place, datum: &Datum) -> Syntax {
        Syntax::new(at.span, datum.clone())
    }
    fn list(&mut self, _: &mut Interner, at: Place, items: Vec<Syntax>, tail: Option<Syntax>) -> Syntax {
        if items.is_empty() && tail.is_none() {
            return Syntax::new(at.span, Datum::Nil);
        }
        Syntax::new(at.span, Datum::List { items, tail: tail.map(Box::new) })
    }
    fn vector(&mut self, _: &mut Interner, at: Place, items: Vec<Syntax>) -> Syntax {
        Syntax::new(at.span, Datum::Vector(items))
    }
}

/// A datum read: the builder's node of it.
type Out<B> = <B as Build>::Node;

pub struct Reader<'a, B: Build = SyntaxBuild> {
    src: &'a str,
    pos: usize,
    file: FileId,
    profile: SyntaxProfile,
    interner: &'a mut Interner,
    labels: HashMap<u64, Out<B>>,
    builder: B,
    /// Each byte's character, where the text is not all ASCII (none where
    /// it is): made the first time a place is wanted ([`Build::CHARS`]).
    chars: Option<Vec<u32>>,
}

impl<'a> Reader<'a> {
    pub fn new(
        src: &'a str,
        file: FileId,
        profile: SyntaxProfile,
        interner: &'a mut Interner,
    ) -> Reader<'a> {
        Reader::with_builder(src, file, profile, interner, SyntaxBuild)
    }

    /// Read every datum in the source.
    pub fn read_all(&mut self) -> ReadResult<Vec<Syntax>> {
        self.read_all_built()
    }

    /// Read one datum, or `None` at end of input.
    pub fn read(&mut self) -> ReadResult<Option<Syntax>> {
        self.read_built()
    }
}

impl<'a, B: Build> Reader<'a, B> {
    /// A reader that builds `builder`'s nodes too ([`Reader::read_built`]).
    pub fn with_builder(src: &'a str, file: FileId, profile: SyntaxProfile, interner: &'a mut Interner, builder: B) -> Reader<'a, B> {
        Reader { src, pos: 0, file, profile, interner, labels: HashMap::default(), builder, chars: None }
    }

    /// The builder, given back.
    pub fn into_builder(self) -> B {
        self.builder
    }

    /// Read every datum in the source, each its node.
    pub fn read_all_built(&mut self) -> ReadResult<Vec<Out<B>>> {
        let mut out = Vec::new();
        while let Some(d) = self.read_built()? {
            out.push(d);
        }
        Ok(out)
    }

    /// How far the reader has consumed, in bytes.
    ///
    /// A port needs this: reading one datum from a buffered file has to know
    /// where the next one starts.
    pub fn position(&self) -> usize {
        self.pos
    }

    /// Start reading at `offset` rather than at the beginning.
    pub fn seek(&mut self, offset: usize) {
        self.pos = offset;
    }

    /// Read one datum, its node, or `None` at end of input.
    pub fn read_built(&mut self) -> ReadResult<Option<Out<B>>> {
        self.skip_atmosphere()?;
        if self.peek().is_none() {
            return Ok(None);
        }
        self.read_datum().map(Some)
    }

    // ------------------------------------------------------------------ nodes
    /// The character at byte `b`, counted from the text's start.
    fn char_of(&mut self, b: u32) -> u32 {
        if !B::CHARS {
            return b;
        }
        let src = self.src;
        let table = self.chars.get_or_insert_with(|| {
            if src.is_ascii() {
                return Vec::new();
            }
            let mut t = vec![0u32; src.len() + 1];
            let mut n = 0u32;
            for (i, c) in src.char_indices() {
                for k in 0..c.len_utf8() {
                    t[i + k] = n;
                }
                n += 1;
            }
            t[src.len()] = n;
            t
        });
        if table.is_empty() { b } else { table[b as usize] }
    }

    fn place(&mut self, span: Span) -> Place {
        let (start, end) = if B::CHARS { (self.char_of(span.start), self.char_of(span.end)) } else { (0, 0) };
        Place { span, start, end }
    }

    /// An atom, `datum`, at `span`.
    fn atom(&mut self, span: Span, datum: Datum) -> Out<B> {
        let at = self.place(span);
        self.builder.atom(self.interner, at, &datum)
    }

    /// A list of `items`, and `tail` if dotted, at `span`: `()` if neither.
    fn list(&mut self, span: Span, items: Vec<Out<B>>, tail: Option<Out<B>>) -> Out<B> {
        let at = self.place(span);
        self.builder.list(self.interner, at, items, tail)
    }

    /// A vector of `items`, at `span`.
    fn vector(&mut self, span: Span, items: Vec<Out<B>>) -> Out<B> {
        let at = self.place(span);
        self.builder.vector(self.interner, at, items)
    }

    // ------------------------------------------------------------- characters
    #[inline]
    fn peek(&self) -> Option<char> {
        self.src[self.pos..].chars().next()
    }
    #[inline]
    fn peek2(&self) -> Option<char> {
        let mut it = self.src[self.pos..].chars();
        it.next();
        it.next()
    }
    #[inline]
    fn bump(&mut self) -> Option<char> {
        let c = self.peek()?;
        self.pos += c.len_utf8();
        Some(c)
    }
    #[inline]
    fn span_from(&self, start: usize) -> Span {
        Span::new(self.file, start as u32, self.pos as u32)
    }
    #[inline]
    fn here(&self) -> Span {
        Span::new(self.file, self.pos as u32, self.pos as u32)
    }

    fn is_delimiter(&self, c: char) -> bool {
        match c {
            c if c.is_whitespace() => true,
            '(' | ')' | '"' | ';' | '\'' | '`' | ',' => true,
            '[' | ']' => self.profile.brackets != Brackets::SymbolChars,
            _ => false,
        }
    }

    // ------------------------------------------------------------- atmosphere
    fn skip_atmosphere(&mut self) -> ReadResult<()> {
        loop {
            match self.peek() {
                Some(c) if c.is_whitespace() => {
                    self.bump();
                }
                Some(';') => {
                    while let Some(c) = self.bump() {
                        if c == '\n' {
                            break;
                        }
                    }
                }
                Some('#') if self.profile.block_comments && self.peek2() == Some('|') => {
                    self.skip_block_comment()?;
                }
                Some('#') if self.profile.datum_comments && self.peek2() == Some(';') => {
                    self.pos += 2;
                    self.skip_atmosphere()?;
                    // Read and discard. Its side effects on datum labels are
                    // kept, matching R7RS's "the datum is read but ignored".
                    self.read_datum()?;
                }
                _ => return Ok(()),
            }
        }
    }

    fn skip_block_comment(&mut self) -> ReadResult<()> {
        let start = self.pos;
        self.pos += 2; // #|
        let mut depth = 1;
        while depth > 0 {
            match self.bump() {
                None => return Err(ReadError::truncated(self.span_from(start), "unterminated `#|` comment")),
                Some('|') if self.peek() == Some('#') => {
                    self.bump();
                    depth -= 1;
                }
                Some('#') if self.peek() == Some('|') => {
                    self.bump();
                    depth += 1;
                }
                _ => {}
            }
        }
        Ok(())
    }

    // ------------------------------------------------------------------ datum
    fn read_datum(&mut self) -> ReadResult<Out<B>> {
        self.skip_atmosphere()?;
        let start = self.pos;
        let c = match self.peek() {
            None => return Err(ReadError::truncated(self.here(), "unexpected end of input")),
            Some(c) => c,
        };
        match c {
            '(' => {
                self.bump();
                self.read_list(start, ')', None)
            }
            '[' => match self.profile.brackets {
                Brackets::Parens => {
                    self.bump();
                    self.read_list(start, ']', None)
                }
                // `[e d…]` is `(proj e d…)`: reconstructed from report §2.4.9.
                Brackets::ProjSugar => {
                    self.bump();
                    let proj = self.interner.intern("proj");
                    self.read_list(start, ']', Some(proj))
                }
                Brackets::SymbolChars => self.read_atom(),
                Brackets::Reserved => {
                    self.bump();
                    Err(ReadError::at(self.span_from(start), "`[` is reserved: it has no meaning yet"))
                }
            },
            ']' if self.profile.brackets == Brackets::Reserved => {
                self.bump();
                Err(ReadError::at(self.span_from(start), "`]` is reserved: it has no meaning yet"))
            }
            ')' | ']' => {
                self.bump();
                Err(ReadError::at(self.span_from(start), format!("unbalanced `{c}`")))
            }
            '"' => self.read_string(),
            '#' => self.read_hash(),
            '\'' if self.profile.quote_sugar => self.read_abbrev(start, "quote"),
            '`' if self.profile.quote_sugar => self.read_abbrev(start, "quasiquote"),
            ',' if self.profile.quote_sugar => {
                if self.peek2() == Some('@') {
                    self.bump();
                    self.read_abbrev(start, "unquote-splicing")
                } else {
                    self.read_abbrev(start, "unquote")
                }
            }
            _ => self.read_atom(),
        }
    }

    fn read_abbrev(&mut self, start: usize, name: &str) -> ReadResult<Out<B>> {
        self.bump();
        let sym = self.interner.intern(name);
        let inner = self.read_datum()?;
        let span = self.span_from(start);
        let head = self.atom(Span::new(self.file, start as u32, start as u32 + 1), Datum::Symbol(sym));
        Ok(self.list(span, vec![head, inner], None))
    }

    /// Read a list body up to `close`. `prefix`, when given, is prepended as
    /// the operator — that is what turns `[e d…]` into `(proj e d…)`.
    fn read_list(
        &mut self,
        start: usize,
        close: char,
        prefix: Option<crate::intern::Sym>,
    ) -> ReadResult<Out<B>> {
        let (items, tail) = self.read_list_parts(start, close, prefix)?;
        let span = self.span_from(start);
        Ok(self.list(span, items, tail))
    }

    /// A vector's items, read past its `#(` up to its `)`.
    fn read_items(&mut self, start: usize) -> ReadResult<Vec<Out<B>>> {
        match self.read_list_parts(start, ')', None)? {
            (items, None) => Ok(items),
            (_, Some(_)) => Err(ReadError::at(self.span_from(start), "a vector cannot be a dotted list")),
        }
    }

    /// [`Reader::read_list`]'s items, and its tail if dotted.
    #[allow(clippy::type_complexity)]
    fn read_list_parts(&mut self, start: usize, close: char, prefix: Option<crate::intern::Sym>) -> ReadResult<(Vec<Out<B>>, Option<Out<B>>)> {
        let mut items: Vec<Out<B>> = Vec::new();
        if let Some(p) = prefix {
            let head = self.atom(Span::new(self.file, start as u32, start as u32 + 1), Datum::Symbol(p));
            items.push(head);
        }
        let mut tail: Option<Out<B>> = None;
        loop {
            self.skip_atmosphere()?;
            match self.peek() {
                None => {
                    return Err(ReadError::truncated(
                        self.span_from(start),
                        format!("unterminated list, expected `{close}`"),
                    ));
                }
                Some(c) if c == close => {
                    self.bump();
                    break;
                }
                Some(']') if self.profile.brackets == Brackets::Reserved => {
                    let at = self.here();
                    self.bump();
                    return Err(ReadError::at(at, "`]` is reserved: it has no meaning yet"));
                }
                Some(c @ (')' | ']')) => {
                    let at = self.here();
                    self.bump();
                    return Err(ReadError::at(at, format!("expected `{close}` but found `{c}`")));
                }
                Some('.') if self.at_lone_dot() => {
                    if prefix.is_some() {
                        let at = self.here();
                        return Err(ReadError::at(at, "`.` is not allowed in `[…]` projection sugar"));
                    }
                    if items.is_empty() {
                        let at = self.here();
                        return Err(ReadError::at(at, "`.` must follow at least one element"));
                    }
                    let dot = self.here();
                    self.bump();
                    self.skip_atmosphere()?;
                    // Running out here is unfinished, not wrong: `(a .` can
                    // still become `(a . b)`.
                    if self.peek().is_none() {
                        return Err(ReadError::truncated(dot, "expected a datum after `.`"));
                    }
                    if self.peek() == Some(close) {
                        return Err(ReadError::at(dot, "expected a datum after `.`"));
                    }
                    tail = Some(self.read_datum()?);
                    self.skip_atmosphere()?;
                    match self.peek() {
                        Some(c) if c == close => {
                            self.bump();
                            break;
                        }
                        None => {
                            return Err(ReadError::truncated(
                                self.here(),
                                format!("expected `{close}` after the tail of a dotted list"),
                            ));
                        }
                        _ => {
                            return Err(ReadError::at(
                                self.here(),
                                format!("expected `{close}` after the tail of a dotted list"),
                            ));
                        }
                    }
                }
                _ => items.push(self.read_datum()?),
            }
        }
        Ok((items, tail))
    }

    /// A `.` that is the dotted-pair marker, rather than the start of `.5` or
    /// `...` or a symbol like `a.b`.
    fn at_lone_dot(&self) -> bool {
        debug_assert_eq!(self.peek(), Some('.'));
        let mut it = self.src[self.pos..].chars();
        it.next();
        match it.next() {
            None => true,
            Some(c) => self.is_delimiter(c),
        }
    }

    // ---------------------------------------------------------------- strings
    fn read_string(&mut self) -> ReadResult<Out<B>> {
        let start = self.pos;
        let s = self.read_string_text(start)?;
        let span = self.span_from(start);
        Ok(self.atom(span, Datum::Str(s)))
    }

    /// A string's text, `self` at its opening quote, the datum's own start
    /// `start` (a string's, or `#utf8"…"`'s).
    fn read_string_text(&mut self, start: usize) -> ReadResult<String> {
        let s = self.read_quoted(start, false)?;
        Ok(String::from_utf8(s).expect("characters encoded"))
    }

    /// `#u8"…"`'s bytes, `self` at its opening quote: a string's escapes,
    /// each character ASCII, one byte, and `\xHH;` any one byte.
    fn read_byte_text(&mut self, start: usize) -> ReadResult<Vec<u8>> {
        self.read_quoted(start, true)
    }

    /// Character `c`, read at `at`, onto `s`: its UTF-8, or, `bytes`,
    /// its one byte, which it must be ASCII to be.
    fn put_char(&self, s: &mut Vec<u8>, c: char, at: usize, bytes: bool) -> ReadResult<()> {
        if bytes && !c.is_ascii() {
            let span = Span::new(self.file, at as u32, (at + c.len_utf8()) as u32);
            return Err(ReadError::at(span, "a byte string's characters are ASCII: `\\xHH;` for another byte"));
        }
        s.extend_from_slice(c.encode_utf8(&mut [0; 4]).as_bytes());
        Ok(())
    }

    /// What is quoted, `self` at its opening quote, as a string reads it:
    /// its UTF-8, or, `bytes`, its bytes (`read_byte_text`).
    fn read_quoted(&mut self, start: usize, bytes: bool) -> ReadResult<Vec<u8>> {
        self.bump(); // opening quote
        let mut s = Vec::new();
        loop {
            let at = self.pos;
            match self.bump() {
                None => {
                    return Err(ReadError::truncated(self.span_from(start), "unterminated string"));
                }
                Some('"') => break,
                Some('\\') => match self.bump() {
                    None => {
                        return Err(ReadError::truncated(self.span_from(start), "unterminated string escape"));
                    }
                    Some('n') => s.push(b'\n'),
                    Some('t') => s.push(b'\t'),
                    Some('r') => s.push(b'\r'),
                    Some('a') => s.push(7),
                    Some('b') => s.push(8),
                    Some('0') => s.push(0),
                    Some('\\') => s.push(b'\\'),
                    Some('"') => s.push(b'"'),
                    Some('x') | Some('X') => {
                        let mut hex = String::new();
                        while let Some(c) = self.peek() {
                            if c == ';' {
                                self.bump();
                                break;
                            }
                            if !c.is_ascii_hexdigit() {
                                return Err(ReadError::at(self.here(), "expected `;` after `\\x` escape"));
                            }
                            hex.push(c);
                            self.bump();
                        }
                        let n = u32::from_str_radix(&hex, 16)
                            .map_err(|_| ReadError::at(self.span_from(start), "bad `\\x` escape"))?;
                        if bytes {
                            let b = u8::try_from(n)
                                .map_err(|_| ReadError::at(self.span_from(at), "a byte string's `\\x` escape is at most `FF`"))?;
                            s.push(b);
                        } else {
                            let c = char::from_u32(n).ok_or_else(|| {
                                ReadError::at(self.span_from(start), format!("{n:#x} is not a character"))
                            })?;
                            self.put_char(&mut s, c, at, false)?;
                        }
                    }
                    // `\<intraline ws><newline><intraline ws>` elides the break.
                    Some(c) if c == '\n' || c == ' ' || c == '\t' => {
                        let mut saw_newline = c == '\n';
                        while let Some(c) = self.peek() {
                            if c == '\n' && !saw_newline {
                                saw_newline = true;
                                self.bump();
                            } else if c == ' ' || c == '\t' {
                                self.bump();
                            } else {
                                break;
                            }
                        }
                        if !saw_newline {
                            s.push(c as u8);
                        }
                    }
                    Some(c) => self.put_char(&mut s, c, at + 1, bytes)?,
                },
                Some(c) => self.put_char(&mut s, c, at, bytes)?,
            }
        }
        Ok(s)
    }

    /// The character an escape inside `|…|` stands for, its `\\` read: a
    /// string's escapes, without its `\\` before a line break: `\\n`,
    /// `\\xHH;`, and `\\c` any other `c` itself (as the FX-26 reader's
    /// `atom-bar`).
    fn bar_escape(&mut self, start: usize) -> ReadResult<char> {
        let unterminated = |r: &Self| ReadError::truncated(r.span_from(start), "unterminated `|…|` symbol");
        let e = self.bump().ok_or_else(|| unterminated(self))?;
        Ok(match e {
            'n' => '\n',
            't' => '\t',
            'r' => '\r',
            'a' => '\u{7}',
            'b' => '\u{8}',
            '0' => '\0',
            'x' | 'X' => {
                let mut hex = String::new();
                loop {
                    match self.peek() {
                        Some(';') => break,
                        Some(c) if c.is_ascii_hexdigit() => hex.push(c),
                        Some(_) => return Err(ReadError::at(self.here(), "expected `;` after `\\x` escape")),
                        None => return Err(unterminated(self)),
                    }
                    self.bump();
                }
                self.bump();
                let n = u32::from_str_radix(&hex, 16).map_err(|_| ReadError::at(self.span_from(start), "bad `\\x` escape"))?;
                char::from_u32(n).ok_or_else(|| ReadError::at(self.span_from(start), format!("{n:#x} is not a character")))?
            }
            c => c,
        })
    }

    // ------------------------------------------------------------- `#` syntax
    fn read_hash(&mut self) -> ReadResult<Out<B>> {
        let start = self.pos;
        self.bump(); // '#'
        let c = self
            .peek()
            .ok_or_else(|| ReadError::truncated(self.span_from(start), "`#` at end of input"))?;
        match c {
            '(' => {
                self.bump();
                let items = self.read_items(start)?;
                let span = self.span_from(start);
                Ok(self.vector(span, items))
            }
            '\\' => self.read_char(start),
            't' | 'f' | 'T' | 'F' => self.read_boolean(start),
            'u' | 'U' => self.read_u(start),
            'L' | 'l' if self.profile.utf8_literals => self.read_tagged(start),
            'r' if self.profile.utf8_literals => self.read_raw(start),
            'b' | 'B' | 'o' | 'O' | 'd' | 'D' | 'x' | 'X' | 'e' | 'E' | 'i' | 'I' => {
                self.pos = start;
                self.read_atom()
            }
            '0'..='9' if self.profile.datum_labels => self.read_label(start),
            ':' if self.profile.keywords => {
                self.bump(); // ':'
                if self.peek().is_none_or(|c| self.is_delimiter(c)) {
                    return Err(ReadError::at(self.span_from(start), "`#:` names nothing: a keyword is `#:name`"));
                }
                let (_, name) = self.read_atom_datum()?;
                let Datum::Symbol(sym) = name else {
                    return Err(ReadError::at(self.span_from(start), "a keyword's name is a symbol's: `#:name`"));
                };
                let span = self.span_from(start);
                Ok(self.atom(span, Datum::Keyword(sym)))
            }
            '%' if self.profile.fx_module => {
                // `#%fx`, the standard bindings' module; `#%toplevel`, the
                // top level's, as it is where it is named; `#%toplevel:n`,
                // the top level's `n`, whatever binds `n` where it is
                // written; `#%fx::n`, `#%fx`'s `n`, a kernel's form at a
                // head (`TODO.md` §341): a name, never a number, written
                // plain.
                let word = self.take_while(|c, r| !r.is_delimiter(c));
                let internal = self.profile.internal_names;
                let plain = |n: &str| !n.is_empty() && !n.contains(['|', '\\']) && (internal || !n.starts_with(crate::profile::INTERNAL)) && parse_number(n, 10, None).is_none();
                let (top, fx) = (word.strip_prefix("%toplevel:"), word.strip_prefix("%fx::"));
                if word != "%fx" && word != "%toplevel" && !top.or(fx).is_some_and(plain) {
                    return Err(ReadError::at(self.span_from(start), format!("unknown `#` syntax: `#{word}`")));
                }
                // The name after the prefix held as a name is (`TODO.md` §366).
                let held = match (top, fx) {
                    _ if internal => format!("#{word}"),
                    (Some(n), _) => format!("#%toplevel:{}", crate::profile::ordinary_text(n)),
                    (_, Some(n)) => format!("#%fx::{}", crate::profile::ordinary_text(n)),
                    _ => format!("#{word}"),
                };
                let (span, sym) = (self.span_from(start), self.interner.intern(&held));
                Ok(self.atom(span, Datum::Symbol(sym)))
            }
            _ => {
                self.bump();
                Err(ReadError::at(self.span_from(start), format!("unknown `#` syntax: `#{c}`")))
            }
        }
    }

    /// `#Ltag"text"`, a tagged literal (FX-26's profile, Heist's
    /// `fixpt-tagged-literals.md`): read as `(literal:tag #utf8"text")`, a
    /// use of the name `literal:tag`, as `'x` is of `quote`. Its tag is
    /// letters, digits and `-`; its text a string's, escapes and all.
    fn read_tagged(&mut self, start: usize) -> ReadResult<Out<B>> {
        let word = self.take_while(|c, r| !r.is_delimiter(c));
        let tag = &word[1..];
        if tag.is_empty() || !tag.chars().all(|c| c.is_ascii_alphanumeric() || c == '-') {
            let message = format!("a tagged literal's tag is letters, digits and `-`, at least one: `#{word}`");
            return Err(ReadError::at(self.span_from(start), message));
        }
        if self.peek() != Some('"') {
            return Err(ReadError::at(self.here(), format!("expected `\"` after `#{word}`")));
        }
        let (head_span, text_start) = (self.span_from(start), self.pos);
        let text = self.read_string_text(text_start)?;
        let sym = self.interner.intern(&format!("literal:{tag}"));
        let head = self.atom(head_span, Datum::Symbol(sym));
        let text = self.atom(self.span_from(text_start), Datum::Utf8(text));
        Ok(self.list(self.span_from(start), vec![head, text], None))
    }

    /// FX-26's raw string, `#r"…"`, `#r#"…"#`, …, `self` at the `r`: its
    /// text exactly as written, no escape in it, up to the first `"` and as
    /// many `#` as it opened with (Rust's raw strings; the user's,
    /// 2026-12-02). A string, as `"…"` is.
    fn read_raw(&mut self, start: usize) -> ReadResult<Out<B>> {
        self.bump(); // `r`
        let text = self.read_raw_text(start, "#r")?;
        Ok(self.atom(self.span_from(start), Datum::Str(text)))
    }

    /// A raw string's text, `self` past its `#r` (or `#utf8r`, `what`), at
    /// its `#`s or its `"`.
    fn read_raw_text(&mut self, start: usize, what: &str) -> ReadResult<String> {
        let mut hashes = 0;
        while self.peek() == Some('#') {
            self.bump();
            hashes += 1;
        }
        if self.peek() != Some('"') {
            return Err(ReadError::at(self.here(), format!("expected `\"` after `{what}` and its `#`s")));
        }
        self.bump();
        let close = format!("\"{}", "#".repeat(hashes));
        let Some(k) = self.src[self.pos..].find(&close) else {
            self.pos = self.src.len();
            return Err(ReadError::truncated(self.span_from(start), format!("unterminated raw string: no `{close}`")));
        };
        let text = self.src[self.pos..self.pos + k].to_string();
        self.pos += k + close.len();
        Ok(text)
    }

    fn read_boolean(&mut self, start: usize) -> ReadResult<Out<B>> {
        let word = self.take_while(|c, r| !r.is_delimiter(c));
        let lower = word.to_ascii_lowercase();
        let value = match lower.as_str() {
            "t" | "true" => true,
            "f" | "false" => false,
            _ => {
                return Err(ReadError::at(
                    self.span_from(start),
                    format!("unknown `#` syntax: `#{word}`"),
                ));
            }
        };
        let span = self.span_from(start);
        if self.profile.booleans_are_symbols {
            // FX-87: `literal-bool?` tests membership in `(|#f| |#t|)`.
            let s = self.interner.intern(if value { "#t" } else { "#f" });
            Ok(self.atom(span, Datum::Symbol(s)))
        } else {
            Ok(self.atom(span, Datum::Bool(value)))
        }
    }

    fn read_u(&mut self, start: usize) -> ReadResult<Out<B>> {
        let lone_u = {
            let mut ahead = self.src[self.pos..].chars();
            ahead.next();
            ahead.next().is_none_or(|c| self.is_delimiter(c))
        };
        match self.profile.unit {
            UnitSyntax::Symbol => self.read_unit(start),
            UnitSyntax::UnitOrBytevector if lone_u => {
                self.bump(); // 'u'
                let span = self.span_from(start);
                Ok(self.atom(span, Datum::Unit))
            }
            UnitSyntax::Bytevector | UnitSyntax::UnitOrBytevector => self.read_bytevector(start),
        }
    }

    fn read_unit(&mut self, start: usize) -> ReadResult<Out<B>> {
        self.bump(); // 'u'
        let span = self.span_from(start);
        // The exact spelling matters: FX-91 needs `#U`, FX-87 `#u`.
        let s = self.interner.intern(self.profile.unit_name);
        Ok(self.atom(span, Datum::Symbol(s)))
    }

    fn read_bytevector(&mut self, start: usize) -> ReadResult<Out<B>> {
        let word = self.take_while(|c, _| matches!(c, 'u' | 'U' | 't' | 'f' | 'r') || c.is_ascii_digit());
        // `#utf8r"…"`, `#utf8r#"…"#`, …: UTF-8 text written raw, as `#r"…"`.
        if word == "utf8r" && self.profile.utf8_literals {
            let text = self.read_raw_text(start, "#utf8r")?;
            return Ok(self.atom(self.span_from(start), Datum::Utf8(text)));
        }
        // `#utf8"…"`, UTF-8 text: a string's escapes, of FX-26's profile.
        if word == "utf8" && self.profile.utf8_literals {
            if self.peek() != Some('"') {
                return Err(ReadError::at(self.here(), "expected `\"` after `#utf8`"));
            }
            let text = self.read_string_text(start)?;
            let span = self.span_from(start);
            return Ok(self.atom(span, Datum::Utf8(text)));
        }
        if !word.eq_ignore_ascii_case("u8") {
            return Err(ReadError::at(
                self.span_from(start),
                format!("unknown `#` syntax: `#{word}`"),
            ));
        }
        // `#u8"…"`, a bytevector written as text, of FX-26's profile.
        if self.peek() == Some('"') && self.profile.utf8_literals {
            let bytes = self.read_byte_text(start)?;
            let span = self.span_from(start);
            return Ok(self.atom(span, Datum::Bytevector(bytes)));
        }
        if self.peek() != Some('(') {
            let expected = if self.profile.utf8_literals { "expected `(` or `\"` after `#u8`" } else { "expected `(` after `#u8`" };
            return Err(ReadError::at(self.here(), expected));
        }
        self.bump();
        // Its bytes read as the reader's own trees, whatever this one builds.
        let inner = {
            let mut r = Reader::new(self.src, self.file, self.profile, self.interner);
            r.pos = self.pos;
            let inner = r.read_list(start, ')', None)?;
            self.pos = r.pos;
            inner
        };
        let items: Vec<Syntax> = match inner.datum {
            Datum::Nil => Vec::new(),
            Datum::List { items, tail: None } => items,
            _ => return Err(ReadError::at(inner.span, "a bytevector cannot be dotted")),
        };
        let mut bytes = Vec::with_capacity(items.len());
        for item in items {
            match item.as_i64() {
                Some(n) if (0..=255).contains(&n) => bytes.push(n as u8),
                _ => {
                    return Err(ReadError::at(
                        item.span,
                        "bytevector elements must be exact integers in 0..=255",
                    ));
                }
            }
        }
        let span = self.span_from(start);
        Ok(self.atom(span, Datum::Bytevector(bytes)))
    }

    fn read_label(&mut self, start: usize) -> ReadResult<Out<B>> {
        let digits = self.take_while(|c, _| c.is_ascii_digit());
        let n: u64 = digits
            .parse()
            .map_err(|_| ReadError::at(self.span_from(start), "datum label is too large"))?;
        match self.bump() {
            Some('=') => {
                let d = self.read_datum()?;
                self.labels.insert(n, d.clone());
                Ok(d)
            }
            Some('#') => self
                .labels
                .get(&n)
                .cloned()
                .ok_or_else(|| ReadError::at(self.span_from(start), format!("undefined datum label `#{n}#`"))),
            _ => Err(ReadError::at(self.span_from(start), "expected `=` or `#` after a datum label")),
        }
    }

    fn read_char(&mut self, start: usize) -> ReadResult<Out<B>> {
        self.bump(); // '\'
        let first = self
            .bump()
            .ok_or_else(|| ReadError::truncated(self.span_from(start), "`#\\` at end of input"))?;
        // A single character followed by a delimiter is that character, even
        // when it also starts a longer name (`#\s` is `s`, `#\space` is ` `).
        let rest = self.take_while(|c, r| !r.is_delimiter(c));
        let span = self.span_from(start);
        if rest.is_empty() {
            return Ok(self.atom(span, Datum::Char(first)));
        }
        let name: String = std::iter::once(first).chain(rest.chars()).collect();
        let lower = name.to_ascii_lowercase();
        let c = match lower.as_str() {
            "space" => ' ',
            "newline" | "linefeed" | "nl" => '\n',
            "tab" => '\t',
            "return" => '\r',
            "null" | "nul" => '\0',
            "alarm" => '\u{7}',
            "backspace" => '\u{8}',
            "delete" | "rubout" => '\u{7f}',
            "escape" | "altmode" | "esc" => '\u{1b}',
            _ if lower.starts_with('x') && lower.len() > 1 => {
                let n = u32::from_str_radix(&lower[1..], 16)
                    .map_err(|_| ReadError::at(span, format!("bad character name `#\\{name}`")))?;
                char::from_u32(n)
                    .ok_or_else(|| ReadError::at(span, format!("{n:#x} is not a character")))?
            }
            _ => return Err(ReadError::at(span, format!("unknown character name `#\\{name}`"))),
        };
        Ok(self.atom(span, Datum::Char(c)))
    }

    // ------------------------------------------------------------------ atoms
    fn take_while(&mut self, pred: impl Fn(char, &Self) -> bool) -> String {
        let mut s = String::new();
        while let Some(c) = self.peek() {
            if !pred(c, self) {
                break;
            }
            s.push(c);
            self.bump();
        }
        s
    }

    /// Read a symbol or a number. Which one it is can only be decided after the
    /// whole token is in hand: `+` is a symbol, `+1` is a number, `1+` is a
    /// symbol again.
    fn read_atom(&mut self) -> ReadResult<Out<B>> {
        let (span, datum) = self.read_atom_datum()?;
        Ok(self.atom(span, datum))
    }

    /// [`Reader::read_atom`]'s datum, and where it is, before it is built.
    /// Number `n`, written `text`: a datum, unless it is an exact ratio and
    /// the profile has none (FX-26's: `TODO.md` §320), a read error there.
    fn number(&self, span: Span, text: &str, n: Num) -> ReadResult<(Span, Datum)> {
        if !self.profile.ratios && matches!(n, Num::Ratio(..)) {
            return Err(ReadError::at(span, format!("`{text}` is an exact ratio: FX-26 has none")));
        }
        Ok((span, Datum::Number(n)))
    }

    fn read_atom_datum(&mut self) -> ReadResult<(Span, Datum)> {
        let start = self.pos;
        // The common atom, with no `|…|` and no `\c`: its text a slice of
        // the source, no string made (`TODO.md` §126: a string for each
        // atom was a fortieth of Rust's allocations loading kayak's
        // compiler). Read as the loop below reads it.
        let src: &'a str = self.src;
        let end = src[start..].find(|c: char| self.is_delimiter(c) || c == '|' || c == '\\').map_or(src.len(), |k| start + k);
        if end > start && !matches!(src[end..].chars().next(), Some('|' | '\\')) {
            self.pos = end;
            let (text, span) = (&src[start..end], self.span_from(start));
            if let Some(n) = parse_number(text, 10, None) {
                return self.number(span, text, n);
            }
            let s = if self.profile.case_fold { self.held_name(span, true, &text.to_lowercase())? } else { self.held_name(span, true, text)? };
            return Ok((span, Datum::Symbol(s)));
        }
        let mut text = String::new();
        // `escaped` records whether any part was written `|…|` or `\c`, which
        // suppresses case folding and forces a symbol interpretation.
        let mut escaped = false;
        loop {
            match self.peek() {
                None => break,
                Some('|') => {
                    escaped = true;
                    self.bump();
                    loop {
                        match self.bump() {
                            None => {
                                return Err(ReadError::truncated(
                                    self.span_from(start),
                                    "unterminated `|…|` symbol",
                                ));
                            }
                            Some('|') => break,
                            Some('\\') => text.push(self.bar_escape(start)?),
                            Some(c) => text.push(c),
                        }
                    }
                }
                Some('\\') => {
                    escaped = true;
                    self.bump();
                    if let Some(c) = self.bump() {
                        text.push(c);
                    }
                }
                Some(c) if self.is_delimiter(c) => break,
                Some(c) => {
                    text.push(c);
                    self.bump();
                }
            }
        }
        let span = self.span_from(start);
        if text.is_empty() && !escaped {
            let c = self.peek().unwrap_or('?');
            self.bump();
            return Err(ReadError::at(span, format!("unexpected `{c}`")));
        }
        if !escaped
            && let Some(n) = parse_number(&text, 10, None)
        {
            return self.number(span, &text, n);
        }
        let name = if self.profile.case_fold && !escaped { text.to_lowercase() } else { text };
        let lead_bare = !matches!(src[start..].chars().next(), Some('|' | '\\'));
        let s = self.held_name(span, lead_bare, &name)?;
        Ok((span, Datum::Symbol(s)))
    }

    /// The symbol of name `name`, read at `span`, its first character
    /// written bare if `lead_bare` (`TODO.md` §366,
    /// [`SyntaxProfile::internal_names`]): in the front end's own text, a
    /// name so written held as its text is; else as a program's name is
    /// held ([`ordinary_text`](crate::profile::ordinary_text)), and in a
    /// program's text a bare [`INTERNAL`](crate::profile::INTERNAL) first
    /// refused.
    fn held_name(&mut self, span: Span, lead_bare: bool, name: &str) -> ReadResult<crate::intern::Sym> {
        if lead_bare && self.profile.internal_names {
            return Ok(self.interner.intern(name));
        }
        if lead_bare && name.starts_with(crate::profile::INTERNAL) {
            let c = crate::profile::INTERNAL;
            return Err(ReadError::at(span, format!("`{c}` is kept for the front end's own names: a program's name starting with it is written `|{c}…|`")));
        }
        Ok(self.interner.intern(&crate::profile::ordinary_text(name)))
    }
}

// ------------------------------------------------------------------- numbers

/// Parse an R7RS number, or return `None` so the caller falls back to a symbol.
///
/// Prefixes (`#x`, `#e`, …) may appear in either order and are consumed here
/// rather than in the `#` dispatcher, because `#x-1f` is one token.
pub fn parse_number(text: &str, default_radix: u32, exact: Option<bool>) -> Option<Num> {
    let mut radix = default_radix;
    let mut exactness = exact;
    let mut rest = text;
    while let Some(stripped) = rest.strip_prefix('#') {
        let c = stripped.chars().next()?;
        match c.to_ascii_lowercase() {
            'b' => radix = 2,
            'o' => radix = 8,
            'd' => radix = 10,
            'x' => radix = 16,
            'e' => exactness = Some(true),
            'i' => exactness = Some(false),
            _ => return None,
        }
        rest = &stripped[c.len_utf8()..];
    }
    if rest.is_empty() {
        return None;
    }
    let n = parse_real(rest, radix)?;
    Some(match exactness {
        Some(false) => Num::Real(to_f64(&n)?),
        // Exactness coercion of an inexact literal needs the numeric tower;
        // the front end applies it, and `#e1.5` is rejected here for now.
        Some(true) if !n.is_exact() => return None,
        _ => n,
    })
}

fn parse_real(text: &str, radix: u32) -> Option<Num> {
    match text {
        "+inf.0" => return Some(Num::Real(f64::INFINITY)),
        "-inf.0" => return Some(Num::Real(f64::NEG_INFINITY)),
        "+nan.0" | "-nan.0" => return Some(Num::Real(f64::NAN)),
        _ => {}
    }
    if let Some((n, d)) = text.split_once('/') {
        let num = parse_integer(n, radix)?;
        let den = parse_integer(d, radix)?;
        return Some(Num::Ratio(Box::new(num), Box::new(den)));
    }
    if radix == 10 && text.contains(['.', 'e', 'E']) && !text.starts_with("...") {
        // Reject things like `1e` or `.` that `f64::from_str` would also
        // reject, and `1.2.3`, which it would not.
        if let Ok(x) = text.parse::<f64>() {
            return Some(Num::Real(x));
        }
        return None;
    }
    parse_integer(text, radix)
}

fn parse_integer(text: &str, radix: u32) -> Option<Num> {
    let (negative, digits) = match text.strip_prefix('-') {
        Some(d) => (true, d),
        None => (false, text.strip_prefix('+').unwrap_or(text)),
    };
    if digits.is_empty() || !digits.chars().all(|c| c.is_digit(radix)) {
        return None;
    }
    match i64::from_str_radix(text, radix) {
        Ok(n) => Some(Num::Int(n)),
        // Too wide for a machine word: hand the digits on rather than
        // truncating. The numeric layer builds the bignum.
        Err(_) => Some(Num::Big { negative, digits: digits.to_string(), radix }),
    }
}

fn to_f64(n: &Num) -> Option<f64> {
    Some(match n {
        Num::Int(i) => *i as f64,
        Num::Real(x) => *x,
        Num::Ratio(a, b) => to_f64(a)? / to_f64(b)?,
        Num::Big { negative, digits, radix } => {
            let mut acc = 0f64;
            for c in digits.chars() {
                acc = acc * (*radix as f64) + c.to_digit(*radix)? as f64;
            }
            if *negative { -acc } else { acc }
        }
    })
}

// --------------------------------------------------------------- tokenising

/// What a stretch of source is, for the purpose of showing it to someone.
///
/// Coarser than the reader's own distinctions, because it exists to be given a
/// colour rather than a meaning.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum TokenKind {
    Open,
    Close,
    /// `'`, `` ` ``, `,`, `,@`
    Quote,
    Str,
    Char,
    Number,
    Boolean,
    Symbol,
    /// `;…`, `#|…|#`, `#;`
    Comment,
    /// `#(`, `#u8(` and other dispatches that are not any of the above.
    Hash,
    Whitespace,
}

/// One token: a half-open byte range and what it is.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct Token {
    pub start: usize,
    pub end: usize,
    pub kind: TokenKind,
}

/// Scan `text` into tokens.
///
/// This lives in the reader, with the reader's own notion of what a delimiter
/// is, because getting that wrong is how the REPL used to truncate
/// `(define (f x) #| ) |# x)`. A highlighter that counted for itself would
/// repeat the mistake in a quieter form — colouring the wrong parenthesis
/// rather than submitting the wrong form.
///
/// Unlike [`Reader::read`], this never fails: unterminated anything simply runs
/// to the end of the input, which is the normal state of a line being typed.
pub fn tokens(text: &str, profile: SyntaxProfile) -> Vec<Token> {
    let bytes: Vec<(usize, char)> = text.char_indices().collect();
    let mut out = Vec::new();
    let mut i = 0usize;
    let at = |i: usize| bytes.get(i).map(|(_, c)| *c);
    let offset = |i: usize| bytes.get(i).map_or(text.len(), |(o, _)| *o);

    // How many characters after `#` at `i` open a raw string, `r` or
    // `utf8r`, before its `#`s or `"`.
    let raw_prefix = |i: usize| {
        ["r", "utf8r"].iter().map(|p| (p.len(), p)).find_map(|(n, p)| {
            ((1..=n).filter_map(|k| at(i + k)).eq(p.chars()) && matches!(at(i + 1 + n), Some('"' | '#'))).then_some(n)
        })
    };
    let bracket_is_paren = profile.brackets != Brackets::SymbolChars;
    let is_delim = |c: char| match c {
        c if c.is_whitespace() => true,
        '(' | ')' | '"' | ';' | '\'' | '`' | ',' => true,
        '[' | ']' => bracket_is_paren,
        _ => false,
    };

    while i < bytes.len() {
        let start = i;
        let c = at(i).expect("in range");
        let kind = match c {
            c if c.is_whitespace() => {
                while at(i).is_some_and(|c| c.is_whitespace()) {
                    i += 1;
                }
                TokenKind::Whitespace
            }
            ';' => {
                while at(i).is_some_and(|c| c != '\n') {
                    i += 1;
                }
                TokenKind::Comment
            }
            '#' if profile.block_comments && at(i + 1) == Some('|') => {
                // Nested, as the reader nests them.
                i += 2;
                let mut depth = 1usize;
                while depth > 0 && i < bytes.len() {
                    if at(i) == Some('#') && at(i + 1) == Some('|') {
                        depth += 1;
                        i += 2;
                    } else if at(i) == Some('|') && at(i + 1) == Some('#') {
                        depth -= 1;
                        i += 2;
                    } else {
                        i += 1;
                    }
                }
                TokenKind::Comment
            }
            '#' if profile.datum_comments && at(i + 1) == Some(';') => {
                i += 2;
                TokenKind::Comment
            }
            '"' => {
                i += 1;
                while let Some(c) = at(i) {
                    i += 1;
                    match c {
                        '\\' => i += 1,
                        '"' => break,
                        _ => {}
                    }
                }
                TokenKind::Str
            }
            // A raw string, `#r"…"`, `#r#"…"#`, or `#utf8r"…"`: no escape in it.
            '#' if profile.utf8_literals && let Some(n) = raw_prefix(i) => {
                i += 1 + n;
                let mut hashes = 0;
                while at(i) == Some('#') {
                    i += 1;
                    hashes += 1;
                }
                if at(i) == Some('"') {
                    i += 1;
                    while let Some(c) = at(i) {
                        i += 1;
                        if c == '"' && (0..hashes).all(|k| at(i + k) == Some('#')) {
                            i += hashes;
                            break;
                        }
                    }
                }
                TokenKind::Str
            }
            '#' if at(i + 1) == Some('\\') => {
                i += 2;
                // At least one character, then constituents.
                if at(i).is_some() {
                    i += 1;
                }
                while at(i).is_some_and(|c| !is_delim(c)) {
                    i += 1;
                }
                TokenKind::Char
            }
            '(' => {
                i += 1;
                TokenKind::Open
            }
            ')' => {
                i += 1;
                TokenKind::Close
            }
            '[' if bracket_is_paren => {
                i += 1;
                TokenKind::Open
            }
            ']' if bracket_is_paren => {
                i += 1;
                TokenKind::Close
            }
            '\'' | '`' => {
                i += 1;
                TokenKind::Quote
            }
            ',' => {
                i += 1;
                if at(i) == Some('@') {
                    i += 1;
                }
                TokenKind::Quote
            }
            '|' => {
                // `|a symbol|`, inside which a parenthesis is not a delimiter.
                i += 1;
                while let Some(c) = at(i) {
                    i += 1;
                    if c == '|' {
                        break;
                    } else if c == '\\' && at(i).is_some() {
                        i += 1;
                    }
                }
                TokenKind::Symbol
            }
            '#' => {
                i += 1;
                while at(i).is_some_and(|c| !is_delim(c)) {
                    i += 1;
                }
                let text = &text[offset(start)..offset(i)];
                if profile.booleans_are_symbols {
                    TokenKind::Symbol
                } else if matches!(text, "#t" | "#f" | "#true" | "#false") {
                    TokenKind::Boolean
                } else {
                    TokenKind::Hash
                }
            }
            _ => {
                while at(i).is_some_and(|c| !is_delim(c)) {
                    i += 1;
                }
                let word = &text[offset(start)..offset(i)];
                if parse_number(word, 10, None).is_some() {
                    TokenKind::Number
                } else {
                    TokenKind::Symbol
                }
            }
        };
        if i == start {
            // Never stall, whatever the input.
            i += 1;
        }
        out.push(Token { start: offset(start), end: offset(i), kind });
    }
    out
}

/// The token that closes or opens the one at `cursor`, if the text balances
/// there.
///
/// Only real delimiters count — a `)` inside a string, a comment or a
/// `|symbol|` is not one, which is precisely the knowledge a highlighter
/// cannot be trusted to reproduce for itself.
pub fn match_delimiter(toks: &[Token], cursor: usize) -> Option<(Token, Token)> {
    let here = toks.iter().position(|t| {
        matches!(t.kind, TokenKind::Open | TokenKind::Close) && t.start == cursor
    })?;
    let t = toks[here];
    match t.kind {
        TokenKind::Open => {
            let mut depth = 0i32;
            for u in &toks[here..] {
                match u.kind {
                    TokenKind::Open => depth += 1,
                    TokenKind::Close => {
                        depth -= 1;
                        if depth == 0 {
                            return Some((t, *u));
                        }
                    }
                    _ => {}
                }
            }
            None
        }
        TokenKind::Close => {
            let mut depth = 0i32;
            for u in toks[..=here].iter().rev() {
                match u.kind {
                    TokenKind::Close => depth += 1,
                    TokenKind::Open => {
                        depth -= 1;
                        if depth == 0 {
                            return Some((*u, t));
                        }
                    }
                    _ => {}
                }
            }
            None
        }
        _ => None,
    }
}
