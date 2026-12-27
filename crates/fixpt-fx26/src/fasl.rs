//! `.fasl` files: a module file checked and compiled once, and loaded after
//! without either (`docs/research/fasl.md`; the user's, 2026-10-28).
//!
//! A load of a file is one value, its hidden global's (`§shared:key`,
//! `TODO.md` §68). A `.fasl` beside the file keeps what a load needs of it:
//! the type the load is checked at, the files it loads itself, and the
//! value, a heap graph of its procedures and data. A load whose `.fasl` is
//! fresh is checked as `(the T §fasl-value)` after the loads of the files
//! the file loads, and its hidden global is
//! given the value read, linked to the session it is loaded into: each
//! global cell its code names found by name, as Larceny's `#^G` is
//! (`src/Asm/Shared/makefasl.sch`), and each value of a file it loads by
//! that load.
//!
//! The file: a line `#fasl(fixpt-fasl 3)`, a header of lines `word value`,
//! then `image N` and the image's `N` bytes (`fixpt_heap::image`). The
//! globals its value links to are named in the header (`global`), so that
//! the image can be spliced into the loader's heap with its links known
//! before (`Heap::splice_image`), none of it read first. Fresh is
//! by digest, not by date: the file's text and the stamps of the files it
//! loads, each the digest of its text and of its loads' stamps, so that a
//! change anywhere below makes it stale; and by the executable, the
//! architecture and the program's convention.

use fixpt_heap::layout::cellular::{CLOSURE_FREE0, CLOSURE_WORD, CODE_SOURCE, GLOBAL_FIELDS, GLOBAL_NAME, ROUTINE_DOCOL};
use fixpt_heap::{CodePart, Heap, ObjType, Value};
use fixpt_hash::HashMap;
use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};

/// A `.fasl`'s first line.
pub const MARK: &str = "#fasl(fixpt-fasl 3)";

/// Why a `.fasl` is not used: it is out of date, as a build expects (another
/// fixpt made it, its source or a load changed); or it is not as a build
/// left it (a load it makes cannot be made, its type does not read back),
/// which is a bug's, or a build's damage (the user's, 2026-11-18).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Staleness {
    Expected,
    Suspicious,
}

/// What a stale `.fasl` is answered: its file read from source, or its
/// load refused, saying why.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StaleAnswer {
    Source,
    Refuse,
}

impl StaleAnswer {
    /// A suspicious `.fasl`'s answer as the environment says it,
    /// `FIXPT_STALE_FASL=source`; else refused.
    pub fn from_env() -> StaleAnswer {
        match std::env::var("FIXPT_STALE_FASL").as_deref() {
            Ok("source") => StaleAnswer::Source,
            _ => StaleAnswer::Refuse,
        }
    }
}

/// What a `.fasl` says of itself before its image.
#[derive(Clone, Debug, PartialEq)]
pub struct Header {
    /// The executable that made it ([`build`]).
    pub build: u64,
    /// The architecture its code's stubs are for.
    pub arch: String,
    /// Whether it was compiled in the native convention.
    pub native: bool,
    /// Whether its procedures are kept as cellular words alone
    /// (`compile-file --cellular`), which a loader in the native convention
    /// compiles natively, not as native code.
    pub cellular: bool,
    /// What the file is to what reads it.
    pub kind: Kind,
    /// The file's text's digest ([`digest`]).
    pub source: u64,
    /// Its stamp ([`stamp`]).
    pub stamp: u64,
    /// The files it loads, in the order it first loads them.
    pub deps: Vec<Dep>,
    /// The type a load of it is checked at, each file it loads that the
    /// type names `§fasl-dep:i`, `i` its place in `deps`: a module file's.
    pub ty: String,
    /// Or, a maker's (a file of a `lambda` of the modules it is given), the
    /// expression its load is checked as (`Checker::fasl_made`), so named.
    pub made: String,
    /// A program's file's definitions kept, each a procedure's, the `i`th
    /// the image's value `i`.
    pub defs: Vec<Def>,
    /// The type abbreviations its types name, each with what it is and
    /// that type's digest (`Checker::fasl_use_digest`), compared first.
    pub aliases: Vec<(String, String, u64)>,
    /// A program's file's definitions' types, as one rep in its binary form
    /// (`reps.rs`'s `FASL_TYPES` its root, each [`Def::rep_at`] a place of
    /// it): what they share there once, as the text's abbreviations are.
    pub reps: Option<Vec<u8>>,
    /// Each abbreviation of `aliases` whose type is among `reps`' too, and
    /// its place: what a load gives that part, the abbreviation's own type
    /// where it reads (`session.rs`'s `run_program_def`).
    pub rep_aliases: Vec<(String, usize)>,
    /// The globals its image's value links to by name ([`Link::Global`]),
    /// the `i`th named by the image's placeholder `(0 . i)`; and the names
    /// of the keywords it holds ([`Link::Keyword`]), placeholders `(4 . i)`.
    pub globals: Vec<String>,
    /// A module file's members kept to be inlined where they are called,
    /// each `(define f T (lambda …))` (`fasl_inline.rs`, `TODO.md` §326).
    pub inlines: Vec<String>,
}

/// What a `.fasl`'s file is: a module file, a `load-input` file (its key
/// `input:`), or a program's, whose forms run where it is loaded (`,load`,
/// `fixpt run`).
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Kind {
    Module,
    Input,
    Program,
}

impl Kind {
    fn word(self) -> &'static str {
        match self {
            Kind::Module => "module",
            Kind::Input => "input",
            Kind::Program => "program",
        }
    }
}

/// A program's definition of a procedure kept in its `.fasl`: which of the
/// file's forms it is, the name it defines, its type, and each global its
/// code uses with the type it had (`Fx26Session::program_fasl_fresh`).
#[derive(Clone, Debug, PartialEq)]
pub struct Def {
    pub form: usize,
    /// Whether it is a binding of a `define-rec`, whose bindings are its
    /// form's `Def`s, in order.
    pub rec: bool,
    pub name: String,
    pub ty: String,
    /// The expression its declaration has the type by ([`fasl_value_at`]).
    pub init: String,
    /// Each global it uses: its name, its type then as text, and that
    /// type's digest (`Checker::fasl_use_digest`), compared first.
    pub uses: Vec<(String, String, u64)>,
    /// What its definition said as it was made, a line each (that the
    /// native compiler declined it, say), said again where it is loaded.
    pub said: Vec<String>,
    /// The type abbreviations its type names (`Header::aliases`).
    pub types: Vec<String>,
    /// Its type's place among [`Header::reps`]' (`docs/research/heap-types.md`,
    /// step 5): what a load enters, not `ty` read again; none where it names
    /// a variable.
    pub rep_at: Option<usize>,
    /// What its stamp is made of but the write counts of the globals its
    /// making reads (`session.rs`'s `stamp_of`): its form's text's digest
    /// and its type's, kept so that a load need not print either again.
    pub stamp_parts: Option<(u64, u64)>,
}

/// `bytes` in hex, two digits a byte.
fn hex_bytes(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// The bytes hex `s` is, two digits a byte; none if it is not.
fn bytes_of_hex(s: &str) -> Option<Vec<u8>> {
    (s.len() % 2 == 0).then_some(())?;
    (0..s.len() / 2).map(|i| u8::from_str_radix(s.get(2 * i..2 * i + 2)?, 16).ok()).collect()
}

/// A file a `.fasl`'s file loads: as its load wrote it, and the stamp it had.
#[derive(Clone, Debug, PartialEq)]
pub struct Dep {
    pub path: String,
    pub input: bool,
    pub stamp: u64,
}

/// A file loaded, as the checker keeps it by its hidden global
/// (`Checker::shared_files`): what its `.fasl` is made of, and, read from
/// one, the `.fasl` and the expression its load was checked as.
#[derive(Clone, Debug)]
pub struct SharedFile {
    /// Its key (`input:` before a `load-input`'s), as `§shared:key` names it.
    pub key: String,
    /// The file.
    pub path: PathBuf,
    pub input: bool,
    /// Its text's digest, and its stamp.
    pub source: u64,
    pub stamp: u64,
    /// The files it loads, in the order it first loads them: each path as
    /// its load wrote it, whether a `load-input`, and its hidden global.
    pub deps: Vec<(String, bool, fixpt_read::Sym)>,
    /// The type its load is checked at, once checked; and, read from
    /// source, the expression it is (for the members its `.fasl` keeps to
    /// be inlined, `fasl_inline.rs`).
    pub ty: Option<crate::ast::TyId>,
    pub exp: Option<crate::ast::ExpId>,
    /// The `.fasl` it was read from, and the expression its load was.
    pub fasl: Option<(PathBuf, String)>,
}

/// The name a type in a `.fasl` gives the hidden global of a load, by its
/// route: `§fasl-dep:i`, its `i`th load; `§fasl-dep:i.j…`, the `j`th load
/// of that, and so on (`TODO.md` §294), as the loader finds it whatever
/// read each.
fn route_name(route: &[usize]) -> String {
    let steps: Vec<String> = route.iter().map(|i| i.to_string()).collect();
    format!("§fasl-dep:{}", steps.join("."))
}

/// The `.fasl` beside the file at `source`.
pub fn path_for(source: &Path) -> PathBuf {
    source.with_extension("fasl")
}

/// The user's cache directory for Fixpt, where the front end's compiled
/// code is kept (`session::front_end_cache`), if there is one.
pub fn cache_dir() -> Option<PathBuf> {
    let home = std::env::var_os("HOME")?;
    let dir = match std::env::var_os("XDG_CACHE_HOME") {
        Some(d) => PathBuf::from(d),
        None if cfg!(target_os = "macos") => Path::new(&home).join("Library/Caches"),
        None => Path::new(&home).join(".cache"),
    };
    Some(dir.join("fixpt"))
}

/// The `.fasl` of the load of `path` (at `at`): beside the file; or, for a
/// module file built in (`fx26:name`), which has no directory, in the
/// cache directory, one directory for each executable and convention, as
/// the front end's cache is. None for one built in if there is no cache
/// (`FIXPT_NO_CACHE`).
pub fn path_for_load(at: &Path, path: &str, native: bool) -> Option<PathBuf> {
    let Some(name) = path.strip_prefix(crate::BUILT_IN_PREFIX).filter(|_| crate::built_in_module(path).is_some()) else {
        return Some(path_for(at));
    };
    if std::env::var_os("FIXPT_NO_CACHE").is_some() {
        return None;
    }
    let mut h = std::collections::hash_map::DefaultHasher::new();
    (std::env::current_exe().ok()?, native).hash(&mut h);
    Some(path_for(&cache_dir()?.join(format!("built-in-{:016x}", h.finish())).join(name)))
}

/// A digest of `text`.
pub fn digest(text: &str) -> u64 {
    let mut h = std::collections::hash_map::DefaultHasher::new();
    ("fixpt-fasl", text).hash(&mut h);
    h.finish()
}

/// A file's stamp: its text's digest and its loads' stamps, in order.
pub fn stamp(source: u64, deps: &[u64]) -> u64 {
    let mut h = std::collections::hash_map::DefaultHasher::new();
    (source, deps).hash(&mut h);
    h.finish()
}

/// This executable, by its size and time, as the front end's cache keys
/// it (`session::front_end_cache`): a `.fasl` another made is stale.
pub fn build() -> u64 {
    let mut h = std::collections::hash_map::DefaultHasher::new();
    if let Some(meta) = std::env::current_exe().ok().and_then(|e| std::fs::metadata(e).ok()) {
        (meta.len(), meta.modified().ok()).hash(&mut h);
    }
    h.finish()
}

impl Header {
    /// The file: this header, then `image`.
    pub fn file(&self, image: &[u8]) -> Vec<u8> {
        let mut out = format!("{MARK}\nbuild {:016x}\narch {}\nconv {}\ncode {}\nkind {}\nsource {:016x}\nstamp {:016x}\n",
            self.build, self.arch, if self.native { "native" } else { "cellular" }, if self.cellular { "cellular" } else { "native" }, self.kind.word(), self.source, self.stamp);
        for d in &self.deps {
            out.push_str(&format!("dep {} {:016x} {}\n", if d.input { "input" } else { "module" }, d.stamp, d.path));
        }
        if self.kind != Kind::Program {
            out.push_str(&format!("type {}\n", self.ty));
        }
        if !self.made.is_empty() {
            out.push_str(&format!("made {}\n", self.made));
        }
        for (n, t, digest) in &self.aliases {
            out.push_str(&format!("alias {n} {digest:016x} {t}\n"));
        }
        for g in &self.globals {
            out.push_str(&format!("global {g}\n"));
        }
        for i in &self.inlines {
            out.push_str(&format!("inline {i}\n"));
        }
        if let Some(r) = &self.reps {
            out.push_str(&format!("reps {}\n", hex_bytes(r)));
        }
        for (n, i) in &self.rep_aliases {
            out.push_str(&format!("repalias {i} {n}\n"));
        }
        for d in &self.defs {
            out.push_str(&format!("{} {} {} {}\ninit {}\n", if d.rec { "rec" } else { "def" }, d.form, d.name, d.ty, d.init));
            for (n, t, digest) in &d.uses {
                out.push_str(&format!("use {n} {digest:016x} {t}\n"));
            }
            for l in &d.said {
                out.push_str(&format!("said {l}\n"));
            }
            if !d.types.is_empty() {
                out.push_str(&format!("types {}\n", d.types.join(" ")));
            }
            if let Some(i) = d.rep_at {
                out.push_str(&format!("repof {i}\n"));
            }
            if let Some((text, ty)) = d.stamp_parts {
                out.push_str(&format!("stampof {text:016x} {ty:016x}\n"));
            }
        }
        out.push_str(&format!("image {}\n", image.len()));
        let mut bytes = out.into_bytes();
        bytes.extend_from_slice(image);
        bytes
    }

    /// The header of `.fasl` file `bytes`, and its image; or what is wrong.
    pub fn read(bytes: &[u8]) -> Result<(Header, &[u8]), String> {
        let mut rest = bytes;
        let mut line = || -> Result<&str, String> {
            let n = rest.iter().position(|b| *b == b'\n').ok_or("it ends in its header")?;
            let l = std::str::from_utf8(&rest[..n]).map_err(|_| "its header is not text")?;
            rest = &rest[n + 1..];
            Ok(l)
        };
        if line()? != MARK {
            return Err(format!("it does not begin `{MARK}`"));
        }
        let hex = |s: &str| u64::from_str_radix(s, 16).map_err(|_| format!("`{s}` is not a digest"));
        let mut h = Header { build: 0, arch: String::new(), native: false, cellular: false, kind: Kind::Module, source: 0, stamp: 0, deps: Vec::new(), ty: String::new(), made: String::new(), defs: Vec::new(), aliases: Vec::new(), reps: None, rep_aliases: Vec::new(), globals: Vec::new(), inlines: Vec::new() };
        loop {
            let l = line()?;
            let (word, value) = l.split_once(' ').ok_or_else(|| format!("a header line `{l}`"))?;
            match word {
                "build" => h.build = hex(value)?,
                "arch" => h.arch = value.to_string(),
                "conv" => h.native = value == "native",
                "code" => h.cellular = value == "cellular",
                "kind" => {
                    h.kind = match value {
                        "input" => Kind::Input,
                        "program" => Kind::Program,
                        _ => Kind::Module,
                    }
                }
                "source" => h.source = hex(value)?,
                "stamp" => h.stamp = hex(value)?,
                "dep" => {
                    let mut parts = value.splitn(3, ' ');
                    let (Some(kind), Some(st), Some(path)) = (parts.next(), parts.next(), parts.next()) else {
                        return Err(format!("a header line `{l}`"));
                    };
                    h.deps.push(Dep { path: path.to_string(), input: kind == "input", stamp: hex(st)? });
                }
                "type" => h.ty = value.to_string(),
                "made" => h.made = value.to_string(),
                "def" | "rec" => {
                    let mut parts = value.splitn(3, ' ');
                    let (Some(form), Some(name), Some(ty)) = (parts.next(), parts.next(), parts.next()) else {
                        return Err(format!("a header line `{l}`"));
                    };
                    let form = form.parse().map_err(|_| format!("a header line `{l}`"))?;
                    let rec = word == "rec";
                    h.defs.push(Def { form, rec, name: name.to_string(), ty: ty.to_string(), init: String::new(), uses: Vec::new(), said: Vec::new(), types: Vec::new(), rep_at: None, stamp_parts: None });
                }
                "types" => h.defs.last_mut().ok_or_else(|| format!("a header line `{l}` before any `def`"))?.types = value.split(' ').map(str::to_string).collect(),
                "said" => h.defs.last_mut().ok_or_else(|| format!("a header line `{l}` before any `def`"))?.said.push(value.to_string()),
                "init" => h.defs.last_mut().ok_or_else(|| format!("a header line `{l}` before any `def`"))?.init = value.to_string(),
                "repof" => h.defs.last_mut().ok_or_else(|| format!("a header line `{l}` before any `def`"))?.rep_at = Some(value.parse().map_err(|_| format!("a header line `{l}`"))?),
                "stampof" => {
                    let (a, b) = value.split_once(' ').ok_or_else(|| format!("a header line `{l}`"))?;
                    h.defs.last_mut().ok_or_else(|| format!("a header line `{l}` before any `def`"))?.stamp_parts = Some((hex(a)?, hex(b)?));
                }
                "repalias" => {
                    let (i, n) = value.split_once(' ').ok_or_else(|| format!("a header line `{l}`"))?;
                    h.rep_aliases.push((n.to_string(), i.parse().map_err(|_| format!("a header line `{l}`"))?));
                }
                "reps" => h.reps = Some(bytes_of_hex(value).ok_or_else(|| format!("a header line `{l}`"))?),
                "alias" => {
                    let bad = || format!("a header line `{l}`");
                    let (name, rest) = value.split_once(' ').ok_or_else(bad)?;
                    let (digest, ty) = rest.split_once(' ').ok_or_else(bad)?;
                    let digest = u64::from_str_radix(digest, 16).map_err(|_| bad())?;
                    h.aliases.push((name.to_string(), ty.to_string(), digest));
                }
                "global" => h.globals.push(value.to_string()),
                "inline" => h.inlines.push(value.to_string()),
                "use" => {
                    let bad = || format!("a header line `{l}`");
                    let (name, rest) = value.split_once(' ').ok_or_else(bad)?;
                    let (digest, ty) = rest.split_once(' ').ok_or_else(bad)?;
                    let digest = u64::from_str_radix(digest, 16).map_err(|_| bad())?;
                    h.defs.last_mut().ok_or_else(|| format!("a header line `{l}` before any `def`"))?.uses.push((name.to_string(), ty.to_string(), digest));
                }
                "image" => {
                    let n: usize = value.parse().map_err(|_| format!("a header line `{l}`"))?;
                    if rest.len() != n {
                        return Err(format!("its image is {} bytes, and it says {n}", rest.len()));
                    }
                    return Ok((h, rest));
                }
                _ => return Err(format!("a header line `{l}`")),
            }
        }
    }
}

/// What a `.fasl`'s value links to in the session that loads it, not kept
/// in it: a global's cell by its name (the standard environment's), or the
/// cell of the hidden global of the file's `i`th load; or that load's value;
/// or the heap's native adapter's code (`Heap::adapter_code`).
#[derive(Clone, Debug, PartialEq)]
pub enum Link {
    Global(String),
    DepCell(usize),
    DepValue(usize),
    Adapter,
    /// A keyword, by its name: this heap's of that name, interned, so that
    /// one made where the file was compiled is the loader's (`#:name`).
    Keyword(String),
    /// A part of the file's `i`th load's value, by its route there: field
    /// `j` of that module, then field `k` of that, … ([`dep_parts`]).
    DepPart(usize, Vec<usize>),
}

/// What `deps`' values hold, each part by its route there: a load's module
/// (a `product`), its fields, and theirs where a field is a module too, the
/// shortest route first. So that what a module includes or imports from a
/// load, a procedure, is the load's own, linked, not copied into its image
/// with all it reaches (TODO §304, Heist's should-work note, entry 22: a
/// two-line client of a 1,160-line file, `(hide (include (load-module
/// "sat.fx")))`, 909,039 bytes): a load is one value, and its parts are
/// one, `eq?` to themselves in every client. A module's fields are its
/// values in the order its type gives, the same wherever it is made, as
/// the code that selects from it has them.
fn dep_parts(heap: &Heap, deps: &[(String, Value)]) -> fixpt_hash::HashMap<u64, (usize, Vec<usize>)> {
    let product = const { fixpt_heap::layout::kind("product") };
    let is_product = |v: Value| v.is_bloblet() && heap.obj_type(v).is_none() && heap.bloblet_kind(v) == product;
    let mut parts = fixpt_hash::HashMap::default();
    let mut todo: std::collections::VecDeque<(usize, Vec<usize>, Value)> =
        deps.iter().enumerate().filter(|(_, (_, d))| is_product(*d)).map(|(i, (_, d))| (i, Vec::new(), *d)).collect();
    while let Some((i, route, m)) = todo.pop_front() {
        for (j, f) in heap.bloblet_values(m).into_iter().enumerate() {
            if !f.is_ref() || f.is_suffix_ref() || deps.iter().any(|(_, d)| d.raw() == f.raw()) || parts.contains_key(&f.raw()) {
                continue;
            }
            let mut at = route.clone();
            at.push(j);
            if is_product(f) {
                todo.push_back((i, at.clone(), f));
            }
            parts.insert(f.raw(), (i, at));
        }
    }
    parts
}

/// The part of `value` at `route` ([`Link::DepPart`]), if it has one.
pub fn part_at(heap: &Heap, value: Value, route: &[usize]) -> Option<Value> {
    route.iter().try_fold(value, |v, &j| heap.bloblet_value_checked(v, j))
}

/// A global's cell (`layout::cellular::GLOBAL_*`, `%fx26-make-global`): its
/// name, if `v` is one.
fn global_name(heap: &Heap, v: Value) -> Option<String> {
    if !v.is_bloblet() || heap.obj_type(v).is_some() || heap.bloblet_kind(v) != const { fixpt_heap::layout::kind("bloblet") } {
        return None;
    }
    let h = heap.bloblet_head(v);
    if h.fields != GLOBAL_FIELDS + 1 || h.bytes != 0 {
        return None;
    }
    let n = heap.bloblet_slot(v, GLOBAL_NAME);
    (n.is_bloblet() && heap.obj_type(n) == Some(ObjType::Symbol)).then(|| heap.symbol_name(n))
}

/// Value `value`, a load's, in `heap`, as a `.fasl`'s image: copied into a
/// heap of its own but for what it links to (`Link`): each global cell
/// (`deps`' hidden globals' by their place, `deps[i].0` its name), each of
/// `deps`' values (`deps[i].1`), and the heap's native adapter's code
/// (`adapter`), which every heap has one of. Native code is kept as it is,
/// as the front end's cache keeps it: what it names of the session is in
/// its code bloblets' fields (cells, constants, other code), linked or
/// copied as any other object's; its call-outs are in fields too, each the
/// call-out itself, encoded, the same in every machine. Each word's compiled
/// entry, its code, is let go, so that the loader's machine compiles it
/// again if it runs it. Or, `cellular`, cellular words alone
/// ([`cellular_image`]).
pub fn image(heap: &mut Heap, value: Value, deps: &[(String, Value)], adapter: Option<Value>, cellular: bool) -> Result<Image, String> {
    if cellular {
        return cellular_image(heap, value, deps, adapter);
    }
    let mut links: Vec<(Value, Link)> = Vec::new();
    let parts = dep_parts(heap, deps);
    let mut codes: Vec<Value> = Vec::new();
    let mut seen = fixpt_hash::HashSet::default();
    let mut todo = vec![value];
    while let Some(v) = todo.pop() {
        if !v.is_ref() {
            continue;
        }
        let v = if v.is_suffix_ref() { heap.suffix_ref_owner(v) } else { v };
        if !seen.insert(v.raw()) {
            continue;
        }
        if let Some((i, route)) = parts.get(&v.raw()) {
            links.push((v, Link::DepPart(*i, route.clone())));
            continue;
        }
        if let Some(c) = word_code(heap, v) {
            codes.push(c);
        }
        if Some(v) == adapter {
            links.push((v, Link::Adapter));
            continue;
        }
        if heap.is_keyword(v) {
            links.push((v, Link::Keyword(heap.symbol_name(heap.keyword_symbol(v)))));
            continue;
        }
        if let Some(name) = global_name(heap, v) {
            let link = match deps.iter().position(|(n, _)| *n == name) {
                Some(i) => Link::DepCell(i),
                None => Link::Global(name),
            };
            links.push((v, link));
            continue;
        }
        if let Some(i) = deps.iter().position(|(_, d)| d.raw() == v.raw()) {
            links.push((v, Link::DepValue(i)));
            continue;
        }
        if v.is_pair() {
            todo.extend([heap.car(v), heap.cdr(v)]);
            continue;
        }
        if heap.obj_type(v) == Some(ObjType::Symbol) {
            continue;
        }
        todo.extend(heap.bloblet_values(v));
    }
    let mut alone = Heap::new();
    let (mut given, placeholders, globals) = placeholders(&mut alone, &links);
    let_go_of_code(&mut given, &codes);
    let (copy, _) = alone.copy_graph_with(heap, value, |_| false, &given);
    let rest = alone.cons(placeholders, Value::NULL);
    let root = alone.cons(copy, rest);
    alone.push_root(root);
    Ok((fixpt_heap::image::dump_packed(&alone), globals))
}

/// A `.fasl`'s image, and the globals it names ([`Header::globals`]).
pub type Image = (Vec<u8>, Vec<String>);

/// In `alone`, a placeholder for each of `links` (`(kind . arg)`, [`read_links`]):
/// each by what it stands for, raw; their list; and the globals named,
/// each placeholder `(0 . i)` naming the `i`th.
fn placeholders(alone: &mut Heap, links: &[(Value, Link)]) -> (fixpt_hash::HashMap<u64, Value>, Value, Vec<String>) {
    let mut given = fixpt_hash::HashMap::default();
    let mut list = Value::NULL;
    let mut globals = Vec::new();
    for (v, link) in links.iter().rev() {
        let (kind, arg) = match link {
            Link::Global(name) => {
                globals.push(name.clone());
                (0, Value::fixnum(globals.len() as i64 - 1))
            }
            Link::DepCell(i) => (1, Value::fixnum(*i as i64)),
            Link::DepValue(i) => (2, Value::fixnum(*i as i64)),
            Link::Adapter => (3, Value::NULL),
            // Named among the globals' names, which the header carries.
            Link::Keyword(name) => {
                globals.push(name.clone());
                (4, Value::fixnum(globals.len() as i64 - 1))
            }
            // `(i j k …)`: the load, then the route.
            Link::DepPart(i, route) => {
                let r = route.iter().rev().fold(Value::NULL, |l, &j| alone.cons(Value::fixnum(j as i64), l));
                (5, alone.cons(Value::fixnum(*i as i64), r))
            }
        };
        let p = alone.cons(Value::fixnum(kind), arg);
        given.insert(v.raw(), p);
        list = alone.cons(p, list);
    }
    (given, list, globals)
}

/// What each placeholder of list `l` stands for ([`placeholders`]), by
/// `car` and `cdr` of the heap or the image it is in, its globals named
/// by `globals`.
pub fn read_links(l: Value, car: impl Fn(Value) -> Value, cdr: impl Fn(Value) -> Value, globals: &[String]) -> Result<Vec<(Value, Link)>, String> {
    let mut links = Vec::new();
    let mut l = l;
    while l.is_pair() {
        let p = car(l);
        if !p.is_pair() {
            return Err("its image's links are not pairs".into());
        }
        let (kind, arg) = (car(p), cdr(p));
        let link = match kind.as_fixnum() {
            0 => Link::Global(globals.get(arg.as_fixnum() as usize).ok_or("its image names a global its header does not")?.clone()),
            1 => Link::DepCell(arg.as_fixnum() as usize),
            2 => Link::DepValue(arg.as_fixnum() as usize),
            4 => Link::Keyword(globals.get(arg.as_fixnum() as usize).ok_or("its image names a keyword its header does not")?.clone()),
            5 => {
                if !arg.is_pair() {
                    return Err("its image's link to a load's part names no load".into());
                }
                let mut route = Vec::new();
                let mut r = cdr(arg);
                while r.is_pair() {
                    route.push(car(r).as_fixnum() as usize);
                    r = cdr(r);
                }
                Link::DepPart(car(arg).as_fixnum() as usize, route)
            }
            _ => Link::Adapter,
        };
        links.push((p, link));
        l = cdr(l);
    }
    Ok(links)
}

/// [`image`], of cellular words alone (`compile-file --cellular`): a
/// native closure is kept as the cellular one it was made from, which the code area runs in either convention
/// (`docs/research/code-stubs.md`): an adapter (`adapter`'s code) as the
/// closure it adapts; one compiled, as a cellular closure of its code's
/// word over the same values. Each word's compiled entry, its code, is let
/// go, so that the loader's machine compiles it again. Any other native code is refused: it calls by
/// numbers and addresses that are this process's.
fn cellular_image(heap: &mut Heap, value: Value, deps: &[(String, Value)], adapter: Option<Value>) -> Result<Image, String> {
    let closure_kind = const { fixpt_heap::layout::kind("native-closure") };
    let mut links: Vec<(Value, Link)> = Vec::new();
    // Each native closure, and what it is kept as: the closure an adapter
    // adapts, or a cellular closure to make of a word over values.
    let mut adapted: Vec<(Value, Value)> = Vec::new();
    let mut compiled: Vec<(Value, Value, Vec<Value>)> = Vec::new();
    let parts = dep_parts(heap, deps);
    let mut codes: Vec<Value> = Vec::new();
    let mut seen = fixpt_hash::HashSet::default();
    let mut todo = vec![value];
    while let Some(v) = todo.pop() {
        if !v.is_ref() {
            continue;
        }
        let v = if v.is_suffix_ref() { heap.suffix_ref_owner(v) } else { v };
        if !seen.insert(v.raw()) {
            continue;
        }
        if let Some((i, route)) = parts.get(&v.raw()) {
            links.push((v, Link::DepPart(*i, route.clone())));
            continue;
        }
        if let Some(c) = word_code(heap, v) {
            codes.push(c);
        }
        if heap.is_keyword(v) {
            links.push((v, Link::Keyword(heap.symbol_name(heap.keyword_symbol(v)))));
            continue;
        }
        if let Some(name) = global_name(heap, v) {
            let link = match deps.iter().position(|(n, _)| *n == name) {
                Some(i) => Link::DepCell(i),
                None => Link::Global(name),
            };
            links.push((v, link));
            continue;
        }
        if let Some(i) = deps.iter().position(|(_, d)| d.raw() == v.raw()) {
            links.push((v, Link::DepValue(i)));
            continue;
        }
        if v.is_pair() {
            todo.extend([heap.car(v), heap.cdr(v)]);
            continue;
        }
        if heap.obj_type(v) == Some(ObjType::Symbol) {
            continue;
        }
        // Native code: not gone into, its words being what is kept. If it
        // is reached but through a closure kept as a cellular one, the copy
        // refuses it.
        if heap.code_part(v) == Some(CodePart::Native) {
            continue;
        }
        if heap.obj_type(v).is_none() && heap.bloblet_kind(v) == closure_kind {
            let code = heap.bloblet_slot(v, CLOSURE_WORD);
            let free: Vec<Value> = heap.bloblet_fields_from(v, CLOSURE_FREE0);
            todo.extend(free.iter().copied());
            if Some(code) == adapter {
                adapted.push((v, free[0]));
                continue;
            }
            let word = heap.bloblet_slot(code, CODE_SOURCE);
            if !(word.is_bloblet() && heap.is_cellular_word(word)) {
                return Err("it holds a native procedure compiled from no cellular word".into());
            }
            todo.push(word);
            compiled.push((v, word, free));
            continue;
        }
        todo.extend(heap.bloblet_values(v));
    }
    let mut redirect: fixpt_hash::HashMap<u64, Value> = adapted.iter().map(|(c, f)| (c.raw(), *f)).collect();
    let cellular_kind = const { fixpt_heap::layout::kind("cellular-closure") };
    for (c, word, free) in &compiled {
        let k = heap.make_bloblet(cellular_kind, free.len() + 1, 0, true);
        heap.set_bloblet_slot(k, CLOSURE_WORD, *word);
        for (i, x) in free.iter().enumerate() {
            heap.set_bloblet_slot(k, CLOSURE_FREE0 + i, *x);
        }
        redirect.insert(c.raw(), k);
    }
    let mut alone = Heap::new();
    let (mut given, placeholders, globals) = placeholders(&mut alone, &links);
    let_go_of_code(&mut given, &codes);
    // Native code reached, but for the closures kept as cellular ones.
    let mut native = false;
    let (copy, made) = alone.copy_graph_redirected(heap, value, |_| false, &given, &redirect);
    for (k, c) in &made {
        if given.contains_key(k) {
            continue;
        }
        native |= c.is_bloblet() && alone.code_part(*c) == Some(CodePart::Native);
    }
    if native {
        return Err("it holds native code that is not a procedure's".into());
    }
    // The closures that were native, now cellular: for the loader to make
    // native again, and no other (one of `(conv cellular)` stays so).
    let mut natives = Value::NULL;
    for to in redirect.values() {
        if let Some(c) = made.get(&to.raw()) {
            natives = alone.cons(*c, natives);
        }
    }
    let rest = alone.cons(placeholders, natives);
    let root = alone.cons(copy, rest);
    alone.push_root(root);
    Ok((fixpt_heap::image::dump_packed(&alone), globals))
}

/// `value`, just copied in from a `.fasl` (so all of it new), with each of
/// its closures that was native where it was made (`natives`, raw) made the
/// native closure `compile` makes of it, wherever it is reached but in
/// words (whose literals stay as they are): what the program's convention
/// made of them. One `compile` declines stays cellular.
pub fn native_procedures(heap: &mut Heap, value: Value, compile: crate::session::NativeCompiler, natives: &fixpt_hash::HashSet<u64>) -> Value {
    let inside = |h: &Heap, v: Value| !(v.is_bloblet() && (h.is_cellular_word(v) || h.is_register_word(v) || h.code_part(v).is_some()));
    let mut made: HashMap<u64, Value> = HashMap::default();
    for &c in natives {
        if let Ok(n) = compile(heap, Value::from_raw(c)) {
            made.insert(c, n);
        }
    }
    if made.is_empty() {
        return value;
    }
    // Every reference to one made its native closure, the native closures'
    // own included (a group's calls of each other).
    let mut objects = Vec::new();
    let _ = walk(heap, value, |h, v| {
        objects.push(v);
        Ok(inside(h, v))
    });
    for n in made.values() {
        let _ = walk(heap, *n, |h, v| {
            objects.push(v);
            Ok(inside(h, v))
        });
    }
    for v in objects {
        if v.is_pair() {
            if let Some(n) = made.get(&heap.car(v).raw()) {
                heap.set_car(v, *n);
            }
            if let Some(n) = made.get(&heap.cdr(v).raw()) {
                heap.set_cdr(v, *n);
            }
        } else if inside(heap, v) && heap.obj_type(v) != Some(ObjType::Symbol) {
            for i in 0..heap.bloblet_len(v) {
                if let Some(n) = made.get(&heap.bloblet_value(v, i).raw()) {
                    heap.set_bloblet_value(v, i, *n);
                }
            }
        }
    }
    made.get(&value.raw()).copied().unwrap_or(value)
}

/// Word `v`'s compiled code, if `v` is a word (a register word too) that has
/// some (`Heap::word_code`).
fn word_code(heap: &Heap, v: Value) -> Option<Value> {
    (heap.is_cellular_word(v) || heap.is_register_word(v)).then(|| heap.word_code(v)).flatten()
}

/// Each word's compiled code, `codes`, given as 0 to a copy: the word's
/// entry let go, `docol` (0) for a stack word, which runs its cells again,
/// and 0 for a register word, which is compiled again.
fn let_go_of_code(given: &mut fixpt_hash::HashMap<u64, Value>, codes: &[Value]) {
    const { assert!(ROUTINE_DOCOL == 0) };
    for c in codes {
        given.insert(c.raw(), Value::fixnum(0));
    }
}

/// What `v` reaches, each object once, by `visit`, which says whether to go
/// into it (a pair's car and cdr; a bloblet's fields).
fn walk(heap: &Heap, root: Value, mut visit: impl FnMut(&Heap, Value) -> Result<bool, String>) -> Result<(), String> {
    let mut seen = fixpt_hash::HashSet::default();
    let mut todo = vec![root];
    while let Some(v) = todo.pop() {
        if !v.is_ref() {
            continue;
        }
        let v = if v.is_suffix_ref() { heap.suffix_ref_owner(v) } else { v };
        if !seen.insert(v.raw()) || !visit(heap, v)? {
            continue;
        }
        if v.is_pair() {
            todo.extend([heap.car(v), heap.cdr(v)]);
        } else if heap.obj_type(v) != Some(ObjType::Symbol) {
            todo.extend(heap.bloblet_values(v));
        }
    }
    Ok(())
}

/// A `.fasl`'s image read: its heap, its value, each object of it that
/// stands for what it links to (`image`), with what, and the closures that
/// were native, of cellular words alone (`cellular_image`).
pub type Read = (Heap, Value, Vec<(Value, Link)>, Vec<Value>);

/// A `.fasl`'s image `bytes` read ([`Read`]), the globals it links to
/// named by `globals` ([`Header::globals`]).
pub fn read_image(bytes: &[u8], globals: &[String]) -> Result<Read, String> {
    // Its phase (`TODO.md` §252).
    let _phase = fixpt_memmgmt::phases::enter("load:fasl");
    let heap = fixpt_heap::image::load_trusted(bytes).map_err(|e| format!("its image: {e:?}"))?;
    let root = *heap.roots_slice().first().ok_or("its image has no root")?;
    if !root.is_pair() {
        return Err("its image's root is not a pair".into());
    }
    let (value, rest) = (heap.car(root), heap.cdr(root));
    if !rest.is_pair() {
        return Err("its image's root is not a list of three".into());
    }
    let (l, mut n) = (heap.car(rest), heap.cdr(rest));
    let mut natives = Vec::new();
    while n.is_pair() {
        natives.push(heap.car(n));
        n = heap.cdr(n);
    }
    let links = read_links(l, |v| heap.car(v), |v| heap.cdr(v), globals)?;
    Ok((heap, value, links, natives))
}

/// What the front end's policy answers of `.fasl` `fasl`, of file `file`,
/// not used for `why`, of `kind`, `setting` the driver's answer
/// (`conductor.fx`'s `stale-fasl-answer`, `TODO.md` §299): none where no
/// front end's runtime is lent, or it has none.
fn stale_answer_asked(fasl: &Path, file: &Path, why: &str, kind: Staleness, setting: StaleAnswer) -> Option<StaleAnswer> {
    crate::heap_syn::with_runtime(|rt| {
        let sym = rt.heap.interned("fx26-native:stale-fasl-answer")?;
        let f = rt.heap.global_of(sym);
        if f == Value::UNBOUND {
            return None;
        }
        let base = rt.heap.push_root(f);
        for s in [fasl.display().to_string(), file.display().to_string(), why.to_string()] {
            let v = rt.heap.make_string(&s);
            rt.heap.push_root(v);
        }
        let args = [rt.heap.root_at(base + 1), rt.heap.root_at(base + 2), rt.heap.root_at(base + 3), Value::boolean(kind == Staleness::Suspicious), Value::boolean(setting == StaleAnswer::Refuse)];
        let f = rt.heap.root_at(base);
        rt.heap.pop_roots_to(base);
        let out = fixpt_runtime::prim::enter_front_end(rt, f, &args).ok()?;
        let tag = rt.heap.sum_tag(out);
        Some(if rt.heap.symbol_name(tag) == "refuse" { StaleAnswer::Refuse } else { StaleAnswer::Source })
    })
    .flatten()
}

/// `s` as an FX-26 string literal.
pub(crate) fn string_literal(s: &str) -> String {
    format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\""))
}

/// Whether `name` reads back as one symbol.
fn symbol_reads(name: &str) -> bool {
    !name.chars().any(|c| c.is_whitespace() || matches!(c, '(' | ')' | '"' | ';' | '\'' | '`' | ',' | '|' | '#'))
}

impl crate::check::Checker {
    /// The load of the file at `at` (`path` as written, key `key`, its text's
    /// digest `source`) read from the `.fasl` beside it, if there is one and
    /// it is fresh: the files it loads loaded first, as it loaded them, and
    /// its load the expression `(begin (load-module "dep") … (the T
    /// §fasl-value))`, `T` the type the
    /// `.fasl` says, read and parsed as the file's module would be. None if
    /// there is none; a note why not if it is stale (`fasl_notes`), as
    /// Larceny's `require` warns ("loading source in favor of stale fasl
    /// file"). What the files it loads find wrong is said as their loads'.
    pub(crate) fn fasl_load(&mut self, span: fixpt_read::Span, key: &str, path: &str, at: &Path, input: bool, source: u64) -> crate::R<Option<crate::ast::ExpId>> {
        let native = self.conv_default == crate::ast::Conv::Native;
        let Some(fasl) = path_for_load(at, path, native) else { return Ok(None) };
        let Ok(bytes) = crate::reads::map(&fasl) else { return Ok(None) };
        // One built in is made again, quietly, by the run that reads its
        // source (`Fx26Session::cache_built_ins`).
        let built_in = crate::built_in_module(path).is_some();
        // Out of date: its file read from source, said. Not as a build left
        // it: refused, saying so, unless the driver says read the source.
        let said = |c: &mut Self, why: &str, kind: Staleness| {
            if built_in {
                return Ok(None);
            }
            // The driver's setting's answer, then the front end's policy's,
            // where a front end is (`conductor.fx`'s `stale-fasl-answer`).
            let setting = if kind == Staleness::Suspicious { c.suspicious_fasl } else { StaleAnswer::Source };
            let answer = stale_answer_asked(&fasl, at, why, kind, setting).unwrap_or(setting);
            if answer == StaleAnswer::Refuse {
                return Err(crate::FxError::at(
                    span,
                    match kind {
                        Staleness::Suspicious => format!("`{}` is not as a build left it ({why}): delete it to load `{path}` from its source, or set FIXPT_STALE_FASL=source", fasl.display()),
                        Staleness::Expected => format!("`{}` is stale ({why}), and this front end's policy refuses it: `{path}` is not loaded", fasl.display()),
                    },
                ));
            }
            c.fasl_notes.push(format!("`{}` is stale ({why}): `{path}` is loaded from its source", fasl.display()));
            Ok(None)
        };
        let stale = |c: &mut Self, why: &str| said(c, why, Staleness::Expected);
        let suspicious = |c: &mut Self, why: &str| said(c, why, Staleness::Suspicious);
        let header = match Header::read(&bytes) {
            Ok((h, _)) => h,
            // Another format's, of a fixpt before: out of date; else damaged.
            Err(e) if !bytes.starts_with(MARK.as_bytes()) => return stale(self, &e),
            Err(e) => return suspicious(self, &e),
        };
        if header.build != build() {
            return stale(self, "another fixpt made it");
        }
        if header.arch != std::env::consts::ARCH {
            return stale(self, &format!("it is for {}", header.arch));
        }
        if header.native != native {
            return stale(self, if header.native { "it is for the native convention" } else { "it is for the cellular convention" });
        }
        let kind = if input { Kind::Input } else { Kind::Module };
        // A program's file's, for `,load`: nothing to say of it here.
        if header.kind == Kind::Program {
            return Ok(None);
        }
        if header.kind != kind {
            return stale(self, &format!("it is a {} file's", header.kind.word()));
        }
        if header.source != source {
            return stale(self, "its source changed");
        }
        // Each standard type it names here what it was (a program may have
        // defined one of their names again).
        let names = self.fasl_alias_names(&header.aliases);
        let changed = self.with_fasl_selects(|c| {
            header.aliases.iter().find(|(n, t, digest)| {
                let a = c.interner.intern(n);
                !c.fasl_alias_is(a, *digest) && c.fasl_alias_expansion(a, &names).map(|(t, _)| t).as_deref() != Some(t.as_str())
            })
        });
        if let Some((n, _, _)) = changed {
            return stale(self, &format!("the type `{n}` is not what it was"));
        }
        // The files it loads, each loaded as the file loads it, from its
        // directory: from their own `.fasl`s, if fresh.
        let dir = at.parent().map(|d| d.to_path_buf());
        let outer = std::mem::replace(&mut self.base_dir, dir.clone());
        let names: crate::R<Vec<fixpt_read::Sym>> = self.syn(|c| header.deps.iter().map(|d| c.load_name(span, &d.path, d.input)).collect());
        self.base_dir = outer;
        // A load it says it makes that cannot be made from its directory (a
        // `.fasl` an older fixpt wrote, its loads another file's spelling,
        // Heist's report, 2026-11-18): stale, as one whose load changed,
        // the file read from its source.
        let names = match names {
            Ok(names) => names,
            Err(e) => return suspicious(self, &format!("a load it makes cannot be made here: {}", e.message)),
        };
        for (d, n) in header.deps.iter().zip(&names) {
            if self.shared_files.get(n).map(|f| f.stamp) != Some(d.stamp) {
                return stale(self, &format!("`{}` changed", d.path));
            }
        }
        // Each load its type names by its route, `§fasl-dep:i.j…`, the
        // global the route reaches from the loads just made (`route_name`):
        // in the type alone, not the members kept to be inlined, which name
        // none (`fasl_inline_type`) and whose text, a string's too, is as
        // written (`TODO.md` §366).
        let written = if header.made.is_empty() { &header.ty } else { &header.made };
        let resolved = match self.routes_resolved(written, &names) {
            Ok(ty) => ty,
            Err(why) => return suspicious(self, &why),
        };
        // Its members kept to be inlined, a module bound beside its value
        // (`fasl_inline.rs`): checked as the rest, never made.
        let ty = match (header.made.is_empty(), header.inlines.is_empty()) {
            (true, true) => format!("(the {resolved} §fasl-value)"),
            (true, false) => format!("(the {resolved} (let ((§fasl-inlines (module {}))) §fasl-value))", header.inlines.join(" ")),
            (false, _) => resolved,
        };
        let loads: String = header
            .deps
            .iter()
            .map(|d| format!("({} {}) ", if d.input { "load-input" } else { "load-module" }, string_literal(&d.path)))
            .collect();
        let text = format!("(begin {loads}{ty})");
        // Read and parsed as the file's module would be: in the standard
        // environment, its loads from its directory.
        use crate::heap_syn::{numbered, LOADS, MACRO_FILES};
        let file = numbered(LOADS, self.files_read as usize + 1, MACRO_FILES).map_err(|why| crate::FxError::at(span, why))?;
        self.files_read += 1;
        self.load_sites.insert(file, (span, path.to_string(), text.as_str().into()));
        #[cfg(debug_assertions)]
        fixpt_read::note_source(file, path, text.as_str().into());
        let (depth, standard) = (self.dscope.len(), self.standard_dscope);
        let outer = self.hidden.replace(((0, 0), (standard, depth)));
        let outer_dir = std::mem::replace(&mut self.base_dir, dir);
        // The text the front end wrote: its own (`read_module_file_own`); the
        // files it loads, a program's, read as it is parsed.
        let e = self.syn(|c| c.read_module_file_own(file, &text).and_then(|forms| c.parse_exp_syn(&forms[0])));
        self.base_dir = outer_dir;
        self.dscope.truncate(depth);
        self.hidden = outer;
        // A type that does not read back here: the file read as it is, its
        // number given back, so that the two parsers number files alike.
        let e = match e {
            Ok(e) => e,
            Err(e) => {
                self.files_read -= 1;
                self.load_sites.remove(&file);
                return suspicious(self, &format!("its type does not read back: {}", e.message));
            }
        };
        let deps = header.deps.iter().zip(names).map(|(d, n)| (d.path.clone(), d.input, n)).collect();
        let name = self.interner.intern(&format!("§shared:{key}"));
        if std::env::var_os("FIXPT_FASL_SAY").is_some() {
            self.fasl_notes.push(format!("`{path}` is read from `{}`", fasl.display()));
        }
        let kept = SharedFile { key: key.to_string(), path: at.to_path_buf(), input, source, stamp: header.stamp, deps, ty: None, exp: None, fasl: Some((fasl, text)) };
        self.shared_files.insert(name, kept);
        Ok(Some(e))
    }
}

impl crate::check::Checker {
    /// `text` with each route it names (`route_name`) the hidden global it
    /// reaches from `loads`, a `.fasl`'s loads' globals, through each one's
    /// own loads; or why one reaches none. A route is a symbol of its own,
    /// the front end's: never a part of another symbol, of a string or of a
    /// name between bars (a program's `|§fasl-dep:0|`, `TODO.md` §366).
    fn routes_resolved(&self, text: &str, loads: &[fixpt_read::Sym]) -> Result<String, String> {
        const PREFIX: &str = "§fasl-dep:";
        let mut out = String::with_capacity(text.len());
        let mut rest = text;
        let mut starts = true;
        while let Some(c) = rest.chars().next() {
            if starts && rest.starts_with(PREFIX) {
                let after = &rest[PREFIX.len()..];
                let end = after.find(|c: char| !(c.is_ascii_digit() || c == '.')).unwrap_or(after.len());
                let route = &after[..end];
                let mut steps = route.split('.').map(|k| k.parse::<usize>().ok());
                let first = steps.next().flatten().and_then(|k| loads.get(k).copied());
                let reached = steps.try_fold(first, |at, k| Some(at.and_then(|at| self.shared_files.get(&at)?.deps.get(k?).map(|d| d.2))));
                let Some(Some(n)) = reached else { return Err(format!("its type names a load it does not have, `{PREFIX}{route}`")) };
                let name = self.interner.name(n);
                if !symbol_reads(name) {
                    return Err(format!("`{name}` does not read as a symbol"));
                }
                out.push_str(name);
                rest = &after[end..];
                starts = false;
                continue;
            }
            // A string or a name between bars, copied whole; `#\c` too.
            let len = match c {
                '"' | '|' => quoted_len(rest, c),
                '#' if rest[1..].starts_with('\\') => 2 + rest[2..].chars().next().map_or(0, char::len_utf8),
                _ => c.len_utf8(),
            };
            out.push_str(&rest[..len]);
            starts = len == c.len_utf8() && (c.is_whitespace() || c == '(');
            rest = &rest[len..];
        }
        Ok(out)
    }
}

/// The length of the string or barred name that `s` starts with, its
/// opening `quote` through the closing one, a `\` taking the character
/// after it; all of `s` if it does not close.
fn quoted_len(s: &str, quote: char) -> usize {
    let mut escaped = false;
    for (i, c) in s.char_indices().skip(1) {
        match c {
            _ if escaped => escaped = false,
            '\\' => escaped = true,
            _ if c == quote => return i + c.len_utf8(),
            _ => {}
        }
    }
    s.len()
}

/// `s` with each `from` that stands as a symbol of its own (after `(` or a
/// space, before `)`, a space or the end) made `to`.
fn replace_symbol(s: &str, from: &str, to: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut rest = s;
    while let Some(i) = rest.find(from) {
        let (head, tail) = (&rest[..i], &rest[i + from.len()..]);
        out.push_str(head);
        let alone = (out.is_empty() || out.ends_with(['(', ' '])) && (tail.is_empty() || tail.starts_with([')', ' ']));
        out.push_str(if alone { to } else { from });
        rest = tail;
    }
    out.push_str(rest);
    out
}

impl crate::check::Checker {
    /// For a maker's file (`maker`, its one expression: `(plambda (b …)
    /// (lambda ((m T) …) body))`, or the `lambda` alone), the expression
    /// its load `name` is checked as in its `.fasl`: `(module (define input
    /// (plambda (b …) (lambda ((m T) …) ((the (subr E () R) §fasl-effects))))))`,
    /// its parameters as the source wrote them, so that their types are
    /// made from the files they name as they would be from the source (and
    /// shared, not written out, which for a file of many such parameters is
    /// most of its type), `E` and `R` the maker's effect and result. Named
    /// as `fasl_type` names a file loaded. None if `maker` is not so.
    pub fn fasl_made(&self, name: fixpt_read::Sym, maker: &crate::heap_syn::Form) -> Option<String> {
        use crate::ast::Ty;
        use crate::heap_syn::Syn;
        let f = self.shared_files.get(&name)?;
        let Ty::Module { vals, .. } = self.arena.get(self.arena.resolve(f.ty?)).clone() else { return None };
        let [(_, mut t)] = vals[..] else { return None };
        // The maker's binders and parameters, as it wrote them.
        let (binders, names, params) = self.syn_ref(|c| {
            let w = |s: Syn| s.written(&c.interner);
            let is = |s: Syn, h: &str| s.sym().is_some_and(|x| c.interner.name(x) == h);
            let mut syn = maker.get();
            let mut binders = None;
            if let Some(&[head, bs, body]) = syn.list().as_deref()
                && is(head, "plambda")
            {
                binders = Some(w(bs));
                syn = body;
            }
            let &[head, params, _body] = syn.list()?.as_slice() else { return None };
            if !is(head, "lambda") {
                return None;
            }
            let names: Vec<String> = params.list()?.iter().map(|p| Some(w(*p.list()?.first()?))).collect::<Option<_>>()?;
            Some((binders, names, w(params)))
        })?;
        if binders.is_some() {
            let Ty::Poly { body: inner, .. } = self.arena.get(self.arena.resolve(t)).clone() else { return None };
            t = inner;
        }
        let Ty::Subr { effect, params: ptys, result, spec: None, .. } = self.arena.get(self.arena.resolve(t)).clone() else { return None };
        if names.len() != ptys.len() {
            return None;
        }
        let routes = self.fasl_routes(f);
        let mut vars = HashMap::default();
        for (d, r) in &routes {
            if let Some(g) = self.global_type(*d)
                && let Ty::Module { abs, .. } = self.arena.get(self.arena.resolve(g))
            {
                for (n, v) in abs {
                    vars.entry(*v).or_insert_with(|| format!("(select {r} {})", self.interner.name(*n)));
                }
            }
        }
        // Each description of a parameter's module by its select, as the
        // source names it, not written out at each of its uses.
        let mut tys = crate::ast::TyMap::default();
        for (p, n) in ptys.iter().zip(&names) {
            if let Ty::Module { descs, .. } = self.arena.get(self.arena.resolve(*p)) {
                for (d, x) in descs {
                    let x = self.arena.resolve(*x);
                    if self.abbreviates(x) {
                        tys.entry(x).or_insert_with(|| format!("(select {n} {})", self.interner.name(*d)));
                    }
                }
            }
        }
        *self.print_for_fasl.borrow_mut() = Some(vars);
        *self.print_params.borrow_mut() = Some(names);
        *self.print_tys.borrow_mut() = tys;
        let shown = format!("(subr {} () {})", self.show_effect(&effect), self.show_ty(result));
        self.print_tys.borrow_mut().clear();
        *self.print_params.borrow_mut() = None;
        *self.print_for_fasl.borrow_mut() = None;
        let lambda = format!("(lambda {params} ((the {shown} §fasl-effects)))");
        let made = match binders {
            Some(bs) => format!("(plambda {bs} {lambda})"),
            None => lambda,
        };
        // Each closed type written out more than once named once, by a
        // hidden abbreviation of the module read, so that it is one node
        // where it is read, as it was where it was made (the user's).
        let mut text = match factored(&made, "§fasl:", 40) {
            Some((defs, made)) => format!("(module (hide {}) (define input {made}))", defs.join(" ")),
            None => format!("(module (define input {made}))"),
        };
        for (d, r) in &routes {
            text = replace_symbol(&text, self.interner.name(*d), r);
        }
        (!text.contains('\n')).then_some(text)
    }

    /// The type file `name`'s load (its hidden global) is checked at, as a
    /// `.fasl` keeps it, to be read where it is loaded: no name in scope
    /// used for a type; each abstract type of a file it loads a `select` of
    /// that load, and that load's hidden global named by its place, each
    /// `§fasl-dep:i…` ([`route_name`]), which the loader names as it names it.
    pub fn fasl_type(&self, name: fixpt_read::Sym) -> Result<String, String> {
        use crate::ast::Ty;
        let f = self.shared_files.get(&name).ok_or("it was not loaded")?;
        let ty = f.ty.ok_or("its load was not checked")?;
        let routes = self.fasl_routes(f);
        let mut vars = HashMap::default();
        for (d, r) in &routes {
            if let Some(g) = self.global_type(*d)
                && let Ty::Module { abs, .. } = self.arena.get(self.arena.resolve(g))
            {
                for (n, v) in abs {
                    vars.entry(*v).or_insert_with(|| format!("(select {r} {})", self.interner.name(*n)));
                }
            }
        }
        *self.print_for_fasl.borrow_mut() = Some(vars);
        let mut shown = self.show_ty(ty);
        *self.print_for_fasl.borrow_mut() = None;
        for (d, r) in &routes {
            shown = replace_symbol(&shown, self.interner.name(*d), r);
        }
        if shown.contains('\n') {
            return Err("its type prints on more than one line".into());
        }
        Ok(shown)
    }
}

impl crate::check::Checker {
    /// Each file `f` loads, its own loads and each of theirs, by the
    /// shortest route to it (`route_name`): what its `.fasl`'s type and
    /// maker name each by, whatever read each, so that a type of a load's
    /// load reads where the `.fasl` is read (`TODO.md` §294). Its own loads
    /// first, as `§fasl-dep:i`.
    fn fasl_routes(&self, f: &SharedFile) -> Vec<(fixpt_read::Sym, String)> {
        let mut out: Vec<(fixpt_read::Sym, String)> = Vec::new();
        let mut seen: fixpt_hash::HashSet<fixpt_read::Sym> = fixpt_hash::HashSet::default();
        let mut work: std::collections::VecDeque<(fixpt_read::Sym, Vec<usize>)> = f.deps.iter().enumerate().map(|(i, (_, _, d))| (*d, vec![i])).collect();
        while let Some((d, route)) = work.pop_front() {
            if !seen.insert(d) {
                continue;
            }
            if let Some(g) = self.shared_files.get(&d) {
                work.extend(g.deps.iter().enumerate().map(|(j, (_, _, e))| (*e, [route.clone(), vec![j]].concat())));
            }
            out.push((d, route_name(&route)));
        }
        out
    }

    /// Type `t` printed whole, no name in scope used for it, for a checker
    /// of no program but the standard environment to read: `stage`'s, at
    /// run time (`facts.staged`). A recursive type is a `mu`.
    pub fn staged_text(&self, t: crate::ast::TyId) -> String {
        *self.print_for_fasl.borrow_mut() = Some(HashMap::default());
        let shown = self.show_ty(t);
        *self.print_for_fasl.borrow_mut() = None;
        shown
    }

    /// The same of effect `e`.
    pub fn staged_effect_text(&self, e: &crate::ast::Effect) -> String {
        *self.print_for_fasl.borrow_mut() = Some(HashMap::default());
        let shown = self.show_effect(e);
        *self.print_for_fasl.borrow_mut() = None;
        shown
    }

    /// Each abstract type of a module a global holds, as a `.fasl` names
    /// it: `(select global t)`, the innermost global's.
    fn select_names(&self) -> HashMap<crate::ast::DVar, String> {
        use crate::ast::Ty;
        let mut vars = HashMap::default();
        for n in self.value_names() {
            if let Some(g) = self.global_type(n)
                && let Ty::Module { abs, .. } = self.arena.get(self.arena.resolve(g))
            {
                for (a, v) in abs {
                    vars.entry(*v).or_insert_with(|| format!("(select {} {})", self.interner.name(n), self.interner.name(*a)));
                }
            }
        }
        vars
    }

    /// `f` given this checker, its `.fasl` types printed with the names of
    /// modules' abstract types made once ([`select_names`](Self::select_names)),
    /// not at each type: for many printed where nothing is bound between.
    pub fn with_fasl_selects<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let names = self.select_names();
        let (outer, key) = self.selects_set(names);
        let r = f(self);
        *self.fasl_selects.borrow_mut() = outer;
        self.fasl_selects_key.set(key);
        r
    }

    /// `names` the `select`s printing and digests take, and their digest
    /// the key of the digests made under them; what were before.
    fn selects_set(&self, names: HashMap<crate::ast::DVar, String>) -> (Option<HashMap<crate::ast::DVar, String>>, u64) {
        let mut sorted: Vec<(&crate::ast::DVar, &String)> = names.iter().collect();
        sorted.sort_unstable_by_key(|(v, _)| v.0);
        let mut h = std::collections::hash_map::DefaultHasher::new();
        sorted.iter().for_each(|(v, s)| (v.0, s).hash(&mut h));
        let key = self.fasl_selects_key.replace(h.finish());
        (self.fasl_selects.replace(Some(names)), key)
    }

    /// Type `t` as a program's `.fasl` keeps it, to be read back where the
    /// program is loaded: no name a program defines used for a type but a
    /// module's, each abstract type of a module a global holds `(select
    /// global t)`. Also how the types of the globals its code uses are
    /// compared (`Fx26Session::program_fasl`).
    pub fn fasl_program_type(&self, t: crate::ast::TyId) -> Result<String, String> {
        self.fasl_type_text(t, false)
    }

    /// A digest of type `t` (`ty_digest`), each abstract type of a module a
    /// global holds taken as the `select` that names it, as
    /// [`fasl_program_type`](Self::fasl_program_type) prints it: what a
    /// `.fasl` keeps of the type of a global its code uses, compared before
    /// the text, which is printed only if the digests differ.
    pub fn fasl_use_digest(&self, t: crate::ast::TyId) -> u64 {
        if self.fasl_selects.borrow().is_none() {
            let (outer, key) = self.selects_set(self.select_names());
            let d = self.fasl_use_digest(t);
            *self.fasl_selects.borrow_mut() = outer;
            self.fasl_selects_key.set(key);
            return d;
        }
        let at = (t, self.fasl_selects_key.get());
        if let Some(d) = self.fasl_digests.borrow().get(&at) {
            return *d;
        }
        let d = self.ty_digest(t);
        self.fasl_digests.borrow_mut().insert(at, d);
        d
    }

    /// [`fasl_program_type`](Self::fasl_program_type), or with `body` what
    /// `t` is, not named by an abbreviation of all of it.
    fn fasl_type_text(&self, t: crate::ast::TyId, body: bool) -> Result<String, String> {
        let vars = self.fasl_selects.borrow().clone().unwrap_or_else(|| self.select_names());
        *self.print_for_fasl.borrow_mut() = Some(vars);
        let shown = if body { self.show_definition(t) } else { self.show_ty(t) };
        *self.print_for_fasl.borrow_mut() = None;
        if shown.contains('\n') {
            return Err("its type prints on more than one line".into());
        }
        Ok(shown)
    }

    /// The globals `name`'s latest definition uses (`defs`): its code's.
    pub fn uses_of(&self, name: fixpt_read::Sym) -> Vec<fixpt_read::Sym> {
        self.defs.iter().rev().find(|d| d.names.contains(&name)).map(|d| d.uses.clone()).unwrap_or_default()
    }

    /// `name`, just defined from a program's `.fasl` as a declaration, made
    /// what its definition `form` would have made of it for a redefinition
    /// (`defs`): that form, which is checked again if a global it uses is
    /// redefined, and the globals it uses.
    pub fn fasl_defined(&mut self, name: fixpt_read::Sym, form: crate::heap_syn::Form, uses: Vec<fixpt_read::Sym>) {
        self.defs.remade(name, form, uses);
    }
}

impl crate::check::Checker {
    /// Type `text`, read and printed back as a program's `.fasl` prints
    /// one (`fasl_program_type`): what it reads as here, or none if it does
    /// not read. A type kept must read back as itself.
    pub fn fasl_reads_back(&mut self, text: &str) -> Option<String> {
        let t = self.fasl_parse_type(text)?;
        self.fasl_program_type(t).ok()
    }

    /// Type `text` read here, if it reads.
    pub fn fasl_parse_type(&mut self, text: &str) -> Option<crate::ast::TyId> {
        self.syn(|c| {
            let forms = c.read_module_file_own(fixpt_read::FileId(0), text).ok()?;
            let depth = c.dscope.len();
            let t = c.parse_type_syn(forms.first()?);
            c.dscope.truncate(depth);
            t.ok()
        })
    }
}

/// The `lambda` a `define-rec`'s declaration of a procedure of type `ty`
/// (printed) has it by: `(lambda (x …) §fasl-value)`, its body given its
/// type by the declaration's, its parameters named as `ty` names them where
/// a type after selects from one (`(%p.1 : T)`), under a `plambda` of each
/// `poly`'s binders. None if `ty` is no procedure's of a result alone (a
/// specification's clauses after it, say).
pub fn fasl_lambda_at(ty: crate::heap_syn::Syn, interner: &fixpt_read::Interner) -> Option<String> {
    let items = ty.list()?;
    let head = interner.name(items.first()?.sym()?);
    match (head, &items[..]) {
        ("poly", &[_, binders, body]) => Some(format!("(plambda {} {})", binders.written(interner), fasl_lambda_at(body, interner)?)),
        ("subr", &[_, _, params, _]) | ("subr", &[_, _, _, params, _]) => {
            let names: Vec<String> = params
                .list()?
                .iter()
                .enumerate()
                .map(|(i, p)| match p.list().as_deref() {
                    Some(&[n, colon, _]) if colon.sym().is_some_and(|c| interner.name(c) == ":") => n.written(interner),
                    _ => format!("%a{}", i + 1),
                })
                .collect();
            Some(format!("(lambda ({}) §fasl-value)", names.join(" ")))
        }
        _ => None,
    }
}

/// The expression a declaration of a value of type `ty` (printed) is made
/// to have it: `§fasl-value`, of the type the declaration says, under a
/// `plambda` of each `poly`'s binders (a `poly`'s binder is no `poly`).
/// Not `(the T §fasl-value)`, which would have both checkers read and
/// resolve `T` again.
pub fn fasl_value_at(ty: crate::heap_syn::Syn, interner: &fixpt_read::Interner) -> String {
    match ty.list().as_deref() {
        Some(&[head, binders, body]) if head.sym().is_some_and(|h| interner.name(h) == "poly") => {
            format!("(plambda {} {})", binders.written(interner), fasl_value_at(body, interner))
        }
        _ => "§fasl-value".to_string(),
    }
}

impl crate::check::Checker {
    /// The type abbreviations a program's `.fasl` may name a type by, for
    /// its file's `forms`: those the file defines once (declared ahead
    /// where it is loaded, as here), the standard ones, and those an earlier
    /// file of the program defined that this one does not (each compared
    /// where the `.fasl` is read, after the files before it).
    pub fn fasl_allowed_aliases(&self, forms: &[crate::heap_syn::Form]) -> Vec<fixpt_read::Sym> {
        let again: Vec<fixpt_read::Sym> = self.types_defined_again(forms).into_iter().map(|(n, _)| n).collect();
        let mut out: Vec<fixpt_read::Sym> = self.type_abbreviations(forms).into_iter().map(|(n, _)| n).filter(|n| !again.contains(n)).collect();
        let earlier = self.dscope.iter().filter(|(_, d)| matches!(d, crate::parse::DScope::Rec(_))).map(|(n, _)| *n);
        for n in self.fasl_standard_aliases().into_iter().chain(earlier) {
            if !out.contains(&n) && !again.contains(&n) {
                out.push(n);
            }
        }
        out
    }

    /// The standard `datum` (`check::DATUM`), whatever a program binds the
    /// name to since.
    pub(crate) fn standard_datum(&self) -> Option<crate::ast::TyId> {
        let datum = self.interner.get("datum")?;
        self.dscope[..self.standard_dscope.min(self.dscope.len())].iter().rev().find_map(|(n, d)| match d {
            crate::parse::DScope::Rec(t) if *n == datum => Some(*t),
            _ => None,
        })
    }

    /// The standard type abbreviations: what a module file's `.fasl` may
    /// name a type by, as the file sees them alone. So `datum`, written out
    /// at each use, is not a new recursive type each time where it is read.
    pub fn fasl_standard_aliases(&self) -> Vec<fixpt_read::Sym> {
        let mut out = Vec::new();
        for (n, d) in &self.dscope[..self.standard_dscope.min(self.dscope.len())] {
            if matches!(d, crate::parse::DScope::Rec(_)) && !out.contains(n) {
                out.push(*n);
            }
        }
        out
    }

    /// While types are printed for a program's `.fasl`: `allowed` may name
    /// them ([`fasl_allowed_aliases`](Self::fasl_allowed_aliases)).
    pub fn fasl_aliases_begin(&self, allowed: Vec<fixpt_read::Sym>) {
        *self.print_aliases.borrow_mut() = Some((allowed, Vec::new()));
    }

    /// Printing so done: the abbreviations that named a type.
    pub fn fasl_aliases_end(&self) -> Vec<fixpt_read::Sym> {
        self.print_aliases.borrow_mut().take().map(|(_, used)| used).unwrap_or_default()
    }

    /// What abbreviation `n` is here, its parts named by those of `allowed`
    /// that fit them (and they noted): what a `.fasl` that names a type by
    /// it keeps, to compare, one level deep. Each it names is kept too
    /// ([`fasl_alias_closure`](Self::fasl_alias_closure)), and so the whole
    /// of each is what it was where all of them are.
    pub fn fasl_alias_expansion(&self, n: fixpt_read::Sym, allowed: &[fixpt_read::Sym]) -> Option<(String, Vec<fixpt_read::Sym>)> {
        let t = self.type_named(n)?;
        let kept = self.print_aliases.borrow_mut().replace((allowed.to_vec(), Vec::new()));
        let shown = self.fasl_type_text(t, true).ok();
        let used = std::mem::replace(&mut *self.print_aliases.borrow_mut(), kept).map(|(_, u)| u).unwrap_or_default();
        Some((shown?, used))
    }

    /// The abbreviations `used` and those their definitions name, of
    /// `scope`, each as [`fasl_alias_expansion`](Self::fasl_alias_expansion)
    /// writes it with all of them allowed: what a `.fasl` keeps of them.
    pub fn fasl_alias_closure(&self, used: Vec<fixpt_read::Sym>, scope: &[fixpt_read::Sym]) -> Vec<(String, String, u64)> {
        let mut names = used;
        let mut i = 0;
        while i < names.len() {
            if let Some((_, more)) = self.fasl_alias_expansion(names[i], scope) {
                for m in more {
                    if !names.contains(&m) {
                        names.push(m);
                    }
                }
            }
            i += 1;
        }
        names
            .iter()
            .filter_map(|n| {
                let (t, _) = self.fasl_alias_expansion(*n, &names)?;
                Some((self.interner.name(*n).to_string(), t, self.fasl_use_digest(self.type_named(*n)?)))
            })
            .collect()
    }

    /// Whether abbreviation `n` is here the type of digest `digest`
    /// ([`fasl_use_digest`](Self::fasl_use_digest)): as a `.fasl` kept it,
    /// compared before its text is printed.
    pub fn fasl_alias_is(&self, n: fixpt_read::Sym, digest: u64) -> bool {
        self.type_named(n).is_some_and(|t| self.fasl_use_digest(t) == digest)
    }

    /// The names of the abbreviations a `.fasl` keeps (`aliases`, as
    /// [`fasl_alias_closure`](Self::fasl_alias_closure) wrote them): what
    /// each is printed with where the `.fasl` is read, to compare.
    pub fn fasl_alias_names(&mut self, aliases: &[(String, String, u64)]) -> Vec<fixpt_read::Sym> {
        aliases.iter().map(|(n, _, _)| self.interner.intern(n)).collect()
    }
}

/// The symbols of type `text`, as printed: its words between parentheses
/// and spaces.
pub fn symbols_in(text: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for w in text.split(['(', ')', ' ']).filter(|w| !w.is_empty()) {
        if !out.iter().any(|o| o == w) {
            out.push(w.to_string());
        }
    }
    out
}

/// A printed text as a tree, to find what repeats in it ([`factored`]).
#[derive(Clone, PartialEq)]
enum Tree {
    Atom(String),
    List(Vec<Tree>),
}

impl Tree {
    fn read(text: &str) -> Option<Tree> {
        let mut stack: Vec<Vec<Tree>> = vec![Vec::new()];
        let mut chars = text.char_indices().peekable();
        while let Some((i, c)) = chars.next() {
            match c {
                '(' => stack.push(Vec::new()),
                ')' => {
                    let l = stack.pop()?;
                    stack.last_mut()?.push(Tree::List(l));
                }
                c if c.is_whitespace() => {}
                '"' => {
                    let mut end = i + 1;
                    let mut escaped = false;
                    for (j, d) in chars.by_ref() {
                        end = j + d.len_utf8();
                        if escaped {
                            escaped = false;
                        } else if d == '\\' {
                            escaped = true;
                        } else if d == '"' {
                            break;
                        }
                    }
                    stack.last_mut()?.push(Tree::Atom(text[i..end].to_string()));
                }
                _ => {
                    let mut end = i + c.len_utf8();
                    while let Some(&(j, d)) = chars.peek() {
                        if d.is_whitespace() || d == '(' || d == ')' {
                            break;
                        }
                        end = j + d.len_utf8();
                        chars.next();
                    }
                    stack.last_mut()?.push(Tree::Atom(text[i..end].to_string()));
                }
            }
        }
        let mut top = stack.pop()?;
        (stack.is_empty() && top.len() == 1).then(|| top.pop())?
    }

    fn write(&self, out: &mut String) {
        match self {
            Tree::Atom(a) => out.push_str(a),
            Tree::List(l) => {
                out.push('(');
                for (i, t) in l.iter().enumerate() {
                    if i > 0 {
                        out.push(' ');
                    }
                    t.write(out);
                }
                out.push(')');
            }
        }
    }

    fn text(&self) -> String {
        let mut s = String::new();
        self.write(&mut s);
        s
    }

    /// Each atom in it, to `f`.
    fn each_atom(&self, f: &mut impl FnMut(&str)) {
        match self {
            Tree::Atom(a) => f(a),
            Tree::List(l) => l.iter().for_each(|t| t.each_atom(f)),
        }
    }

    /// Its head, if it is a form whose first item is an atom.
    fn head_atom(&self) -> Option<&str> {
        self.head()
    }

    fn head(&self) -> Option<&str> {
        match self {
            Tree::List(l) => match l.first() {
                Some(Tree::Atom(a)) => Some(a),
                _ => None,
            },
            Tree::Atom(_) => None,
        }
    }

    /// Each name a form of the text binds: a `poly`'s, `plambda`'s or
    /// `dlambda`'s binders, a `lambda`'s parameters, a `mu`'s name, a
    /// `moduleof`'s components, a named parameter `(x : T)`.
    fn bound(&self, out: &mut fixpt_hash::HashSet<String>) {
        let Tree::List(l) = self else { return };
        let first = |t: &Tree| match t {
            Tree::List(b) => match b.first() {
                Some(Tree::Atom(a)) => Some(a.clone()),
                _ => None,
            },
            Tree::Atom(a) => Some(a.clone()),
        };
        match (self.head(), l.get(1)) {
            (Some("poly" | "plambda" | "dlambda" | "lambda" | "dletrec"), Some(Tree::List(bs))) => out.extend(bs.iter().filter_map(first)),
            (Some("mu" | "abs" | "desc" | "val"), Some(Tree::Atom(n))) => {
                out.insert(n.clone());
            }
            _ => {}
        }
        if let [Tree::Atom(n), Tree::Atom(colon), _] = &l[..]
            && colon == ":"
        {
            out.insert(n.clone());
        }
        l.iter().for_each(|t| t.bound(out));
    }
}

/// The heads of the types a `define-type` may abbreviate where a `.fasl`'s
/// type is factored, and `maxeff`, an effect: not expressions.
const TYPE_HEADS: &[&str] = &["subr", "poly", "productof", "sumof", "oneof", "union", "anyof", "allof", "listof", "pairof", "ref", "arrayof", "narrayof", "mu", "bloblet", "icell", "nlist", "mark-key", "prompt-tag", "maxeff"];

/// What a place in a type's text holds, by its form: where a name bound
/// outside a subterm stands, the kind of the parameter it is made
/// (`Skeleton`); elsewhere, not known, and the subterm is not factored.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
enum Place {
    Type,
    Region,
    Effect,
    Unknown,
}

impl Place {
    fn kind(self) -> Option<&'static str> {
        match self {
            Place::Type => Some("type"),
            Place::Region => Some("region"),
            Place::Effect => Some("effect"),
            Place::Unknown => None,
        }
    }
}

/// What child `i` of a form headed `head` is.
fn place_of(head: Option<&str>, i: usize) -> Place {
    match (head, i) {
        (_, 0) => Place::Unknown,
        (Some("subr"), 1) => Place::Effect,
        (Some("subr"), 3) => Place::Type,
        (Some("oneof" | "union" | "anyof" | "allof"), _) => Place::Type,
        (Some("listof" | "ref" | "arrayof" | "icell"), 1) | (Some("pairof"), 1 | 2) | (Some("mu" | "poly"), 2) => Place::Type,
        (Some("listof" | "ref" | "arrayof" | "icell"), 2) | (Some("pairof"), 3) => Place::Region,
        (Some("read" | "write" | "alloc" | "goto" | "comefrom" | "await"), 1) => Place::Region,
        (Some("maxeff"), _) => Place::Effect,
        _ => Place::Unknown,
    }
}

/// A subterm with each name it uses that is bound outside it (`open`, and
/// not bound in it), and each `select` of such a module, made a parameter,
/// `§fasl-pN`, numbered as first met: the body of the family it is an
/// application of (`factored`), each parameter's kind by its place. None if
/// such a name stands where its kind is not known.
struct Skeleton<'a> {
    open: &'a fixpt_hash::HashSet<String>,
    /// Each parameter's argument and kind.
    leaves: Vec<(Tree, Place)>,
}

impl Skeleton<'_> {
    fn leaf(&mut self, t: &Tree, at: Place) -> Option<Tree> {
        at.kind()?;
        let text = t.text();
        let i = match self.leaves.iter().position(|(l, _)| l.text() == text) {
            Some(i) if self.leaves[i].1 == at => i,
            Some(_) => return None,
            None => {
                self.leaves.push((t.clone(), at));
                self.leaves.len() - 1
            }
        };
        Some(Tree::Atom(format!("§fasl-p{}", i + 1)))
    }

    fn is_open(&self, a: &str, inner: &[String]) -> bool {
        self.open.contains(a) && !inner.iter().any(|b| b == a)
    }

    fn walk(&mut self, t: &Tree, at: Place, inner: &mut Vec<String>) -> Option<Tree> {
        let l = match t {
            Tree::Atom(a) if a.starts_with('$') || a.starts_with("%p.") => return None,
            Tree::Atom(a) if self.is_open(a, inner) => return self.leaf(t, at),
            Tree::Atom(_) => return Some(t.clone()),
            Tree::List(l) => l,
        };
        let head = t.head();
        if let (Some("select"), [_, Tree::Atom(m), _]) = (head, &l[..])
            && self.is_open(m, inner)
        {
            return self.leaf(t, at);
        }
        let mark = inner.len();
        let out = self.children(head, l, inner);
        inner.truncate(mark);
        out.map(Tree::List)
    }

    /// A form's children, its binders bound for those after them.
    fn children(&mut self, head: Option<&str>, l: &[Tree], inner: &mut Vec<String>) -> Option<Vec<Tree>> {
        let name = |t: &Tree| match t {
            Tree::Atom(a) => Some(a.clone()),
            Tree::List(b) => match b.first() {
                Some(Tree::Atom(a)) => Some(a.clone()),
                _ => None,
            },
        };
        let mut out = Vec::with_capacity(l.len());
        for (i, c) in l.iter().enumerate() {
            let kept = match (head, i, c) {
                (_, 0, Tree::Atom(a)) if self.is_open(a, inner) => return None,
                (_, 0, _) => c.clone(),
                // A field's name, and its type.
                (Some("productof" | "sumof"), _, Tree::List(f)) if f.len() == 2 => Tree::List(vec![f[0].clone(), self.walk(&f[1], Place::Type, inner)?]),
                // A procedure's parameters: each a type, or `(x : T)`.
                (Some("subr"), 2, Tree::List(ps)) => {
                    let mut kept = Vec::with_capacity(ps.len());
                    for p in ps {
                        kept.push(match p {
                            Tree::List(v) if v.len() == 3 && matches!(&v[1], Tree::Atom(c) if c == ":") => {
                                inner.extend(name(&v[0]));
                                Tree::List(vec![v[0].clone(), v[1].clone(), self.walk(&v[2], Place::Type, inner)?])
                            }
                            p => self.walk(p, Place::Type, inner)?,
                        });
                    }
                    Tree::List(kept)
                }
                // Binders, bound in what follows.
                (Some("poly" | "dlambda"), 1, Tree::List(bs)) => {
                    inner.extend(bs.iter().filter_map(name));
                    c.clone()
                }
                (Some("mu"), 1, Tree::Atom(n)) => {
                    inner.push(n.clone());
                    c.clone()
                }
                // A module's components: each name bound after it.
                (Some("moduleof"), _, Tree::List(comp)) if comp.len() == 3 => {
                    let at = if comp[0].head_atom() == Some("val") { Place::Type } else { Place::Unknown };
                    let kept = match comp[0].head_atom() {
                        Some("abs") => c.clone(),
                        _ => Tree::List(vec![comp[0].clone(), comp[1].clone(), self.walk(&comp[2], at, inner)?]),
                    };
                    inner.extend(name(&comp[1]));
                    kept
                }
                _ => self.walk(c, place_of(head, i), inner)?,
            };
            out.push(kept);
        }
        Some(out)
    }
}

/// Text `text` (an expression or a type, as printed) with each type or
/// effect it has at least twice, of at least `least` characters, named
/// once: the definitions, smallest first, each naming those before it;
/// and the text naming them. A name bound outside the subterm (a maker's
/// parameter's `select`, a module's description, a `poly`'s variable) is
/// a parameter of it, a family, `(dlambda ((§fasl-p1 type) …) T)`, applied
/// to it where it stands (the user's), so that the subterms that differ in
/// those alone are one. So a type written out many times is read once, one
/// node where it is read, as it was where it was made.
pub fn factored(text: &str, prefix: &str, least: usize) -> Option<(Vec<String>, String)> {
    let tree = Tree::read(text)?;
    let mut open = fixpt_hash::HashSet::default();
    tree.bound(&mut open);
    // Each subterm's skeleton, by its text and its parameters' kinds.
    type Key = (String, Vec<Place>);
    fn skeleton(t: &Tree, open: &fixpt_hash::HashSet<String>) -> Option<(Key, Tree, Vec<Tree>)> {
        if !t.head().is_some_and(|h| TYPE_HEADS.contains(&h)) {
            return None;
        }
        let mut s = Skeleton { open, leaves: Vec::new() };
        let body = s.walk(t, Place::Unknown, &mut Vec::new())?;
        let kinds = s.leaves.iter().map(|(_, k)| *k).collect();
        Some(((body.text(), kinds), body, s.leaves.into_iter().map(|(l, _)| l).collect()))
    }
    let mut counts: HashMap<Key, (usize, Tree)> = HashMap::default();
    fn count(t: &Tree, open: &fixpt_hash::HashSet<String>, least: usize, counts: &mut HashMap<Key, (usize, Tree)>) {
        let Tree::List(l) = t else { return };
        if let Some((key, body, _)) = skeleton(t, open)
            && key.0.len() >= least
        {
            counts.entry(key).or_insert((0, body)).0 += 1;
        }
        l.iter().for_each(|c| count(c, open, least, counts));
    }
    count(&tree, &open, least, &mut counts);
    let mut chosen: Vec<(Key, Tree)> = counts.into_iter().filter(|(_, (n, _))| *n >= 2).map(|(k, (_, b))| (k, b)).collect();
    if chosen.is_empty() {
        return None;
    }
    chosen.sort_by(|a, b| a.0.0.len().cmp(&b.0.0.len()).then_with(|| a.0.cmp(&b.0)));
    let names: HashMap<Key, String> = chosen.iter().enumerate().map(|(i, (k, _))| (k.clone(), format!("{prefix}{}", i + 1))).collect();
    // Each subterm chosen, its family applied to its arguments.
    fn named(t: &Tree, open: &fixpt_hash::HashSet<String>, names: &HashMap<Key, String>, top: bool) -> Tree {
        let Tree::List(l) = t else { return t.clone() };
        if !top
            && let Some((key, _, args)) = skeleton(t, open)
            && let Some(n) = names.get(&key)
        {
            return match args.is_empty() {
                true => Tree::Atom(n.clone()),
                false => Tree::List(std::iter::once(Tree::Atom(n.clone())).chain(args).collect()),
            };
        }
        Tree::List(l.iter().map(|c| named(c, open, names, false)).collect())
    }
    let defs: Vec<(String, String)> = chosen
        .iter()
        .map(|(key, body)| {
            let n = &names[key];
            let mut inner = open.clone();
            inner.extend((1..=key.1.len()).map(|i| format!("§fasl-p{i}")));
            let body = named(body, &inner, &names, true).text();
            let effect = body.starts_with("(maxeff");
            let def = match (key.1.is_empty(), effect) {
                (true, true) => format!("(define-effect {n} {body})"),
                (true, false) => format!("(define-type {n} {body})"),
                (false, _) => {
                    let ps: Vec<String> = key.1.iter().enumerate().map(|(i, k)| format!("(§fasl-p{} {})", i + 1, k.kind().expect("a kind"))).collect();
                    format!("(define-type {n} (dlambda ({}) {body}))", ps.join(" "))
                }
            };
            (n.clone(), def)
        })
        .collect();
    // Each after those it names: a family is known once it is defined, so a
    // body that applies one comes after it, whatever their sizes (a `poly`'s
    // own variable is shorter than the parameter it is in a part of it).
    let at: HashMap<&str, usize> = defs.iter().enumerate().map(|(i, (n, _))| (n.as_str(), i)).collect();
    let uses: Vec<Vec<usize>> = defs
        .iter()
        .map(|(n, d)| {
            let mut found = Vec::new();
            if let Some(t) = Tree::read(d) {
                t.each_atom(&mut |a| {
                    if a != n
                        && let Some(&j) = at.get(a)
                    {
                        found.push(j);
                    }
                });
            }
            found
        })
        .collect();
    let mut order = Vec::with_capacity(defs.len());
    let mut placed = vec![false; defs.len()];
    fn place(i: usize, uses: &[Vec<usize>], placed: &mut [bool], order: &mut Vec<usize>) {
        if std::mem::replace(&mut placed[i], true) {
            return;
        }
        for &j in &uses[i] {
            place(j, uses, placed, order);
        }
        order.push(i);
    }
    for i in 0..defs.len() {
        place(i, &uses, &mut placed, &mut order);
    }
    let defs = order.into_iter().map(|i| defs[i].1.clone()).collect();
    Some((defs, named(&tree, &open, &names, false).text()))
}

#[cfg(test)]
mod tests {
    use super::factored;

    /// A type that differs between its uses only in a name bound outside
    /// it, a maker's parameter's `select` here, is one family applied to
    /// each; a closed one, a plain abbreviation; an effect, by `define-effect`.
    #[test]
    fn open_subterms_are_families_applied() {
        let text = include_str!("fasl-open-subterms.txt").trim();
        let (defs, made) = factored(text, "§fasl:", 20).expect("factored");
        let all = defs.join("\n");
        assert!(all.contains("(dlambda ((§fasl-p1 type)) (listof §fasl-p1 acyclic))"), "{all}");
        assert!(all.contains("(ref (§fasl:1 §fasl-p1) @ed)"), "{all}");
        assert!(all.contains("(define-effect"), "{all}");
        assert!(made.contains("(select m-a t)") && made.contains("(select m-b t)"), "{made}");
        assert!(!made.contains("(ref (listof"), "{made}");
    }

    /// A name bound inside the subterm itself does not keep it from being
    /// named: it is closed.
    #[test]
    fn a_subterm_binding_its_own_names_is_closed() {
        let text = "(productof (a (poly ((v type)) (subr pure (v (listof v acyclic)) v))) \
                               (b (poly ((v type)) (subr pure (v (listof v acyclic)) v))))";
        let (defs, _) = factored(text, "§fasl:", 20).expect("factored");
        assert!(defs.iter().any(|d| d.starts_with("(define-type §fasl:") && d.contains("(poly ((v type))") && !d.contains("dlambda")), "{defs:?}");
    }
}
