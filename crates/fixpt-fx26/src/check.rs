//! Checking the kernel: a type and an effect for every expression.
//!
//! The rules are KFX's (PLDI '89, p. 3), n-ary as FX-87 writes them:
//!
//! * a variable, a literal, a `lambda` and a `plambda` are pure;
//! * an application's effect is the operator's, the arguments', and the
//!   operator's latent effect, combined;
//! * a `plambda`'s body must be pure;
//! * `proj` substitutes descriptions for a `poly`'s binders.
//!
//! **Masking** is applied at every expression that combines effects —
//! application, `lambda` (whose masked body effect becomes the latent
//! effect), `let`, `letrec`, `begin`, `if`, `proj` — as FX-87's reference does
//! (`erase-effect`, called from `desc-of-begin`, `-lambda`, `-letrec`, `-app`
//! in `type-check.lisp`). The rule for each region `r` of an effect:
//!
//! * if `r` appears in the type of a free variable, everything on `r` stays;
//! * otherwise everything on `r` goes — except that when `r` appears in the
//!   result type, `(alloc r)` stays (FX-87: the cell escapes), and so do
//!   `(goto r)` and `(comefrom r)` (PLDI '89, p. 6: a control effect is masked
//!   only if the expression neither imports variables nor returns values whose
//!   types mention `r` — stricter than FX-87's rule for reads and writes, and
//!   p. 7 shows why).
//!
//! **Prompts** delimit control on their tag's region, under a condition of
//! their own: see `synth_prompt`.

use crate::ast::{Arena, Arm, ArmBind, Atom, BlobletOp, Conv, D, DVar, EArg, Effect, Exp, ExpId, Kind, Region, RegionForm, Size, Ty, TyId, Variance};
use crate::error::{FxError, R};
use crate::parse::DScope;
use fixpt_read::{Interner, Sym};
use fixpt_hash::{HashMap, HashSet};

/// `vsubr`'s declaration: generative type 0, in both checkers.
pub const VSUBR: &str = "(vsubr (e effect +) (t type -) (r type +)) (subr e ((listof t acyclic)) r)";
/// A flat array's element layout (Q6), generative type 1: what `t` is kept
/// as, a number at run time; nothing sees inside it.
/// The integers a fixed-width integer type holds, least and greatest: what
/// a literal of one may be.
pub(crate) fn fixed_range(name: &str) -> Option<(i128, i128)> {
    match name {
        "i8" => Some((i8::MIN as i128, i8::MAX as i128)),
        "u8" => Some((0, u8::MAX as i128)),
        "i32" => Some((i32::MIN as i128, i32::MAX as i128)),
        "u32" => Some((0, u32::MAX as i128)),
        "i64" => Some((i64::MIN as i128, i64::MAX as i128)),
        "u64" => Some((0, u64::MAX as i128)),
        _ => None,
    }
}

/// A datum, what a reader reads: an atom, or a pair of datums, frozen and
/// acyclic, or a vector or bytevector (TODO §51); unit among its atoms,
/// `#u`, a datum of its own (`TODO.md` §371). The same text defines it in
/// the checker written in FX-26 (`standard::standard_text`).
pub const DATUM: &str = "(oneof int f64 char bool string symbol keyword nil (pairof datum datum acyclic) vector bytevector utf8 unit)";
/// What an I/O primitive gives when it fails (`TODO.md` §84): its kind, one
/// of a fixed few as `tagcase` can check, and the system's description. A
/// value the program sees, not a failure of the run.
pub const IO_ERROR: &str = "(productof (kind (sumof (not-found unit) (permission-denied unit) (already-exists unit) (not-a-directory unit) (is-a-directory unit) (broken-pipe unit) (invalid-data unit) (other unit))) (detail string))";
/// Why `stage` made no code (`docs/research/eval.md`): its text did not
/// read as one expression, was not well formed, was refused, or (a
/// session's) is stale; why, and where in the text, in characters.
pub const STAGE_FAILURE: &str = "(productof (kind (sumof (unread unit) (malformed unit) (refused unit) (stale unit))) (message string) (start int) (end int))";
/// The types the initial environment names, before its bindings, whose
/// types name them: `datum`, what a reader reads (`docs/fx26.md`,
/// "Datums"), `io-error` and `stage-failure`.
/// In both checkers (`standard_text`).
/// A definition a session would make again (`session-redefines`): the name,
/// its type and the new one, printed, and the session's definitions that
/// name it.
pub const SESSION_REDEFINITION: &str = "(productof (name string) (old string) (new string) (users (listof string acyclic)))";
/// What a redefinition does (`session-commit!`): code staged before keeps
/// what it saw, code after sees the new; nothing is defined; or (not yet)
/// the definitions that name it checked and run again.
pub const SESSION_DECISION: &str = "(sumof (shadow unit) (refuse unit) (rerun unit))";
/// Data at region `r` (`TODO.md` §321): `DATUM`'s union, its pairs at `r`.
/// `datum` is of `(datumof acyclic)`; frozen data that may be cyclic,
/// `(datumof const)`; data that may be written, `(datumof @r)`.
pub const DATUMOF: &str = "(mu d (oneof int f64 char bool string symbol keyword nil (pairof d d r) vector bytevector utf8 unit))";
/// The standard type families, each its name, its parameters, its body.
/// In both checkers (`standard_text`), after `STANDARD_TYPES`.
pub const STANDARD_FAMILIES: [(&str, &str, &str); 1] = [("datumof", "((r region))", DATUMOF)];
pub const STANDARD_TYPES: [(&str, &str); 5] = [
    ("datum", DATUM),
    ("io-error", IO_ERROR),
    ("stage-failure", STAGE_FAILURE),
    ("session-redefinition", SESSION_REDEFINITION),
    ("session-decision", SESSION_DECISION),
];
pub const FLATLAYOUT: &str = "(flatlayout (t type)) int";
/// A flat array (`flatarrayof`, Q6), generative type 2: an array to
/// safety's analyses (its regions), opaque to anything else; its elements
/// raw at run time, as its layout says.
pub const FLATARRAYOF: &str = "(flatarrayof (t type) (r region)) (arrayof t r)";
/// `FLATARRAYOF`'s number among the generative types.
pub(crate) const FLATARRAYOF_INDEX: u32 = 2;
/// A test's narrowing of a path from a variable, `root` at binding `at`
/// (`TODO.md` §54): its steps, the regions they read through, its type
/// there, the closure depth it was found at, and whether an effect since
/// may have changed what it reads, a write to one of the regions or a
/// transfer of control (`Checker::kill_paths`).
#[derive(Clone, Debug)]
pub(crate) struct PathFact {
    pub root: Sym,
    pub at: usize,
    pub steps: Vec<crate::ast::Step>,
    pub regions: Vec<Region>,
    pub ty: TyId,
    pub depth: usize,
    pub dead: bool,
}

/// A narrowing: a variable, at its binding, the steps of a path from it
/// (none for the variable itself), the regions they read through, and its
/// type there.
pub(crate) type Narrowed = (Sym, usize, Vec<crate::ast::Step>, Vec<Region>, TyId);

/// The shapes a value may have at run time (`Checker::shape`), bit `i` the
/// `i`th, each with the standard predicate that tests for it: what a
/// union's members must differ in, and what narrows one.
pub const SHAPES: &[(&str, &str)] = &[
    ("int", "int?"),
    ("f64", "f64?"),
    ("f32", "f32?"),
    ("char", "char?"),
    ("bool", "bool?"),
    ("nil", "null?"),
    ("pair", "pair?"),
    ("string", "string?"),
    ("symbol", "symbol?"),
    ("procedure", "procedure?"),
    ("bloblet", "array?"),
    ("box", "ref?"),
    ("sum", "sum?"),
    ("product", "product?"),
    ("vector", "vector?"),
    ("bytevector", "bytevector?"),
    // A keyword, `#:name` (`docs/fx26.md`, "Keywords"): last, so that no
    // shape's number before it moved.
    ("keyword", "keyword?"),
    // UTF-8 text, `utf8` (`TODO.md` §306): after it, for the same reason.
    ("utf8", "utf8?"),
    // Unit (`TODO.md` §371), a value of its own at run time: after it.
    ("unit", "unit?"),
];
/// How a mapping compares keys `k` (Q5, `TODO.md` §317, §324), generative
/// type 3, which only `(identity-of k)` makes: at run time the keys'
/// description, a datum of integers and symbols (`fixpt_runtime::eqtable`),
/// `0` for a part by identity: `datum`'s part, which is not yet a name here.
pub const IDENTITY: &str = "(identity (k type)) (mu d (oneof int symbol nil (pairof d d acyclic)))";
/// A mapping (Q5, `TODO.md` §324), generative type 4: keys `k`, values `v`,
/// the mapping in `r`; to safety's analyses, entries of both in `r`, and
/// opaque to anything else (`fixpt_runtime::eqtable`).
pub const MAPPING: &str = "(mapping (k type) (v type) (r region)) (arrayof (pairof k v r) r)";
/// A mapping's entry for a key, or none (`TODO.md` §324), generative type
/// 24: what `mapping-update!` finds before it calls its procedure, and
/// writes after, if it is still the mapping's; to safety's analyses, as a
/// mapping, and opaque to anything else (`fixpt_runtime::eqtable::entry`).
pub const MAPPING_ENTRY: &str = "(mapping-entry (k type) (v type) (r region)) (arrayof (pairof k v r) r)";
/// A walk of a mapping's entries (`TODO.md` §324), generative type 25: made
/// in `g`, holding the mapping, in `r`, its version when the walk began, and
/// where the walk is; to safety's analyses, a pair in `g` of a mapping and an
/// integer, and opaque to anything else (`fixpt_runtime::eqtable::walk`).
pub const MAPPING_WALK: &str = "(mapping-walk (k type) (v type) (r region) (g region)) (pairof (arrayof (pairof k v r) r) int g)";
/// An ordered mapping (`TODO.md` §324), generative type 26: a mapping whose
/// walks give its entries in the order their keys were added; to safety's
/// analyses, as a mapping. `ordered-mapping->mapping` gives it as one.
pub const ORDERED_MAPPING: &str = "(ordered-mapping (k type) (v type) (r region)) (arrayof (pairof k v r) r)";
/// A socket and a listening socket (`TODO.md` §337, 7), generative types 27
/// and 28: opaque, of no region; at run time the runtime's handle, which
/// it closes once no one holds it and `sockets-reclaim!` asks
/// (`fixpt_runtime::sockets`). To safety's analyses an atom.
pub const SOCKET: &str = "socket int";
pub const LISTENER: &str = "listener int";
/// A description of how values of type `t` are printed (`TODO.md` §357),
/// generative type 29, which only `(rep-of t)` makes: at run time the
/// description (`shown.rs`), as `display` is given it; `e` the reads
/// printing through it does, of `t`'s regions, static only. Invariant in
/// `t`, so that a rep says exactly what it describes; covariant in `e`.
pub const REP: &str = "(rep (t type) (e effect +)) (mu d (oneof int symbol nil (pairof d d acyclic)))";
pub(crate) const REP_INDEX: u32 = 29;
pub(crate) const IDENTITY_INDEX: u32 = 3;
/// How data of type `t` is written as bytes (`TODO.md` §337, 3; §360),
/// generative type 30, which only a data form's materialized value makes:
/// at run time the data description (`fixpt_runtime::data`), given the
/// data forms' operations first. Invariant in `t`.
pub const DATAREP: &str = "(datarep (t type)) (mu d (oneof int symbol nil (pairof d d acyclic)))";
pub(crate) const DATAREP_INDEX: u32 = 30;
/// A suffix ref (`TODO.md` §77), generative type 5: a pointer to a flat `f`
/// in the suffix of a bloblet of type `b`, its owner, which it keeps alive.
/// To safety's analyses it is its owner (its regions, its storage); `b`
/// covariant, since the owner is only given out; at run time, tag `010`.
pub const BLOBREF: &str = "(blobref (b type +) (f flat)) b";
/// `BLOBREF`'s number among the generative types.
pub(crate) const BLOBREF_INDEX: u32 = 5;
/// A flat array, `(arrayof F n)` where a flat is wanted (`TODO.md` §77),
/// generative type 6: `n` `F`s, one after another; no value, so nothing to
/// the safety analyses.
pub const FLAT_ARRAYOF: &str = "(flat-arrayof (f flat) (n size)) int";
pub(crate) const FLAT_ARRAYOF_INDEX: u32 = 6;
/// A flat sum with a key (`TODO.md` §77), generative type 7: `w` bytes of
/// tag holding its numeric labels as they are, then the sum's variant.
pub const FLAT_KEYED: &str = "(flat-keyed (w size) (s flat)) int";
pub(crate) const FLAT_KEYED_INDEX: u32 = 7;
/// A bytevector made by a program (`TODO.md` §84), generative type 8: at
/// run time the heap's bytevector, its bytes raw; to safety's analyses an
/// array of `u8` at `r`, which its writes and reads name, and opaque to
/// anything else. A reader's bytevector, in a `datum`, is `bytevector`.
pub const BYTEVECTOROF: &str = "(bytevectorof (r region)) (arrayof u8 r)";
/// `BYTEVECTOROF`'s number among the generative types.
pub(crate) const BYTEVECTOROF_INDEX: u32 = 8;
/// An escape-only prompt tag (`TODO.md` §89), generative type 9: its
/// prompts deliver an `a`, its escapes carry an `h`, in region `r`. No
/// continuation is captured with one (`call-with-composable-continuation`
/// takes a `prompt-tag`), so its prompts bound nothing their bodies do:
/// a `prompt-tag`'s `D`, which only a captured continuation needs. To
/// safety's analyses a tag in `r`, as a `prompt-tag` is; at run time one.
pub const ESCAPE_TAG: &str = "(escape-tag (a type) (h type) (r region)) (prompt-tag a h pure r)";
pub(crate) const ESCAPE_TAG_INDEX: u32 = 9;
/// A process's address (`docs/fx26.md`, "Processes"), generative type 10:
/// the right to send an `m` to the process's mailbox, in region `r`, which
/// sending to it names (`(send r)`). To safety's analyses a reference at
/// `r`; it may be copied, and sent, freely.
pub const ADDR: &str = "(addr (m type) (r region)) (ref m r)";
pub(crate) const ADDR_INDEX: u32 = 10;
/// A process's own mailbox, as its body is given it, generative type 11:
/// the right to take an `m` from it, at `r`, the process's own place
/// (`(receive r)`). Never sent: no other process can receive for it.
pub const INBOX: &str = "(inbox (m type) (r region)) (ref m r)";
pub(crate) const INBOX_INDEX: u32 = 11;
/// A process's body, ready to spawn, generative type 12: given its
/// mailbox and its own place, both bound for it alone, it does `e` beyond
/// what it does to them. Made only by checking a `lambda` against it
/// (`Checker::process_body`), which is where what crosses into the new
/// process is checked transmissible.
pub const PROCESS: &str = "(process (m type) (e effect +)) (poly ((r place)) (subr e ((inbox m r) (place r)) unit))";
pub(crate) const PROCESS_INDEX: u32 = 12;
/// What a `pselect` waits for (`docs/fx26.md`, "`pselect`"), generative type
/// 13: some of I-cells to be filled and mailboxes to have a message, whose
/// waiting does `e`. Made only by the forms, and never sent: to safety's
/// analyses a procedure doing `e`; at run time the scheduler's list.
pub const EVENT: &str = "(event (e effect +)) (subr e () bool)";
/// A string at a region (the user's, 2026-10-28), generative type 14: at
/// run time the heap's string; to safety's analyses an array of `char` at
/// `r`, which its writes and reads name. `string` is `(stringof const)`:
/// frozen into the heap, so reading it is pure, and nothing writes it
/// (`Arena::ty` makes the one as the other; `string_as_named` matches
/// them where a `stringof`'s region is still to be found).
pub const STRINGOF: &str = "(stringof (r region)) (arrayof char r)";
pub(crate) const STRINGOF_INDEX: u32 = 14;
/// A session (`docs/research/eval.md`, "Sessions"), generative type 15:
/// definitions that last between pieces of code staged against a module of
/// type `m`, the session's state at `r`, which defining in it writes.
pub const SESSIONOF: &str = "(sessionof (m type) (r region)) (ref m r)";
pub(crate) const SESSIONOF_INDEX: u32 = 15;
/// A definition checked against a session at `r`, not yet made, generative
/// type 16: its initializer does `e` when it is (`session-commit!`).
pub const PENDING: &str = "(pending (e effect +) (r region)) (subr (maxeff e (read r)) () unit)";
/// Evidence of an effect, a region and a type, as a program runs
/// (`docs/research/eval.md`, "Evidence"), generative types 17, 18 and 19:
/// what `reify-effect`, `reify-region` and `reify-type` make of the one
/// each is given, for `stage` and `session-check` to check code against
/// where a variable names it. At run time its text. Invariant: each says
/// exactly what it is of (a bound, below, may say less).
pub const EFFECTREP: &str = "(effectrep (e effect)) string";
pub(crate) const EFFECTREP_INDEX: u32 = 17;
pub const REGIONREP: &str = "(regionrep (r region)) string";
pub(crate) const REGIONREP_INDEX: u32 = 18;
pub const TYPEREP: &str = "(typerep (t type)) string";
pub(crate) const TYPEREP_INDEX: u32 = 19;
/// A bound on an effect and a type, generative types 20 and 21: evidence
/// of at most what it is of, covariant, made of the exact evidence
/// (`effect-bound`, `type-bound`), so that evidence of less may stand for
/// more. A variable given a bound may stand only where less is safe
/// (`Checker::evidence`).
pub const EFFECTBOUND: &str = "(effectbound (e effect +)) string";
pub(crate) const EFFECTBOUND_INDEX: u32 = 20;
pub const TYPEBOUND: &str = "(typebound (t type +)) string";
pub(crate) const TYPEBOUND_INDEX: u32 = 21;
/// Views into bytes and into a string (`TODO.md` §310, the user's),
/// generative types 22 and 23: read only, at their region, `(read r)`;
/// a whole buffer is one (`(bytevectorof r) <: (bytesof r)`, `(stringof r)
/// <: (strof r)`, `VIEWS`), or a slice of one. `bytes` is `(bytesof
/// const)` and `str` `(strof const)`, as `string` is `(stringof const)`.
pub const BYTESOF: &str = "(bytesof (r region)) (arrayof u8 r)";
pub(crate) const BYTESOF_INDEX: u32 = 22;
pub const STROF: &str = "(strof (r region)) (arrayof char r)";
pub(crate) const STROF_INDEX: u32 = 23;
/// Each whole buffer's generative type and its view's: the one below the
/// other, at the same arguments (`Checker::sub_rules`, `unify`).
pub(crate) const VIEWS: [(u32, u32); 2] = [(BYTEVECTOROF_INDEX, BYTESOF_INDEX), (STRINGOF_INDEX, STROF_INDEX)];
/// The scheduler of processes and `par`, a module file built in, which the
/// forms `spawn`, `send`, `receive`, `par`, `icell-get` and `icell-put!`
/// call through the hidden global of its load (`Checker::library_type`).
pub const PROCESSES: &str = "fx26:processes.fx";
/// The standard names whose values a module file built in gives, each a
/// member of the file's load, `(with §shared:FILE name)`, typed as the
/// standard binding of its name after the prefix (`Checker::library_type`):
/// once forms only for that load (`TODO.md` §341, 3). A free reference to
/// one is written `(with #%fx name)` (`Macros::kernel_heads_written`),
/// which the parsers read so.
pub(crate) const MODULE_BINDINGS: &[(&str, &str, &str)] = &[
    ("send", PROCESSES, "%processes:"),
    ("receive", PROCESSES, "%processes:"),
    ("self", PROCESSES, "%processes:"),
    ("icell-get", PROCESSES, "%processes:"),
    ("icell-put!", PROCESSES, "%processes:"),
    ("mapping-update!", PRELUDE, "%prelude:"),
    ("session-commit!", PRELUDE, "%prelude:"),
];
/// The file of standard procedures written in FX-26 (`MODULE_BINDINGS`).
pub const PRELUDE: &str = "fx26:prelude.fx";
/// The file and type prefix of standard name `name`, if a module file built
/// in gives its value (`MODULE_BINDINGS`).
pub(crate) fn module_binding(name: &str) -> Option<(&'static str, &'static str)> {
    MODULE_BINDINGS.iter().find(|(n, ..)| *n == name).map(|(_, f, p)| (*f, *p))
}
/// The standard names only a module file built in may name: what the
/// scheduler needs of the runtime, and its procedures' types as the forms
/// see them. The runtime's part says nothing of what the tasks it is given
/// do, so a program that could name it could hide an effect.
pub(crate) fn built_in_only(name: &str) -> bool {
    // What a syscall's declaration expands into, but `%syscall-available?`
    // and `%syscall-declared?`, which only ask. And what the prelude's
    // `session-commit!` and `mapping-update!` call, a built-in module read
    // as a program's (`TODO.md` §366).
    const PRELUDE_CALLS: [&str; 5] = ["%session-ready", "%session-committed!", "%mapping-entry", "%mapping-entry-set!", "%mapping-entry-value"];
    name == "%sched" || name.starts_with("%processes:") || name.starts_with("%prelude:") || PRELUDE_CALLS.contains(&name) || (name.starts_with("%syscall") && name != "%syscall-available?" && name != "%syscall-declared?")
}
/// A scalar flat's layout (`fixpt_heap::layout::FLAT_*`), as the runtime
/// reads and writes its bytes.
pub(crate) fn flat_code(name: &str) -> Option<i64> {
    use fixpt_heap::layout::*;
    Some(match name {
        "i32" => FLAT_I32,
        "u32" => FLAT_U32,
        "i64" => FLAT_I64,
        "u64" => FLAT_U64,
        "f32" => FLAT_F32,
        "f64" => FLAT_F64,
        _ => return None,
    })
}

/// Which part of a form a typing rule's complaint is of: the form, its
/// first operand, or its second (`Checker::blobref_rule`).
#[derive(Clone, Copy, Debug)]
pub(crate) enum Blame {
    Op,
    First,
    Second,
}

/// What a `blobref` form is, by its typing rule (`Checker::blobref_rule`):
/// the types its operands after the first must have, its result's, the
/// effects it has, and what the compilers are told.
#[derive(Clone, Debug)]
pub(crate) struct BlobrefRule {
    pub rest: Vec<TyId>,
    pub result: TyId,
    pub effect: Vec<Atom>,
    pub datum: Option<Datum>,
}

/// A `define-generative`: its name, parameters, their variance, and the
/// representation, a type over the parameters.
#[derive(Clone, Debug)]
pub struct Generative {
    pub name: Sym,
    pub params: Vec<(DVar, Kind)>,
    pub variance: Vec<Variance>,
    pub rep: TyId,
    /// `#:identity-via-rep` (`TODO.md` §324): its values compare as its
    /// representation's do (`keys.rs`).
    pub via_rep: bool,
    /// `#:show "…"` (`TODO.md` §359): how a value of it prints, `#<…>`,
    /// in place of its name.
    pub show: Option<String>,
    /// A datatype's (`crate::datatypes`): its representation is its
    /// variants, a sum, which a `tagcase` takes apart.
    pub datatype: bool,
    /// Each variant's `#:invariant` (`TODO.md` §362), a datatype's, by its
    /// tag: its constructor's specification, whose `requires` it is. As its
    /// constructors are checked.
    pub invariants: Vec<(Sym, std::rc::Rc<crate::ast::Spec>)>,
    /// The constructor that makes its `#:witness`, if it has one.
    pub witness: Option<Sym>,
}

/// A binding's anchor (`Checker::name_module`), as a module type of it
/// has it: the variable, among `skolems`, bound as long as the binding; the
/// path the type is at, `m` or `m.x`; and the binding's slot in `env`, so
/// that a value of the type bound otherwise is not taken for the binding.
#[derive(Clone, Debug)]
pub(crate) struct Anchor {
    pub(crate) anchor: DVar,
    pub(crate) path: String,
    pub(crate) slot: usize,
}

/// What a type printed has of the modules' descriptions in scope
/// (`Checker::module_selects`): none, as no type is printed; wanted, not yet
/// gathered, as no part of the type has been one a `select` could name; and
/// gathered.
pub(crate) enum PrintSelects {
    Off,
    Wanted,
    Gathered(HashMap<u64, Vec<(String, TyId)>>),
}

pub struct Checker {
    pub arena: Arena,
    pub interner: Interner,
    /// Value variables in scope, innermost last.
    pub env: Bindings,
    /// Description names in scope while parsing, innermost last.
    pub(crate) dscope: Vec<(Sym, DScope)>,
    /// The region and place variables bound around what is being parsed,
    /// by expressions (not types): the order of lifetimes, by nesting.
    pub(crate) lifetimes: Vec<DVar>,
    /// The regions `letfreeze`s are freezing, innermost last, each with
    /// whether anything has written it: data never written is finite.
    pub(crate) freezing: Vec<(DVar, bool)>,
    /// Bindings of known procedures, by name and place in `env`: those a
    /// `define`, `letrec`, `define-rec`, or a `let` of a `lambda` made. A
    /// call of one runs code the checker has seen; a call of anything else
    /// might run a closure fetched from the store. By binding, not by name
    /// and type, so a parameter that shadows one is not taken for it
    /// (`docs/research/soundness-findings.md`, F1); forgotten as its scope
    /// ends (`Checker::truncate_env`).
    pub(crate) known: HashSet<(Sym, usize)>,
    /// The bindings of the recursive groups whose lambdas are being checked:
    /// a call of one of them there is recursion, and so `spin`.
    pub(crate) recursive: Vec<(Sym, TyId)>,
    pub(crate) base: HashMap<Sym, TyId>,
    pub(crate) void: TyId,
    pub(crate) int: TyId,
    pub(crate) bool_: TyId,
    pub(crate) string: TyId,
    pub(crate) unit: TyId,
    pub(crate) char_: TyId,
    pub(crate) f64_: TyId,
    pub(crate) symbol: TyId,
    /// Each type a `define-type` (or `define-datatype`) named that mentions
    /// no variable (`closed_data`): substitution leaves it itself, so that it
    /// keeps its name in what is shown. `datum` is one.
    pub(crate) closed_named: crate::ast::TySet,
    /// What a substitution can change of each type, by its id, once known
    /// (`subst_leaves`, `TODO.md` §178): the description variables in it,
    /// sorted. Only of a type with none of [`FV_SELECT`] and the others in
    /// it, which may come to hold more.
    pub(crate) fv_memo: Vec<Option<std::rc::Rc<[DVar]>>>,
    /// How deep in abbreviation expansions parsing is, to stop one that
    /// mentions itself.
    pub(crate) expanding: u32,
    /// The type families being expanded, each with the descriptions given
    /// it and the slot its type will fill: a use inside with the same
    /// descriptions is that slot, a knot (regular recursion).
    pub(crate) knots: Vec<(Sym, Vec<crate::parse::FamilyArg>, TyId)>,
    /// While the REPL asks what goes where the cursor is
    /// (`Checker::describe_hole`), the names the hole is read as; `None`
    /// otherwise, so that no program ever sees a hole.
    pub(crate) holes: Option<crate::top::Holes>,
    /// What the hole was found to want, once checking reached it.
    pub(crate) hole_hint: Option<String>,
    /// Why each member of a recursive group that may not end may not: said
    /// when its declared type leaves out `spin`.
    pub(crate) spin_why: Vec<((Sym, TyId), String)>,
    /// Each wait masking or freezing dropped, leaving `spin`: where, and
    /// why that may not end, said when a declared type around it leaves
    /// out `spin` (`declared_error`; `TODO.md` §224).
    pub(crate) waits_spun: Vec<(fixpt_read::Span, String)>,
    /// Of each binding of a recursive group with an `allof`, for each
    /// member (one for a binding of no `allof`), whether a call of it at
    /// that member may not end (`termination_by_member`, noted by
    /// `termination`): a call says `spin` only for the members it fits
    /// that may not.
    pub(crate) member_spins: HashMap<(Sym, TyId), Vec<bool>>,
    /// The macros defined (`crate::macros`), as the forms are read.
    pub(crate) macros: crate::macros::Macros,
    /// Expressions taken as one member of their union's type while a call
    /// is taken apart by an argument that is no variable (rule 5): each as
    /// that member wherever it is synthesized, or checked as a call.
    pub(crate) pinned: Vec<(ExpId, TyId)>,
    /// The regions each type mentions (`regions_in`), kept for types with
    /// no inference slot unsolved in them, which cannot change: masking
    /// asks for those of every free variable at each node, and a module
    /// given to a file has a signature's worth of entries
    /// (`TODO.md` §68). Forgotten when the arena is reset.
    pub(crate) regions_memo: std::cell::RefCell<crate::ast::TyMap<std::rc::Rc<[Region]>>>,
    /// Each description function applied, by the function and what it was
    /// given (`kinds::app_key`): what it reduced to, made once and shared,
    /// as the checker written in FX-26 shares it by interning (a `.fasl`'s
    /// families, `fasl::factored`, are applied where each was written out).
    pub(crate) fun_apps: HashMap<(TyId, Vec<crate::kinds::AppArg>), D>,
    /// Set by `regions_walk` on meeting an unsolved slot: what it found
    /// may change, so it is not kept.
    pub(crate) regions_open: std::cell::Cell<bool>,
    /// Every `define-generative`, by number.
    pub(crate) generatives: Vec<Generative>,
    /// A module's abstract type declared `#:identity-via-rep`, as each
    /// binding names it (`m..t`, or the module's own while it is checked):
    /// the type its values compare as (`keys.rs`, `TODO.md` §324).
    pub(crate) keyed: HashMap<DVar, TyId>,
    /// Each value materialized's quote of its datum, by its node
    /// (`shown.rs`): made once, so that a body checked under each member of
    /// an `allof`, its code facts put back between, notes one quote.
    pub(crate) shown_quotes: HashMap<ExpId, ExpId>,
    /// Each `Exp::Materialize` of no type written, the type its call tells
    /// it, while it is checked (`told_argument`, `TODO.md` §360).
    pub(crate) told_materialize: HashMap<ExpId, TyId>,
    /// The generative types whose insides the definition being checked may
    /// see: its own `up-name` and `down-name`.
    pub(crate) transparent: Vec<u32>,
    /// The definition checked last, if it saw inside a generative type, as
    /// its conversion or its constructor: what it defines is no more than
    /// its body and its type say (`Session::run_checked_in`).
    pub(crate) saw_inside: Option<Sym>,
    /// The definitions still to come that may see inside a generative type.
    /// Each whether it is a conversion, the identity (`conversions`), or a
    /// datatype's constructor.
    pub(crate) inside: Vec<(Sym, u32, bool)>,
    /// The generative datatypes of the modules being checked, each an
    /// abstract type's variable, and its representation (`datatype_rep`).
    pub(crate) datatypes: Vec<(DVar, TyId)>,
    /// The bindings of generative types' conversions, which are the
    /// identity: size-change looks through them.
    pub(crate) conversions: Vec<(Sym, TyId)>,
    /// The lemmas proved so far (`crate::lemma`), which subtyping uses
    /// when its rules alone do not relate two types.
    pub(crate) lemmas: Vec<crate::lemma::Lemma>,
    /// The lemma a `proves` type being read states, for the definition it
    /// declares.
    pub(crate) pending_lemma: Option<crate::lemma::Lemma>,
    /// Whether the next type read may be `(->* (param …) result)`, under
    /// any `poly`s: a definition's signature, its effect found (`top.rs`).
    pub(crate) arrow_star: bool,
    /// The types read from `->*`: a `letrec` or `define-rec` binding at one
    /// has its effect found (`arrow_star_group`).
    pub(crate) arrow_star_tys: crate::ast::TySet,
    /// The variables `acyclic?` has just found acyclic, in the branch where
    /// it did: each by name and by which binding it is (its place in `env`).
    pub(crate) certified: Vec<(Sym, usize)>,
    /// The same for `nat?`: the variables it has just found no less than 0.
    pub(crate) certified_nats: Vec<(Sym, usize)>,
    /// The same for `length-is?`: each variable, its binding, and the
    /// length it was found to have.
    pub(crate) certified_lengths: Vec<(Sym, usize, Size)>,
    /// The variables a test has narrowed, in the branch where it did: each
    /// by name and binding, and its type there (`null?`'s `else`: a pair
    /// that may be `nil`, now one that is not). `docs/research/
    /// logical-types.md`, L0.
    pub(crate) narrowed: Vec<(Sym, usize, TyId)>,
    /// What tests have narrowed paths from variables to (`(car x)`,
    /// `(extract p l)`; `TODO.md` §54), while nothing since may have changed
    /// what they read (`Checker::kill_paths`).
    pub(crate) path_narrowed: Vec<PathFact>,
    /// How many closures' bodies are being checked: a path's fact holds
    /// only in the body it was found in, since a closure may run later.
    pub(crate) closure_depth: usize,
    /// Unions read with a member not yet known, a recursive type's own
    /// name, and where: checked once it is (`Checker::union_of`).
    /// Whether each is an `anyof`.
    pub(crate) pending_unions: Vec<(TyId, fixpt_read::Span, bool)>,
    /// How many more times the subtype question being asked may split a
    /// type at a field to show it below a union (`SPLIT_BUDGET`).
    pub(crate) splits_left: usize,
    /// While a `lambda` is checked against each member of an `allof`, one
    /// per `allof`, innermost last: the `tagcase` arms a member's type
    /// rules out, skipped (`logical-types.md` §8.5, rule 2).
    pub(crate) dead_arms: Vec<DeadArms>,
    /// Whether `unify` is inside a pair's contents, which are invariant: a
    /// binder solved already takes what it meets there, if the two are
    /// related, since nothing else will check (`infer.rs`, `unify`).
    pub(crate) unify_exact: bool,
    /// Whether `unify` is bounding its binders from above: matching what is
    /// expected of a call's result, flipped inside a subroutine's
    /// parameters (`infer.rs`, `Bounds`).
    pub(crate) unify_upper: bool,
    /// A call checked against a type, and its own type there, the last one
    /// checked: what an argument checked against an upper bound bounds its
    /// binders by from below (`infer.rs`, `instantiate`).
    pub(crate) checked_call: Option<(ExpId, TyId)>,
    /// The sizes given to `nat` variables of no known size, innermost last
    /// (`Checker::name_nat`).
    pub(crate) skolems: Vec<DVar>,
    /// Of those, the lengths given to arrays that run to the end of the
    /// suffix (`TODO.md` §77): each means just what `finite` does there.
    pub(crate) to_end_sizes: HashSet<DVar>,
    /// Of those, the ones made for a module's abstract types as it was
    /// bound (`Checker::name_module`): not forgotten, but kept from leaving.
    pub(crate) module_vars: HashSet<DVar>,
    /// Each binding's module type that holds a module with abstract types,
    /// and each a path bound reaches (`Checker::name_module`,
    /// `Checker::kept_here`): its binding's anchor. Read only where a path
    /// starts, at a variable, and only if that variable is the binding
    /// (`Checker::path_base`).
    pub(crate) module_anchors: HashMap<TyId, Anchor>,
    /// The abstract types of each module a path from a binding reaches,
    /// by the binding's anchor and the path, made when it is first read.
    pub(crate) module_paths: HashMap<(DVar, String), Vec<DVar>>,
    /// Of each anchor, those variables: bound as long as it, so held to
    /// its scope where it ends (`Checker::anchored`).
    pub(crate) anchored_vars: HashMap<DVar, Vec<DVar>>,
    /// Of each path from a binding made, by its anchor and the path, its
    /// members' names from the binding, `[m-base]` of `env.m-base`; and of
    /// each of its variables, those and its type's name, `([m-base], t)`:
    /// what a dependent procedure's type says of a parameter's, `(select
    /// (with $k m-base) t)` (`Ty::ParamSel`).
    pub(crate) path_steps: HashMap<(DVar, String), Vec<Sym>>,
    pub(crate) path_members: HashMap<DVar, (Vec<Sym>, Sym)>,
    /// The description-function variables that are a module's abstract
    /// type constructors, whose representations no one outside can see:
    /// what is given to one is kept, cautiously, everywhere (`knot_in`).
    pub(crate) abstract_funs: HashSet<DVar>,
    /// Each `(select m e)` read as an effect: a variable of kind effect,
    /// one for each, which `resolve_selects` replaces by module `m`'s
    /// effect `e` (`crate::modules`).
    pub(crate) effect_selects: Vec<((Sym, Sym), DVar)>,
    /// Each effect variable an effect name in a `with` body was read as
    /// (`Parser::with_effect_selected`), not shared as `effect_selects`'
    /// others are: what the name meant outside, if anything, should the
    /// module not give it.
    pub(crate) with_effect_fallback: HashMap<DVar, Option<Effect>>,
    /// While a `moduleof` is shown: its descriptions' names, each naming
    /// what it describes in the components after it (`unparse`).
    pub(crate) print_names: std::cell::RefCell<Vec<(Sym, TyId)>>,
    /// Whether types print with no name at all, every one written out:
    /// for `type-at`, which puts names back by what they print as
    /// (Heist's, `FIXPT-CHANGES.md` F3).
    pub(crate) print_expanded: std::cell::Cell<bool>,
    /// While it prints so: the depths of the nodes a cycle came back to.
    pub(crate) print_cycles: std::cell::RefCell<HashSet<usize>>,
    /// While a `.fasl`'s type is printed (`crate::fasl`): each variable
    /// printed as the text it maps to (an abstract type of a file loaded,
    /// as a `select` of its load), and no name in scope used for a type,
    /// which where the type is read back may not be.
    pub(crate) print_for_fasl: std::cell::RefCell<Option<HashMap<DVar, String>>>,
    /// While the types of a `.fasl`'s uses are compared (`fasl_selects`):
    /// what `print_for_fasl` starts from, each abstract type of a module a
    /// global holds named, made once rather than at each type printed.
    pub(crate) fasl_selects: std::cell::RefCell<Option<HashMap<DVar, String>>>,
    /// While a module type's components are printed: each of its abstract
    /// types by its label, as its binder says, not the variable's own name
    /// (`m..t`, once a variable's module is opened), so that the type reads
    /// back (`stage`'s, `TODO.md` §201; `k-var-shown`, the FX-26 checker's).
    pub(crate) print_abs: std::cell::RefCell<HashMap<DVar, String>>,
    /// A digest of `fasl_selects`, while it is set: what the digests made
    /// under it (`fasl_digests`) are kept by, with their types.
    pub(crate) fasl_selects_key: std::cell::Cell<u64>,
    /// The digests of types `fasl_use_digest` made, by type and the
    /// `select`s they were made under: a type a global or an abbreviation
    /// has, its definition checked, is not changed after, and every file a
    /// program loads asks again of the same ones.
    pub(crate) fasl_digests: std::cell::RefCell<HashMap<(TyId, u64), u64>>,
    /// While a type with a cycle is printed: each node it reaches printed as
    /// its class's first, the classes those of the type's minimal graph, so
    /// that a type prints as itself however it was written or made (the
    /// user's: a type is a semantic object). And while those classes are
    /// found, each node's own part printed alone, its types `·`.
    pub(crate) print_canon: std::cell::RefCell<Option<crate::ast::TyMap<TyId>>>,
    pub(crate) print_shallow: std::cell::Cell<bool>,
    /// While it prints so: how many procedure types the one printing is in;
    /// the outermost names its parameters where a type in it selects from
    /// one, `(%p.1 : T)`, as `(select $1 t)` would not read back.
    pub(crate) print_subrs: std::cell::Cell<usize>,
    /// While it prints so a maker's result (`fasl_made`): the names of its
    /// `lambda`'s parameters, by which `(select $k t)` is printed.
    pub(crate) print_params: std::cell::RefCell<Option<Vec<String>>>,
    /// And each description of a parameter's module, as it selects it,
    /// `(select m t)`, by its node.
    pub(crate) print_tys: std::cell::RefCell<crate::ast::TyMap<String>>,
    /// While a program's `.fasl` prints so: the type abbreviations that may
    /// name a type (the file's own and the standard ones), and those that
    /// did, which the `.fasl` keeps with what each is.
    pub(crate) print_aliases: std::cell::RefCell<Option<(Vec<Sym>, Vec<Sym>)>>,
    /// While a type is printed: the descriptions of the modules bound in
    /// scope, each by its `select`, for a type of their structure to be
    /// named so (`Checker::module_selects`), by a shape key (`shape_key`).
    pub(crate) print_selects: std::cell::RefCell<PrintSelects>,
    /// The global whose definition's line is printed: its own module's
    /// descriptions are not named by its `select`.
    pub(crate) print_self: std::cell::Cell<Option<Sym>>,
    /// Whether two types are being shown apart ([`Checker::show_apart`]):
    /// each description variable printed as a mark, named after.
    pub(crate) show_marks: std::cell::Cell<bool>,
    /// While a type's `select`s are resolved: its nodes that lead to none,
    /// each kept as itself rather than rebuilt (`resolve_selects`), so that
    /// what the type shares with others, a named type, it still shares.
    pub(crate) subst_keep: Option<crate::ast::TySet>,
    /// While a type's `select`s are resolved (`Checker::resolve_selects`):
    /// what each is; empty otherwise.
    pub(crate) select_map: HashMap<(Sym, Sym), TyId>,
    /// While a dependent procedure's parameters are given (`Checker::
    /// instantiate_params`): what each `(select $k t)` is; empty otherwise.
    pub(crate) param_map: HashMap<ParamKey, TyId>,
    /// What each `(select x t)` of a `moduleof`'s earlier member is, by the
    /// member's number, as `subst` puts it (`Checker::instantiate_members`).
    pub(crate) member_map: HashMap<(usize, Sym), TyId>,
    /// The program's convention (set by [`Checker::with_convention`]):
    /// what a subroutine type that names none has, and what a convention
    /// nothing solves defaults to
    /// (`docs/research/native-conventions.md`). Cellular unless asked.
    pub conv_default: Conv,
    /// What the branches being checked have learned about sizes
    /// (`crate::sizes`).
    pub(crate) size_facts: Vec<crate::sizes::SizeFact>,
    /// How many regions the top-level form being checked has made up, for
    /// naming the next; and the definition it is, which names them
    /// (`fresh_region_named`, TODO §305).
    pub(crate) fresh_regions: u32,
    pub(crate) fresh_scope: Option<String>,
    /// How many entries of `env` are the initial environment's.
    pub(crate) standard_len: usize,
    /// The operator of the application being checked, past any `proj` or
    /// `the`: where a second-class standard operation may be named.
    pub(crate) operator_at: Option<ExpId>,
    /// How many description names the standard environment has.
    pub(crate) standard_dscope: usize,
    /// While a module read from a file is checked (`load-module`, M7): the
    /// bindings, and the description names, past the standard ones and
    /// before it, which it may not see.
    pub(crate) hidden: Option<((usize, usize), (usize, usize))>,
    /// Where the top-level form being checked began, the environment's and
    /// the description names' lengths then: what is bound past them, the
    /// form binds (`toplevel_hidden`).
    pub(crate) form_began: Option<(usize, usize)>,
    /// The names the `with`s of expressions being parsed bind their
    /// modules to, innermost last, which `#%opened` names
    /// (`parse_with_form`).
    pub(crate) opened: Vec<Sym>,
    /// Each file loaded, by its path (`input:` before a `load-input`'s),
    /// and the hidden global its one value is (`§shared:…`): every load of
    /// a path is that value (`TODO.md` §68), made once, purely.
    pub(crate) shared_loads: HashMap<String, Sym>,
    /// Each file loaded, by its hidden global: what a `.fasl` of it keeps,
    /// and the `.fasl` it was read from, if it was (`crate::fasl`).
    pub shared_files: HashMap<Sym, crate::fasl::SharedFile>,
    /// For each file being read now, the innermost last, the loads it
    /// makes: a `.fasl`'s `dep`s.
    pub(crate) reading_deps: Vec<Vec<(String, bool, Sym)>>,
    /// Whether a load reads a fresh `.fasl` beside its file rather than the
    /// file (a driver's setting: one that gives the hidden global its value).
    pub fasls: bool,
    /// What a `.fasl` stale for a reason that says it is not as a build
    /// left it is answered (`fasl::Staleness::Suspicious`): refused, by
    /// default (the user's, 2026-11-18), or its file read from source
    /// (`FIXPT_STALE_FASL=source`, or a driver's setting).
    pub suspicious_fasl: crate::fasl::StaleAnswer,
    /// Each `.fasl` a load found and did not use, and why: for a driver to
    /// say, as Larceny's `require` does.
    pub fasl_notes: Vec<String>,
    /// The files being read now, by key, each with its path as its load
    /// wrote it, the outermost first: a load of one of them is a cycle
    /// (`TODO.md` §71).
    pub(crate) loading: Vec<(String, String)>,
    /// How many modules being read have `include`s (`TODO.md` §69): in
    /// one, a type name nothing else defines is the modules included's,
    /// `(select §include t)`, found when they are typed.
    pub(crate) include_scope: usize,
    /// How many expressions among the items of the module being read have
    /// been made hidden definitions (`§run-N`, `parse_module_items`).
    pub(crate) run_items: usize,
    /// How many `with` bodies are being read (`Parser::with_types_of`):
    /// where none is, no type name is looked for among `with`s' modules.
    pub(crate) with_depth: usize,
    /// Those globals: seen from a loaded file, which sees no other.
    pub(crate) shared_globals: HashSet<Sym>,
    /// Whether the code checked is staged (`stage.rs`), the modules of the
    /// files it loads made as it is staged: reading one, a value made
    /// before the code and never changed, is not the code's effect.
    pub(crate) staged: bool,
    /// The hidden globals' definitions made since the form being checked
    /// began, to run before it (`top_defining`; a driver calling `top`
    /// takes them).
    pub hoisted: Vec<(crate::top::Top, crate::heap_syn::Form)>,
    /// Modules read from files: each one's path and text, and the file id
    /// its spans have.
    pub(crate) loaded: HashMap<ExpId, (String, String, fixpt_read::FileId)>,
    /// How deep the module files built in being checked are
    /// (`built_in_only`'s names are seen only there).
    pub(crate) in_built_in: usize,
    /// Each file read, by its id: where it is loaded (in the file that
    /// loads it), its path as written and its text; for an error in it to
    /// say each file on the way out to the program (`TODO.md` §73).
    pub(crate) load_sites: HashMap<fixpt_read::FileId, (fixpt_read::Span, String, std::rc::Rc<str>)>,
    /// How many module files have been read: the next one's number, in the
    /// order they are begun, a file a loaded file loads after it, as the
    /// driver supplies them to the parser written in FX-26 (`syn.rs`).
    pub(crate) files_read: u32,
    /// Each top-level name defined as `(load-module "path")` so far, its
    /// path as written, or as an instance of the file, `((proj
    /// (load-module "path") arg …))`, with whether it is one
    /// (`binding-shapes.md`, step 4 (c)): what `(import-with-syntax name)`
    /// reads the macros of (`import_file_macros`). And how many files have
    /// been read so, each a file id of its own, apart from the loads'.
    pub(crate) load_defs: HashMap<Sym, (String, bool)>,
    pub(crate) macro_files: u32,
    /// Where a `load-module`'s relative path is from: the program's own
    /// directory, when it was read from a file; else the current one.
    pub base_dir: Option<std::path::PathBuf>,
    /// While a program's types are declared ahead (`declare_ahead`), each
    /// abbreviation's slot, made before any is read so that they may name
    /// each other in any order; and those filled, to check once all are.
    pub(crate) ahead: Vec<(Sym, TyId)>,
    pub(crate) ahead_filled: Vec<(TyId, fixpt_read::Span)>,
    /// The globals whose binding a procedure found transmissible reads
    /// (`processes.rs`'s `crossing_atom_in`), relied on to hold what may
    /// cross: each definition of one, now or later, must (`relied_defined`).
    /// Noted where transmissibility is asked, which reads the checker
    /// alone, so in a cell; put back with a form refused.
    pub(crate) relied: std::cell::RefCell<Vec<Sym>>,
    /// What checking proved about each expression, for lowering to carry.
    pub facts: NodeFacts,
    /// While a module's order is checked (`crate::modorder`): each earlier
    /// item whose value is a module as written, and that module's values,
    /// which a `with` of it not yet checked binds.
    pub(crate) hazard_modules: Vec<(Sym, Vec<Sym>)>,
    /// While a module is ordered (`crate::modorder`), the names its items
    /// define: a `with` of a module in scope that is none of them (a
    /// `lambda`'s parameter, the module a converted file is given) binds
    /// that module's values' names.
    pub(crate) hazard_items: Vec<Sym>,
    /// Mask at every expression, as the rules say. Off only to observe an
    /// effect *before* masking, which is what some of the paper's claims are
    /// about.
    pub masking: bool,
    /// Globals broken by an incompatible redefinition of one they use
    /// (`Fx26Session`'s redefinition): by name, the index in `env` of the
    /// binding broken, and why. A use of it is an error until the name is
    /// defined again.
    pub(crate) broken: HashMap<Sym, (usize, String)>,
    /// The definitions checked so far, oldest first, each the latest of its
    /// names: what a redefinition finds the users of a name in
    /// (`Checker::top_defining`).
    pub(crate) defs: crate::top::Defs,
    /// Whether a redefinition that makes a new global leaves the
    /// definitions that use the name as they are, out of date, instead of
    /// checking them again (`Checker::top_defining`): what the REPL asks
    /// for, re-running them when told (`,rerun-outdated`).
    pub defer_reruns: bool,
    /// Whether this program is a runtime's, whose driver was told so
    /// (`--syscalls`): it may declare syscalls, as a module file built in
    /// may (`docs/research/syscalls.md`, "Containment").
    pub syscalls: bool,
    /// The definitions out of date (`defer_reruns`): each one's names, and
    /// the names it uses that were defined again since, at new globals.
    pub(crate) outdated: Vec<(Vec<Sym>, Vec<Sym>)>,
    /// Whether naming a global reads its binding, `(read (globals g))`, in
    /// the effect of the code that names it: on, as the language says; off
    /// in a runtime's session (`sessions.rs`), whose steps' types say they
    /// read the session.
    pub globals_effects: bool,
    /// Whether to keep the operand types of standard operations
    /// instantiated (`NodeFacts::operand_types`): for measuring what types
    /// discharge (`crate::debts`); off, as it costs every check.
    pub record_operands: bool,
    /// Whether to keep each expression's type (`NodeFacts::types`) and
    /// each lambda's free variables' (`NodeFacts::frees`), for typed
    /// cellular code's certificates; off, as it costs every check.
    pub record_types: bool,
    /// Which of the code a build leaves out is kept (`tempest.rs`).
    pub(crate) kept: crate::tempest::Kept,
    /// Whether any code may name what such code keeps: that of a program
    /// checked already, its specifications now checked as it runs
    /// (`spec_tests.rs`).
    pub(crate) marked_open: bool,
    /// Whether any region read was named as a test's own or a proof's
    /// (`tempest.rs`): till one is, no variable's type is looked in for one.
    pub(crate) marked_regions: std::cell::Cell<bool>,
    /// While a chain of `plambda`s (or `poly`s) is checked, with
    /// `record_types`: the binder levels the next in it is under.
    pub(crate) poly_chain: HashMap<ExpId, Vec<Vec<(DVar, Kind)>>>,
    /// The expression `instantiate_against` is about to instantiate, for
    /// `NodeFacts::value_insts`.
    pub(crate) inst_for: Option<ExpId>,
    /// Where in `env` the globals are: the bindings top-level definitions
    /// made.
    pub(crate) global_slots: HashSet<usize>,
    /// The `env` slots of a module's items checked before the rest
    /// (`crate::modorder::early_modules`): bound once for all of the module,
    /// so that a `select` of one is linked to what it names, as a global's
    /// is (`link_global_select`).
    pub(crate) fixed_slots: HashSet<usize>,
}

/// A lambda's signature, for typed cellular code
/// (`docs/research/typed-cellular-code.md`): its parameters and its free
/// What one member's check of an `allof`'s lambda found inside it: each
/// expression's type and instantiations, which the word's type notes and
/// operations are made of at that member (`NodeFacts::lambda_variants`).
#[derive(Clone, Debug, Default)]
pub struct MemberFacts {
    pub types: HashMap<ExpId, TyId>,
    pub insts: HashMap<ExpId, Vec<D>>,
    pub value_insts: HashMap<ExpId, Vec<D>>,
    pub proj_args: HashMap<ExpId, Vec<D>>,
}

/// variables by name, with their types (a free variable's where the lambda
/// is made, narrowings included), its result's type and its latent effect.
#[derive(Clone, Debug)]
pub struct LambdaSig {
    pub params: Vec<(Sym, TyId)>,
    pub frees: Vec<(Sym, TyId)>,
    pub result: TyId,
    pub effect: Effect,
    /// Each parameter's type as bound in the body (`name_nat`: a `nat`'s
    /// size named, an array's length, a module's abstract types), with the
    /// variables that opened, fresh.
    pub inside: Vec<(TyId, Vec<DVar>)>,
    /// The specification it was checked against, if any: for the
    /// verifier to prove of its word.
    pub spec: Option<std::rc::Rc<crate::ast::Spec>>,
}

/// What checking proved about expressions, keyed by expression. Lowering
/// turns these into `%fx-note` claims (`crate::lower`).
#[derive(Clone, Debug, Default)]
pub struct NodeFacts {
    /// Each expression's effect, after masking.
    pub effects: HashMap<ExpId, Effect>,
    /// Each expression's type: what it synthesised, or what it was checked
    /// against. For typed cellular code's certificates
    /// (`docs/research/typed-cellular-code.md`): a word's signature, and
    /// the assertions at its branch targets. With `record_types`.
    pub types: HashMap<ExpId, TyId>,
    /// Each lambda's signature, by its body (as the compilers make its word
    /// from its body): its word's precondition and postcondition. With
    /// `record_types`.
    pub lambdas: HashMap<ExpId, LambdaSig>,
    /// Of an `allof`'s lambda, and each inside it, by body: the signature
    /// at each member, as the member's check left it, for the verifier of
    /// typed cellular code to verify its word at each.
    pub lambda_variants: HashMap<ExpId, Vec<(LambdaSig, std::rc::Rc<MemberFacts>)>>,
    /// Each lambda that is a polymorphic value (a `plambda`'s, or one
    /// checked against a `poly`), by its body: the binders its signature's
    /// types are under, a level for each `poly`, outermost first. With
    /// `record_types`.
    pub generalized: HashMap<ExpId, Vec<Vec<(DVar, Kind)>>>,
    /// Each expression, not a `plambda` nor a `lambda`, checked against a
    /// `poly` (`(the code base)`, `base` a global of a `poly` type): the
    /// binders its value is generalized over, a level for each `poly`,
    /// outermost first; its value instantiated at them inside
    /// (`value_insts`). With `record_types`, for the verifier
    /// (`Cert::gens`).
    pub gen_values: HashMap<ExpId, Vec<Vec<(DVar, Kind)>>>,
    /// Each call of a polymorphic operator: what its binders were
    /// instantiated at, in order (`Checker::binders_of`), as checking found
    /// them. With `record_types`.
    pub insts: HashMap<ExpId, Vec<D>>,
    /// Each polymorphic value used, not called, at a type of no binders:
    /// what its binders were instantiated at, by the expression. With
    /// `record_types`.
    pub value_insts: HashMap<ExpId, Vec<D>>,
    /// Each `proj`: the descriptions it gives, as checking took them,
    /// each as its binder's kind takes it and its `select`s resolved
    /// (`synth_node_proj`), where the module that resolves them is in
    /// scope: a module file's `§include` is not, where its words are
    /// verified (Heist's `fx26-surprises.md`, entry 50). With
    /// `record_types`, for the verifier (`%proj`).
    pub proj_args: HashMap<ExpId, Vec<D>>,
    /// Each module made: its own type, every value it makes and its own
    /// abstract types, before it is taken as any other. With
    /// `record_types`.
    pub module_own: HashMap<ExpId, TyId>,
    /// Each generative datatype a module defines: its abstract type's
    /// variable, and its representation (`Checker::datatypes`, which holds
    /// them only as the module is checked). With `record_types`, for the
    /// verifier.
    pub datatypes: Vec<(DVar, TyId)>,
    /// Each module made: the type of the product its items make, a value
    /// each (an `include`'s, the module included), which its own type's
    /// values are picked from (`reshaped`'s paths). With `record_types`.
    pub module_raw: HashMap<ExpId, TyId>,
    /// Each module whose type takes in another's abstract types (`include`,
    /// `extend`): each fresh abstract type, with the type it is packed with,
    /// its witness. With `record_types`.
    pub packs: HashMap<ExpId, Vec<(DVar, TyId)>>,
    /// Each module given where a type of fewer values, or another order, is
    /// wanted (`reshaped`): the type of the values picked, as the module
    /// given has them, which is within the type wanted (`Checker::reshape`).
    /// With `record_types`.
    pub reshape_chosen: HashMap<ExpId, TyId>,
    /// Each `let` binding opened as it is bound (`name_nat`: an array's
    /// length named, a module's abstract types), by its init: its type as
    /// bound, and the variables opened. With `record_types`.
    pub let_opened: HashMap<ExpId, (TyId, Vec<DVar>)>,
    /// Each `with`'s member module opened as it is bound (`with_as`, as a
    /// `let`'s is, `TODO.md` §308), by the `with`: its place among the
    /// values the `with` binds (`with_vals`), its type as bound, and the
    /// variables opened. With `record_types`.
    pub with_opened: HashMap<ExpId, Vec<(usize, TyId, Vec<DVar>)>>,
    /// Each top-level definition's global as it is bound, by its
    /// expression: its type as the program's globals have it, a module's
    /// abstract types named for that binding (`a..t`). A name defined again
    /// at another type is a new global, of a type of its own, which its
    /// cell is certified at, not the name's last. Always kept.
    pub defined: HashMap<ExpId, TyId>,
    /// A module's abstract type's conversions, `up-t` and `down-t`, each
    /// the identity on the representation, by its lambda's body: the type
    /// it is bound at, from the representation to the abstract type or
    /// back. With `record_types`.
    pub conversions: HashMap<ExpId, TyId>,
    /// With `record_operands`, each application of a polymorphic standard
    /// operation: its arguments' types where instantiating it synthesised
    /// them (`crate::debts`, `TODO.md` §86).
    pub operand_types: HashMap<ExpId, Vec<Option<TyId>>>,
    /// Each `blobref-index` whose index the facts in scope show within the
    /// array's length (`TODO.md` §77, N5c): a `(nat i)` with `i < n`, `n`
    /// a literal or the array's own named length. Its check is then
    /// needless, and its debt discharged (`crate::debts`).
    pub in_bounds: HashSet<ExpId>,
    /// Applications whose operator is a standard binding, by name. The
    /// initial environment cannot be assigned, so the operator is known.
    pub standard_operator: HashMap<ExpId, Sym>,
    /// Expressions that allocate, where masking removed every allocation
    /// and the value is first-order data (`Checker::first_order`): nothing
    /// they allocate outlives them.
    pub no_escape: HashSet<ExpId>,
    /// What each operation takes that only the types say (`Datum`): an
    /// `extract`'s field, a blobref operation's layout, size or length.
    pub datum: HashMap<ExpId, Datum>,
    /// Procedures converted to another convention, by the checker or by
    /// `(convention C e)`: the convention each is converted to, how many
    /// arguments the procedure takes, and whether it is converted out of
    /// the other state (`Conv::Held`, `TODO.md` §352).
    pub converted: HashMap<ExpId, (Conv, usize, bool)>,
    /// The expressions whose effect masking changed (`Checker::mask`): the
    /// compilers say where each one's cells are, for the cells' verifier.
    pub masked: HashSet<ExpId>,
    /// Applications of `apply` whose list is at `acyclic`: the variadic
    /// procedure may have that list itself, since nothing can write it.
    /// Every other `apply` copies its list.
    pub apply_shares: HashSet<ExpId>,
    /// Each call's callee's convention, as its type says it
    /// (`NodeFacts::call_conv`): what the call is compiled in; by the
    /// call's operator.
    pub call_convs: HashMap<ExpId, Conv>,
    /// Each top-level definition's value whose type is a list in a frozen
    /// region (`acyclic`, `const`): data nothing writes, which the
    /// compilers may make once, as constant data, where it is made of
    /// literals (`TODO.md` §44).
    pub frozen_defines: HashSet<ExpId>,
    /// Each `(with #%fx n)` where `n` is the standard binding anyway, with
    /// its body, the variable `n`: the compilers read it as that `n`
    /// (`Compiler::exp_at`), as the FX-26 compiler, given the fact -502,
    /// does (`c-plain-fx`; `TODO.md` §46). And each `tempest` or `ghost` not
    /// kept, with the `#u` it is read as (`tempest.rs`).
    pub fx_plain: HashMap<ExpId, ExpId>,
    /// Each `equal?` whose operands' types say how their values compare
    /// (`TODO.md` §326, 3): the comparison it runs as (`EqualAs`). Where
    /// two checks of it find two, the call is `equal?`: a body checked
    /// under each member of an `allof` keeps what every member found
    /// (`NodeFacts::note_equal`). `None`: as `equal?`. Each `eqv?` too, as
    /// its witness's description says (`Checker::eqv_as`): `None`, as
    /// itself.
    pub equal_as: HashMap<ExpId, Option<EqualAs>>,
    /// Each `with`'s module's values its body names, each with its
    /// position in the module, in order: what lowering and the compilers
    /// bind.
    pub with_vals: HashMap<ExpId, Vec<(Sym, usize)>>,
    /// Each `stage`'s code: the module's type, the effect and the type it
    /// is checked at, printed whole (`Checker::staged_text`), which the
    /// lowering gives `%fx26-stage-lowered` with it, and the evidence of the
    /// variables they name; a `reify-…`'s, what it is of.
    pub staged: HashMap<ExpId, Staged>,
    /// Modules given where a type with fewer values, or the same in
    /// another order, is wanted: for each value the wanted type has, its
    /// position in the module given. Made into a module of that layout.
    /// A position may be a path (`Pick::Path`): value `j` of the module
    /// that is value `k` of the one given, as `(extend e0 e1)` takes its
    /// values from the two it holds (`TODO.md` §69).
    pub reshaped: HashMap<ExpId, Vec<Pick>>,
    /// What `reshaped` held for an expression before `Checker::expect`
    /// first reshaped it (an `extend`'s positions, or none): what a
    /// reshape of it checked again is made onto, not the reshape itself.
    pub reshape_bases: HashMap<ExpId, Option<Vec<Pick>>>,
    /// Of the quotes `shown` gives, each `eqv?`'s witness (`n-eqv-plan`
    /// at it): one no program sees, which the compilers make its
    /// plan (`fixpt_runtime::eqtable::plan_of`, `TODO.md` §325). An
    /// `(identity-of T)`'s is a value a program may show, so it stays its
    /// description, on every machine alike.
    pub eqv_plans: HashSet<ExpId>,
    /// Each value materialized (`Exp::Materialize`, `TODO.md` §357, §358,
    /// §360), which no program writes: what it is made of, a rep's how
    /// values of its type print (`shown.rs`), an identity's how keys
    /// compare, a data description's how data is held (`keys.rs`). Written
    /// out for the compiler written in FX-26 (`n-shown`), and the quote of
    /// it, which every Rust compiler runs the node as, `(%identity-of 'd)`.
    pub shown: HashMap<ExpId, (Vec<crate::keys::KeyTok>, ExpId)>,
}

/// The facts the compilers read of each expression (`rust_facts.rs`), but
/// its effect: what one body checked against each member of an `allof`
/// must be found alike under every member, to be compiled once
/// (`docs/research/logical-types.md` §8.5, rule 3).
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum CodeFact {
    Datum(Datum),
    Converted(Conv, usize, bool),
    ApplyShares,
    FrozenDefine,
    FxPlain(ExpId),
    CallConv(Conv),
    WithVals(Vec<(Sym, usize)>),
    Reshaped(Vec<Pick>),
    EqualAs(Option<EqualAs>),
    EqvPlan,
    Shown(Vec<crate::keys::KeyTok>, ExpId),
}

/// What an `equal?` runs as, by its operands' types (`TODO.md` §326, 3):
/// where every value of one operand's type is a fixnum, a character, a
/// boolean, unit, `nil` or a symbol, each one object equal to itself
/// alone, `eq?`; where both are `int`s, `=` (by value, bignums too, as
/// `equal?` compares exact numbers); both strings, `string=?`; both
/// `utf8`, `utf8=?`; both bytevectors, `bytevector=?` (by contents, as
/// `equal?` compares them). A `string` is a whole buffer, never a view
/// (`VIEWS`: the view's type is above it). As the FX-26 checker's
/// `k-equal-as` finds it; its code, `n-equal`'s.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EqualAs {
    Eq = 1,
    Int = 2,
    String = 3,
    Utf8 = 4,
    Bytevector = 5,
}

impl EqualAs {
    /// The standard operation `equal?` runs as, of `k` (`None`: itself).
    pub fn name_of(k: Option<EqualAs>) -> &'static str {
        k.map_or("equal?", EqualAs::name)
    }
    /// The standard operation it is.
    pub fn name(self) -> &'static str {
        match self {
            EqualAs::Eq => "eq?",
            EqualAs::Int => "=",
            EqualAs::String => "string=?",
            EqualAs::Utf8 => "utf8=?",
            EqualAs::Bytevector => "bytevector=?",
        }
    }
    pub fn of_code(k: i64) -> Option<EqualAs> {
        [EqualAs::Eq, EqualAs::Int, EqualAs::String, EqualAs::Utf8, EqualAs::Bytevector].into_iter().find(|x| *x as i64 == k)
    }
}

impl NodeFacts {
    /// Each code fact, by its expression and kind.
    pub(crate) fn code_facts(&self) -> HashMap<(ExpId, u8), CodeFact> {
        let mut out = HashMap::default();
        out.extend(self.datum.iter().map(|(e, d)| ((*e, 0), CodeFact::Datum(*d))));
        out.extend(self.converted.iter().map(|(e, (c, n, h))| ((*e, 1), CodeFact::Converted(*c, *n, *h))));
        out.extend(self.apply_shares.iter().map(|e| ((*e, 2), CodeFact::ApplyShares)));
        out.extend(self.frozen_defines.iter().map(|e| ((*e, 3), CodeFact::FrozenDefine)));
        out.extend(self.fx_plain.iter().map(|(e, x)| ((*e, 4), CodeFact::FxPlain(*x))));
        out.extend(self.call_convs.iter().map(|(e, c)| ((*e, 5), CodeFact::CallConv(*c))));
        out.extend(self.with_vals.iter().map(|(e, v)| ((*e, 6), CodeFact::WithVals(v.clone()))));
        out.extend(self.reshaped.iter().map(|(e, v)| ((*e, 7), CodeFact::Reshaped(v.clone()))));
        out.extend(self.equal_as.iter().map(|(e, k)| ((*e, EQUAL_AS_KIND), CodeFact::EqualAs(*k))));
        out.extend(self.eqv_plans.iter().map(|e| ((*e, 10), CodeFact::EqvPlan)));
        out.extend(self.shown.iter().map(|(e, (d, q))| ((*e, 11), CodeFact::Shown(d.clone(), *q))));
        out
    }

    /// The code facts as they were (`CodeSaved`), those since forgotten.
    pub(crate) fn code_saved(&self) -> CodeSaved {
        CodeSaved {
            datum: self.datum.clone(),
            converted: self.converted.clone(),
            apply_shares: self.apply_shares.clone(),
            frozen_defines: self.frozen_defines.clone(),
            fx_plain: self.fx_plain.clone(),
            call_convs: self.call_convs.clone(),
            with_vals: self.with_vals.clone(),
            reshaped: self.reshaped.clone(),
            reshape_bases: self.reshape_bases.clone(),
            equal_as: self.equal_as.clone(),
            eqv_plans: self.eqv_plans.clone(),
            shown: self.shown.clone(),
        }
    }

    /// The same, but the facts of expressions `inside` holds of.
    pub(crate) fn code_saved_but(&self, inside: impl Fn(ExpId) -> bool) -> CodeSaved {
        let mut s = self.code_saved();
        s.datum.retain(|x, _| !inside(*x));
        s.converted.retain(|x, _| !inside(*x));
        s.apply_shares.retain(|x| !inside(*x));
        s.frozen_defines.retain(|x| !inside(*x));
        s.fx_plain.retain(|x, _| !inside(*x));
        s.call_convs.retain(|x, _| !inside(*x));
        s.with_vals.retain(|x, _| !inside(*x));
        s.reshaped.retain(|x, _| !inside(*x));
        s.reshape_bases.retain(|x, _| !inside(*x));
        s.equal_as.retain(|x, _| !inside(*x));
        s.eqv_plans.retain(|x| !inside(*x));
        s.shown.retain(|x, _| !inside(*x));
        s
    }

    pub(crate) fn code_put_back(&mut self, saved: &CodeSaved) {
        let s = saved.clone();
        (self.datum, self.converted, self.apply_shares, self.frozen_defines) = (s.datum, s.converted, s.apply_shares, s.frozen_defines);
        (self.fx_plain, self.call_convs, self.with_vals, self.reshaped) = (s.fx_plain, s.call_convs, s.with_vals, s.reshaped);
        (self.reshape_bases, self.equal_as, self.eqv_plans) = (s.reshape_bases, s.equal_as, s.eqv_plans);
        self.shown = s.shown;
    }
}

/// The `tagcase` arms and `if` branches skipped while one `lambda` is
/// checked against each member of an `allof` (`Checker::dead_arms`).
#[derive(Default)]
pub(crate) struct DeadArms {
    /// How many members there are, and which is being checked.
    pub(crate) members: usize,
    pub(crate) at: usize,
    /// Each `if`'s branch (0, its `then`; 1, its `else`), with the members
    /// that skipped it: one that every member before the last skipped is
    /// checked under the last, so that its code has facts, and its errors
    /// are what they would be.
    pub(crate) branches: HashMap<(ExpId, u8), HashSet<usize>>,
    /// Each, by its `tagcase` and place, with how many members skipped it
    /// and the error it would have been: one skipped under every member is
    /// that error.
    pub(crate) counts: HashMap<(ExpId, usize), (usize, FxError)>,
    /// Those of the member being checked: what it did not check, so has no
    /// facts of, each with all that is in it.
    pub(crate) now: Vec<ExpId>,
}

impl NodeFacts {
    /// A code fact put in its table (`code_facts`'s).
    pub(crate) fn code_insert(&mut self, (e, _): (ExpId, u8), fact: CodeFact) {
        match fact {
            CodeFact::Datum(d) => _ = self.datum.insert(e, d),
            CodeFact::Converted(c, n, h) => _ = self.converted.insert(e, (c, n, h)),
            CodeFact::ApplyShares => _ = self.apply_shares.insert(e),
            CodeFact::FrozenDefine => _ = self.frozen_defines.insert(e),
            CodeFact::FxPlain(x) => _ = self.fx_plain.insert(e, x),
            CodeFact::CallConv(c) => _ = self.call_convs.insert(e, c),
            CodeFact::WithVals(v) => _ = self.with_vals.insert(e, v),
            CodeFact::Reshaped(v) => _ = self.reshaped.insert(e, v),
            CodeFact::EqualAs(k) => self.note_equal(e, k),
            CodeFact::EqvPlan => _ = self.eqv_plans.insert(e),
            CodeFact::Shown(d, q) => _ = self.shown.insert(e, (d, q)),
        }
    }

    /// `equal?` `e` found to run as `k` (`None`: as itself), with what
    /// was found of it before: where two differ, as itself, for good.
    pub(crate) fn note_equal(&mut self, e: ExpId, k: Option<EqualAs>) {
        let met = match self.equal_as.get(&e) {
            Some(j) if *j != k => None,
            _ => k,
        };
        self.equal_as.insert(e, met);
    }
}

/// The code facts of `NodeFacts`, kept to be put back.
#[derive(Clone)]
pub(crate) struct CodeSaved {
    datum: HashMap<ExpId, Datum>,
    converted: HashMap<ExpId, (Conv, usize, bool)>,
    apply_shares: HashSet<ExpId>,
    frozen_defines: HashSet<ExpId>,
    fx_plain: HashMap<ExpId, ExpId>,
    call_convs: HashMap<ExpId, Conv>,
    with_vals: HashMap<ExpId, Vec<(Sym, usize)>>,
    reshaped: HashMap<ExpId, Vec<Pick>>,
    reshape_bases: HashMap<ExpId, Option<Vec<Pick>>>,
    equal_as: HashMap<ExpId, Option<EqualAs>>,
    eqv_plans: HashSet<ExpId>,
    shown: HashMap<ExpId, (Vec<crate::keys::KeyTok>, ExpId)>,
}

/// The kind of code fact `equal_as`'s are (`NodeFacts::code_facts`): one
/// two members of an `allof` may find otherwise, each keeping what it
/// found, as `note_equal` puts them together; not compared.
pub(crate) const EQUAL_AS_KIND: u8 = 9;

/// Where a reshaped module's value is taken from (`NodeFacts::reshaped`;
/// the front end written in FX-26's `k-pick`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pick {
    /// Value `k` of the module given.
    Value(usize),
    /// Value `j` of the module that is value `k` of the one given.
    Path(usize, usize),
}

impl Pick {
    /// Its steps: value `k`, then, a path's, value `j` of that.
    pub fn steps(self) -> (usize, Option<usize>) {
        match self {
            Pick::Value(k) => (k, None),
            Pick::Path(k, j) => (k, Some(j)),
        }
    }
}

/// What the checker found an operation takes, which only the types say,
/// told the compilers (`Facts::datum`; the front end written in FX-26's
/// `k-datum`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Datum {
    /// An `extract`'s field, by position.
    Field(usize),
    /// An `extract` of a blobref to a flat product's field: its offset in
    /// bytes (`TODO.md` §77).
    BlobrefField(usize),
    /// A blobref's scalar's or flat sum's layout, by its code.
    Layout(usize),
    /// A flat array's length (`layout::FLAT_TO_THE_END` if it runs to the
    /// end of the suffix) and element size.
    Array { n: i64, size: usize },
    /// The bytes a new blobref's flat takes.
    Fits(usize),
    /// A field `placing-in` would make in its place (`BlobletOp::PlacedField`)
    /// made in the heap: the type it is checked against is the heap's.
    InHeap,
}

impl Datum {
    /// The operand a blobref operation's primitive takes for it: the
    /// layout's code, the size, or the array's (`layout::array_operand`).
    pub fn operand(self) -> i64 {
        match self {
            Datum::Field(i) | Datum::BlobrefField(i) | Datum::Layout(i) | Datum::Fits(i) => i as i64,
            Datum::Array { n, size } => fixpt_heap::layout::array_operand(n, size as i64),
            Datum::InHeap => 0,
        }
    }
}

impl NodeFacts {
    /// [`Datum::operand`] of what `e` takes, if the checker found it.
    pub fn operand(&self, e: ExpId) -> Option<i64> {
        self.datum.get(&e).map(|d| d.operand())
    }
}

impl NodeFacts {
    /// Forget everything about expressions from `first` on.
    pub(crate) fn forget_from(&mut self, first: u32) {
        self.effects.retain(|e, _| e.0 < first);
        self.standard_operator.retain(|e, _| e.0 < first);
        self.no_escape.retain(|e| e.0 < first);
        self.datum.retain(|e, _| e.0 < first);
        self.with_vals.retain(|e, _| e.0 < first);
        self.staged.retain(|e, _| e.0 < first);
        self.reshaped.retain(|e, _| e.0 < first);
        self.converted.retain(|e, _| e.0 < first);
        self.masked.retain(|e| e.0 < first);
        self.apply_shares.retain(|e| e.0 < first);
        self.call_convs.retain(|e, _| e.0 < first);
        self.frozen_defines.retain(|e| e.0 < first);
        self.fx_plain.retain(|e, _| e.0 < first);
        self.equal_as.retain(|e, _| e.0 < first);
    }

    /// Whether `e`'s value is changed as it is given: converted to a
    /// convention, or a module reshaped.
    pub fn changed(&self, e: ExpId) -> bool {
        self.converted.contains_key(&e) || self.reshaped.contains_key(&e)
    }

    /// The convention the call whose operator is `e` is compiled in: its
    /// callee's, `cellular` or `native`, called as that; or `fx`, where its
    /// type says `fx` or a convention binder, or nothing was noted, which
    /// looks at the callee's kind (`docs/research/native-conventions.md`).
    pub fn call_conv(&self, e: ExpId) -> Conv {
        match self.call_convs.get(&e) {
            Some(Conv::Cellular) => Conv::Cellular,
            Some(Conv::Native) => Conv::Native,
            _ => Conv::Fx,
        }
    }

    /// What the compilers give `%fx26-convert` for `e`'s conversion
    /// (`fixpt_runtime::runtime::convert`): its arity times `ARITY`, plus
    /// what it is made. None if nothing is done at run time: a conversion
    /// to `fx` or to a binder from the program's own state. Out of the
    /// other state, always an adapter: to `fx` as to `native`.
    pub fn conversion_code(&self, e: ExpId) -> Option<i64> {
        use fixpt_runtime::runtime::convert;
        let &(to, n, held) = self.converted.get(&e)?;
        let to = match (held, to) {
            (false, Conv::Cellular) => convert::CELLULAR,
            (false, Conv::Native) => convert::NATIVE,
            (false, Conv::Held) => convert::HELD,
            (true, Conv::Cellular) => convert::HELD_TO_CELLULAR,
            (true, _) => convert::HELD_TO_NATIVE,
            _ => return None,
        };
        Some(convert::ARITY * n as i64 + to)
    }
}

/// What checking an expression found.
#[derive(Clone, Debug)]
pub struct Checked {
    pub ty: TyId,
    pub effect: Effect,
    /// The expression checked, for lowering.
    pub exp: ExpId,
}

/// Where a checker's syntax is: a heap of its own, made of these names, its
/// interner's, when first wanted; or its session's heap, lent to it.
enum Home<'h> {
    Own(fixpt_memmgmt::names::Owner),
    Session(&'h mut fixpt_heap::Heap),
}

impl Default for Checker {
    fn default() -> Checker {
        Checker::new()
    }
}

thread_local! {
    /// While `mask` walks an expression (`free_into_in`), each `(with
    /// #%toplevel n)` (`true`) and `(with #%fx n)` (`false`) in it: the
    /// bindings they name, whose types' regions the expression sees, as a
    /// name's type is not (another may bind the name where it is used).
    /// Of the thread, not the checker: the walk is pure, so no other
    /// `mask` runs inside it; and a field would make every checker, and
    /// the frames that hold one, larger (`tests/stack.rs`).
    static NAMED_REFS: std::cell::RefCell<Option<Vec<(bool, Sym)>>> = const { std::cell::RefCell::new(None) };
}

/// `f`, with `world`'s syntax lent ([`Checker::syn`]).
fn lending<T>(world: &std::rc::Rc<std::cell::RefCell<crate::macros::SynWorld>>, f: impl FnOnce() -> T) -> T {
    if world.borrow().lending {
        return f();
    }
    assert!(!world.borrow().session, "a session's checker's syntax is in the session's heap, which its caller lends (`Fx26Session::checking`)");
    // Another checker's syntax may be lent (this one run inside it: a
    // procedural macro's transformer's session, a verifier's check): this
    // lending hides it until it ends, and neither heap collects the
    // other's. What must not happen, a lending of this checker's inside its
    // own with its macros taken out (`std::mem::take`, a world of their
    // own), nothing does: no code it runs with them taken comes back here.
    let (mut heap, mut syms) = {
        let mut w = world.borrow_mut();
        w.lending = true;
        // Of the checker's names, its interner's (`Checker::with_convention`).
        let heap = w.heap.take().unwrap_or_else(|| Box::new(fixpt_heap::Heap::unfixed_with_names(w.names.take().expect("a checker's names, which its syntax heap is made with"))));
        (heap, std::mem::take(&mut w.syms))
    };
    if heap.collection_due() {
        heap.collect_due(&mut []);
    }
    let r = crate::heap_syn::with_syntax(&mut heap, &mut syms, f);
    let mut w = world.borrow_mut();
    (w.lending, w.heap, w.syms) = (false, Some(heap), syms);
    r
}

impl Checker {
    /// `f`, where syntax may be read and made (`crate::heap_syn`): the
    /// checker's heap and its symbols' table lent to it, unless they are
    /// lent already (a call inside one). Before the outermost, a collection
    /// if one is due: no syntax is held then but by handles (`Kept`).
    pub(crate) fn syn<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        // The macros' (`Withs::world`), which a copy of them put back
        // shares: their handles are into its heap.
        let world = self.macros.withs.world.clone();
        lending(&world, || f(self))
    }

    /// [`Checker::syn`], for what only reads the checker.
    pub(crate) fn syn_ref<T>(&self, f: impl FnOnce(&Self) -> T) -> T {
        lending(&self.macros.withs.world, || f(self))
    }

    /// [`Checker::syn_ref`], where `heap` is the one code is compiled into:
    /// a session's checker's syntax is in it, lent here ([`with_heap`]);
    /// another's in its own, and `heap` not lent.
    ///
    /// [`with_heap`]: Checker::with_heap
    pub(crate) fn syn_in<T>(&self, heap: &mut fixpt_heap::Heap, f: impl FnOnce(&Self) -> T) -> T {
        let world = &self.macros.withs.world;
        let (lent, session) = {
            let w = world.borrow();
            (w.lending, w.session)
        };
        if lent || !session {
            return lending(world, || f(self));
        }
        let mut syms = {
            let mut w = world.borrow_mut();
            w.lending = true;
            std::mem::take(&mut w.syms)
        };
        let r = crate::heap_syn::with_syntax(heap, &mut syms, || f(self));
        let mut w = world.borrow_mut();
        (w.lending, w.syms) = (false, syms);
        r
    }

    /// Whether this checker's syntax is lent now (inside [`Checker::syn`]
    /// or [`Checker::with_heap`]).
    pub(crate) fn syntax_lent(&self) -> bool {
        self.macros.withs.world.borrow().lending
    }

    /// `f`, with `heap`, its session's, lent for this checker's syntax
    /// ([`Checker::in_session_heap`]); unless it is lent already (a call
    /// inside one). No collection here: the session's own come at its
    /// safepoints, and find what is kept through its global (`Kept`).
    pub fn with_heap<T>(&mut self, heap: &mut fixpt_heap::Heap, f: impl FnOnce(&mut Self) -> T) -> T {
        let world = self.macros.withs.world.clone();
        let mut syms = {
            let mut w = world.borrow_mut();
            if w.lending {
                drop(w);
                return f(self);
            }
            assert!(w.session, "a checker of its own heap");
            w.lending = true;
            std::mem::take(&mut w.syms)
        };
        let r = crate::heap_syn::with_syntax(heap, &mut syms, || f(self));
        let mut w = world.borrow_mut();
        (w.lending, w.syms) = (false, syms);
        r
    }

    /// [`Checker::with_heap`] of `rt`'s heap, `rt` lent with it, so that
    /// a procedural macro's transformer runs in `rt`, between the checker's
    /// uses of its syntax (`heap_syn::with_syntax_in`).
    pub fn with_runtime<T>(&mut self, rt: &mut fixpt_runtime::Runtime, f: impl FnOnce(&mut Self) -> T) -> T {
        let world = self.macros.withs.world.clone();
        let mut syms = {
            let mut w = world.borrow_mut();
            if w.lending {
                drop(w);
                return f(self);
            }
            assert!(w.session, "a checker of its own heap");
            w.lending = true;
            std::mem::take(&mut w.syms)
        };
        let r = crate::heap_syn::with_syntax_in(rt, &mut syms, || f(self));
        let mut w = world.borrow_mut();
        (w.lending, w.syms) = (false, syms);
        r
    }

    /// `f` of this checker, a session's, with `rt`'s heap lent for its
    /// syntax and `rt` with it ([`Checker::with_runtime`]), given to `f` to
    /// keep or drop: a fresh checker of the session's (`Fx26Session::fresh`).
    pub fn in_runtime<T>(self, rt: &mut fixpt_runtime::Runtime, f: impl FnOnce(Checker) -> T) -> T {
        let world = self.macros.withs.world.clone();
        let mut syms = {
            let mut w = world.borrow_mut();
            assert!(w.session && !w.lending, "a session's checker, its syntax not lent");
            w.lending = true;
            std::mem::take(&mut w.syms)
        };
        let r = crate::heap_syn::with_syntax_in(rt, &mut syms, || f(self));
        let mut w = world.borrow_mut();
        (w.lending, w.syms) = (false, syms);
        r
    }

    /// Its syntax held from now on in a vector of its own in the heap it is
    /// lent (`heap_syn::SymTable::with_own_kept`), which its user lets go
    /// whole when it is done (`heap_syn::kept_release`): that vector's id.
    /// Before any of its syntax is held.
    pub fn own_kept(&mut self) -> u32 {
        let mut w = self.macros.withs.world.borrow_mut();
        assert!(!w.lending, "not while its syntax is lent");
        w.syms = crate::heap_syn::SymTable::with_own_kept();
        w.syms.kept_id()
    }

    /// A checker with the initial environment of `crate::standard`.
    pub fn new() -> Checker {
        Checker::with_convention(Conv::Cellular)
    }

    /// A checker whose program's convention is `conv`: every subroutine
    /// type that names none has it, the standard environment's included
    /// (a `nativecc` machine's).
    pub fn with_convention(conv: Conv) -> Checker {
        // Its names made first, its syntax heap made of them when first
        // wanted: a symbol of its syntax its `Sym` by its number.
        let names = fixpt_memmgmt::names::Owner::new();
        let interner = Interner::of_names(&names);
        Checker::with_interner(conv, interner, Home::Own(names))
    }

    /// [`with_convention`](Checker::with_convention), its syntax in `heap`,
    /// its session's, from the start, and its interner of `heap`'s names:
    /// so that what it reads and expands is the session's to hand to the
    /// front end written in FX-26 as it is (`docs/research/heap-syntax.md`),
    /// and a symbol of `heap`'s is its `Sym` by its number. The session
    /// lends `heap` around each later use ([`Checker::with_heap`]).
    pub fn in_heap(conv: Conv, heap: &mut fixpt_heap::Heap) -> Checker {
        let interner = Interner::of_names(heap.names());
        Checker::with_interner(conv, interner, Home::Session(heap))
    }

    fn with_interner(conv: Conv, interner: Interner, home: Home) -> Checker {
        let mut interner = interner;
        let mut arena = Arena::default();
        let mut base = HashMap::default();
        let mut basic = |name: &str| {
            let sym = interner.intern(name);
            let t = arena.ty(Ty::Base(sym));
            base.insert(sym, t);
            t
        };
        let int = basic("int");
        let bool_ = basic("bool");
        let string = basic("string");
        let unit = basic("unit");
        let char_ = basic("char");
        // Where the opaque `datum` was until `datum` became a union
        // (`DATUM`): kept, unnamed, so that type ids agree with
        // `check-types.fx`'s.
        basic("§datum");
        // A symbol: interned, so compared by identity, and immutable.
        let symbol = basic("symbol");
        // Cellular code, for the compiler written in FX-26: a word (`tword`,
        // since the reader has a `word` of its own), a cell of one, and a
        // global's cell. Opaque; made by the `wcell-` and
        // `make-` constants and checked when a word is made.
        basic("tword");
        basic("wcell");
        basic("wglobal");
        // The fixed-width integers: an `i32` or `u32` is the fixnum it stands
        // for, an `i64` or `u64` the exact integer (PLAN.md, Q2 b). After
        // the others, in the order `check-types.fx` makes them: type ids agree.
        for fixed in ["i32", "u32", "i64", "u64"] {
            basic(fixed);
        }
        // IEEE binary64 and binary32 (`docs/fx26.md`, "Floats"): a boxed
        // flonum, and an immediate of its own.
        let f64_ = basic("f64");
        basic("f32");
        let void = arena.ty(Ty::Void);
        // A Scheme vector and bytevector, as a reader makes them in a datum:
        // opaque, each a shape of its own.
        // Then `i8` and `u8` (`TODO.md` §84), the fixnums they stand for, as
        // an `i32` is: last, so no type made before them moved.
        for name in ["vector", "bytevector", "i8", "u8"] {
            let sym = interner.intern(name);
            base.insert(sym, arena.ty(Ty::Base(sym)));
        }
        // A keyword, `#:name`: interned, compared by identity, immutable.
        // Last, so no type made before it moved.
        let sym = interner.intern("keyword");
        base.insert(sym, arena.ty(Ty::Base(sym)));
        // UTF-8 text (`TODO.md` §306): frozen, its own layout.
        let sym = interner.intern("utf8");
        base.insert(sym, arena.ty(Ty::Base(sym)));
        // Views (`TODO.md` §310): `bytes`, `(bytesof const)`, and `str`,
        // `(strof const)`, as `string` is `(stringof const)`. Last, so no
        // type made before them moved.
        for name in ["bytes", "str"] {
            let sym = interner.intern(name);
            base.insert(sym, arena.ty(Ty::Base(sym)));
        }
        let mut c = Checker {
            arena,
            interner,
            env: Bindings::default(),
            dscope: Vec::new(),
            lifetimes: Vec::new(),
            freezing: Vec::new(),
            known: HashSet::default(),
            recursive: Vec::new(),
            base,
            void,
            int,
            bool_,
            string,
            unit,
            char_,
            f64_,
            symbol,
            closed_named: Default::default(),
            fv_memo: Vec::new(),
            expanding: 0,
            knots: Vec::new(),
            holes: None,
            hole_hint: None,
            spin_why: Vec::new(),
            waits_spun: Vec::new(),
            member_spins: HashMap::default(),
            macros: Default::default(),
            pinned: Vec::new(),
            regions_memo: std::cell::RefCell::new(Default::default()),
            fun_apps: HashMap::default(),
            regions_open: std::cell::Cell::new(false),
            generatives: Vec::new(),
            keyed: HashMap::default(),
            shown_quotes: HashMap::default(),
            told_materialize: HashMap::default(),
            transparent: Vec::new(),
            saw_inside: None,
            inside: Vec::new(),
            conversions: Vec::new(),
            datatypes: Vec::new(),
            lemmas: Vec::new(),
            pending_lemma: None,
            arrow_star: false,
            arrow_star_tys: Default::default(),
            certified: Vec::new(),
            certified_nats: Vec::new(),
            certified_lengths: Vec::new(),
            narrowed: Vec::new(),
            path_narrowed: Vec::new(),
            closure_depth: 0,
            pending_unions: Vec::new(),
            splits_left: SPLIT_BUDGET,
            dead_arms: Vec::new(),
            unify_exact: false,
            unify_upper: false,
            checked_call: None,
            size_facts: Vec::new(),
            skolems: Vec::new(),
            to_end_sizes: HashSet::default(),
            module_vars: HashSet::default(),
            module_anchors: HashMap::default(),
            module_paths: HashMap::default(),
            anchored_vars: HashMap::default(),
            path_steps: HashMap::default(),
            path_members: HashMap::default(),
            abstract_funs: HashSet::default(),
            effect_selects: Vec::new(),
            with_effect_fallback: HashMap::default(),
            print_names: std::cell::RefCell::new(Vec::new()),
            print_expanded: std::cell::Cell::new(false),
            print_for_fasl: std::cell::RefCell::new(None),
            fasl_selects: std::cell::RefCell::new(None),
            print_abs: std::cell::RefCell::new(HashMap::default()),
            fasl_selects_key: std::cell::Cell::new(0),
            fasl_digests: std::cell::RefCell::new(HashMap::default()),
            print_canon: std::cell::RefCell::new(None),
            print_shallow: std::cell::Cell::new(false),
            print_subrs: std::cell::Cell::new(0),
            print_params: std::cell::RefCell::new(None),
            print_tys: std::cell::RefCell::new(Default::default()),
            print_aliases: std::cell::RefCell::new(None),
            print_selects: std::cell::RefCell::new(PrintSelects::Off),
            print_self: std::cell::Cell::new(None),
            print_cycles: std::cell::RefCell::new(HashSet::default()),
            show_marks: std::cell::Cell::new(false),
            subst_keep: None,
            select_map: HashMap::default(),
            param_map: HashMap::default(),
            member_map: HashMap::default(),
            conv_default: conv,
            fresh_regions: 0,
            fresh_scope: None,
            standard_len: 0,
            operator_at: None,
            standard_dscope: 0,
            hidden: None,
            form_began: None,
            opened: Vec::new(),
            shared_loads: HashMap::default(),
            shared_files: HashMap::default(),
            reading_deps: Vec::new(),
            fasls: false,
            suspicious_fasl: crate::fasl::StaleAnswer::from_env(),
            fasl_notes: Vec::new(),
            loading: Vec::new(),
            include_scope: 0,
            run_items: 0,
            with_depth: 0,
            shared_globals: HashSet::default(),
            staged: false,
            hoisted: Vec::new(),
            loaded: HashMap::default(),
            in_built_in: 0,
            load_sites: HashMap::default(),
            files_read: 0,
            load_defs: HashMap::default(),
            macro_files: 0,
            base_dir: None,
            ahead: Vec::new(),
            relied: Default::default(),
            ahead_filled: Vec::new(),
            facts: NodeFacts::default(),
            hazard_modules: Vec::new(),
            hazard_items: Vec::new(),
            masking: true,
            broken: HashMap::default(),
            defs: Default::default(),
            defer_reruns: false,
            syscalls: false,
            outdated: Vec::new(),
            globals_effects: true,
            record_operands: false,
            record_types: false,
            kept: crate::tempest::Kept::None,
            marked_open: false,
            marked_regions: std::cell::Cell::new(false),
            poly_chain: HashMap::default(),
            inst_for: None,
            global_slots: HashSet::default(),
            fixed_slots: HashSet::default(),
        };
        match home {
            Home::Own(names) => {
                c.macros.withs.world.borrow_mut().names = Some(names);
                c.standard();
            }
            Home::Session(heap) => {
                let mut syms = {
                    let mut w = c.macros.withs.world.borrow_mut();
                    (w.session, w.lending) = (true, true);
                    std::mem::take(&mut w.syms)
                };
                crate::heap_syn::with_syntax(heap, &mut syms, || c.standard());
                let mut w = c.macros.withs.world.borrow_mut();
                (w.lending, w.syms) = (false, syms);
            }
        }
        c
    }

    /// The standard environment's types and bindings, with its syntax lent
    /// or a heap of its own to lend.
    fn standard(&mut self) {
        let c = self;
        // FX-87's variadic procedure type, `(vsubr E T R)`: the first
        // generative type, in both checkers, whose insides nothing sees
        // (no `up-` or `down-`: a `vsubr` is called with its arguments, not
        // their list). `vlambda` makes one; `apply` calls one on a list.
        c.arena.frozen_bases = vec![
            (STRINGOF_INDEX, c.interner.intern("string")),
            (BYTEVECTOROF_INDEX, c.interner.intern("bytevector")),
            (BYTESOF_INDEX, c.interner.intern("bytes")),
            (STROF_INDEX, c.interner.intern("str")),
        ];
        for decl in [VSUBR, FLATLAYOUT, FLATARRAYOF, IDENTITY, MAPPING, BLOBREF, FLAT_ARRAYOF, FLAT_KEYED, BYTEVECTOROF, ESCAPE_TAG, ADDR, INBOX, PROCESS, EVENT, STRINGOF, SESSIONOF, PENDING, EFFECTREP, REGIONREP, TYPEREP, EFFECTBOUND, TYPEBOUND, BYTESOF, STROF, MAPPING_ENTRY, MAPPING_WALK, ORDERED_MAPPING, SOCKET, LISTENER, REP, DATAREP] {
            c.syn(|c| {
                let forms = c.read(decl).expect("reads");
                c.define_generative(&forms[0], &forms[1]).unwrap_or_else(|e| panic!("`{decl}` is wrong: {e}"));
            });
        }
        for (name, text) in STANDARD_TYPES {
            c.syn(|c| {
                let forms = c.read(text).expect("reads");
                let sym = c.interner.intern(name);
                c.define_type(sym, &forms[0], forms[0].span()).unwrap_or_else(|e| panic!("`{name}` is wrong: {e}"));
            });
        }
        for (name, params, body) in STANDARD_FAMILIES {
            c.syn(|c| {
                let ps = c.read(params).expect("reads");
                let sym = c.interner.intern(name);
                let body = crate::parse::FamilyBody::Text(body);
                c.define_type_family(sym, &ps[0], body).unwrap_or_else(|e| panic!("`{name}` is wrong: {e}"));
            });
        }
        for (name, ty) in crate::standard::ENTRIES {
            c.bind(name, ty).unwrap_or_else(|e| panic!("the standard type of `{name}` is wrong: {e}"));
        }
        c.standard_len = c.env.len();
        c.standard_dscope = c.dscope.len();
    }

    /// `text` read as it is, nothing expanded, as file 0's, with syntax lent
    /// (`syn`).
    pub(crate) fn read_plain(&mut self, text: &str) -> R<Vec<crate::heap_syn::Syn>> {
        self.read(text)
    }

    /// `text` read, as file 0's, with syntax lent (`syn`).
    fn read(&mut self, text: &str) -> R<Vec<crate::heap_syn::Syn>> {
        crate::heap_syn::read_syn_side(text, &mut self.interner).map_err(|e| FxError::at(e.span, e.message))
    }

    /// Bind `name` to a value of the type written `ty` — how the initial
    /// environment is built, and how a test supplies an example's free
    /// variables.
    pub fn bind(&mut self, name: &str, ty: &str) -> R<()> {
        let t = self.syn(|c| {
            let forms = c.read(ty)?;
            let [form] = &forms[..] else {
                return Err(FxError::at(fixpt_read::Span::new(fixpt_read::FileId(0), 0, 0), "one type"));
            };
            c.parse_type_syn(form)
        })?;
        let sym = self.interner.intern(name);
        self.env.push((sym, t));
        Ok(())
    }

    /// Check the one expression written `text`.
    pub fn check_str(&mut self, text: &str) -> R<Checked> {
        let e = self.syn(|c| {
            let forms = c.read(text)?;
            let [form] = &forms[..] else {
                return Err(FxError::at(fixpt_read::Span::new(fixpt_read::FileId(0), 0, 0), "one expression"));
            };
            c.parse_exp_syn(form)
        })?;
        let (ty, effect) = self.synth(e)?;
        Ok(Checked { ty, effect, exp: e })
    }

    /// For showing the code of the one expression written `text`, whose
    /// type may be polymorphic: for each of its `poly`s, outermost first, a
    /// stand-in for each binder, in order, as `proj` takes them; none if it
    /// is not polymorphic. `proj` compiles to nothing, so whatever stands
    /// in, the code is the same: for a type `unit`, an effect `pure`, a
    /// region `@heap` (one bounded by a binder before it, that one's), a
    /// place one of the places named second, to be made around the
    /// expression (`p1`, …, by `letrena`, none the expression writes), a size `0`, a convention the
    /// program's, a description function one giving its result's. Checked
    /// in scratch: nothing is kept.
    pub fn stand_ins(&mut self, text: &str) -> R<(Vec<Vec<String>>, Vec<String>)> {
        self.scratch(|c| {
            let mut t = c.check_str(text)?.ty;
            let mut given: Vec<(DVar, String)> = Vec::new();
            let (mut levels, mut places) = (Vec::new(), Vec::new());
            while let Ty::Poly { binders, body } = c.arena.get(c.arena.resolve(t)).clone() {
                let mut level = Vec::new();
                for (v, k) in binders {
                    let s = match (k, c.arena.bound(v)) {
                        (Kind::Region | Kind::Place, Some(Region::Var(w))) => {
                            given.iter().find(|(x, _)| *x == w).map_or_else(|| "@heap".to_string(), |(_, s)| s.clone())
                        }
                        (Kind::Region | Kind::Place, Some(r)) => c.show_region(r),
                        // Written around `text`, a program's (the REPL's
                        // `,disassemble`), so a name of the program's that
                        // `text` does not write: none it names is bound.
                        (Kind::Place, None) => {
                            let fresh = (places.len() + 1..).map(|n| format!("p{n}")).find(|p| !text.contains(p.as_str()) && !places.contains(p)).expect("one");
                            places.push(fresh);
                            places.last().expect("pushed").clone()
                        }
                        _ => c.stand_in(k),
                    };
                    given.push((v, s.clone()));
                    level.push(s);
                }
                levels.push(level);
                t = body;
            }
            Ok((levels, places))
        })
    }

    /// A description of kind `k` to stand in for any (`stand_ins`).
    fn stand_in(&self, k: Kind) -> String {
        match k {
            Kind::Type | Kind::Data | Kind::Sendable => "unit".into(),
            Kind::Flat => "f64".into(),
            Kind::Effect => "pure".into(),
            Kind::Region | Kind::Place => "@heap".into(),
            Kind::Size => "0".into(),
            Kind::Conv => self.show_conv(self.conv_default),
            Kind::Arrow(_) => match self.arena.arrow_parts(k) {
                Some((ps, r)) => {
                    let ps: Vec<String> = ps.iter().enumerate().map(|(i, p)| format!("(a{} {})", i + 1, self.show_kind(*p))).collect();
                    format!("(dlambda ({}) {})", ps.join(" "), self.stand_in(r))
                }
                None => "unit".into(),
            },
        }
    }

    /// A type written as text, for comparing against.
    pub fn type_of_str(&mut self, text: &str) -> R<TyId> {
        self.syn(|c| {
            let forms = c.read(text)?;
            let [form] = &forms[..] else {
                return Err(FxError::at(fixpt_read::Span::new(fixpt_read::FileId(0), 0, 0), "one type"));
            };
            c.parse_type_syn(form)
        })
    }

    /// An effect written as text.
    pub fn effect_of_str(&mut self, text: &str) -> R<Effect> {
        self.syn(|c| {
            let forms = c.read(text)?;
            c.parse_effect(&forms[0])
        })
    }

    /// The region written as text.
    pub fn region_of_str(&mut self, text: &str) -> R<Region> {
        self.syn(|c| {
            let forms = c.read(text)?;
            c.parse_region(&forms[0])
        })
    }

    pub(crate) fn bool_ty(&self) -> TyId {
        self.bool_
    }

    /// What `s` is where it is used: its innermost binding; nothing, if that
    /// is a global broken by a redefinition (`broken`).
    pub(crate) fn lookup(&self, s: Sym) -> Option<TyId> {
        let hidden = self.hidden.map(|(e, _)| e);
        // A shared load's hidden global is seen everywhere, loaded files too.
        let seen = |i: usize| !hidden.is_some_and(|(a, b)| (a..b).contains(&i)) || self.shared_globals.contains(&s);
        let i = self.env.positions(s).find(|i| seen(*i))?;
        if i < self.standard_len && self.in_built_in == 0 && built_in_only(self.interner.name(s)) {
            return None;
        }
        if self.broken.get(&s).is_some_and(|(b, _)| *b == i) {
            return None;
        }
        if let Some(&(_, _, t)) = self.narrowed.iter().rev().find(|(n, b, _)| *n == s && *b == i) {
            return Some(t);
        }
        Some(self.env[i].1)
    }

    /// The shapes a value of type `t` may have at run time, as bits
    /// (`SHAPES`): what its tag says, and for a bloblet its kind. None if
    /// they are not known (a variable, an abstract or generative type),
    /// which no union may have a member of.
    pub(crate) fn shape(&self, t: TyId) -> Option<u32> {
        self.shape_in(t, &mut Vec::new())
    }

    /// The same, `seen` the unions met on the way down: one met again is
    /// its own member, whose shape is not known.
    fn shape_in(&self, t: TyId, seen: &mut Vec<TyId>) -> Option<u32> {
        let bit = |name: &str| SHAPES.iter().position(|(n, _)| *n == name).map(|i| 1u32 << i);
        let t = self.arena.resolve(t);
        match self.arena.get(t) {
            Ty::Base(s) => match self.interner.name(*s) {
                "int" | "i8" | "u8" | "i32" | "u32" | "i64" | "u64" => bit("int"),
                "f64" => bit("f64"),
                "f32" => bit("f32"),
                "char" => bit("char"),
                "bool" => bit("bool"),
                "string" => bit("string"),
                // `unit` is the symbol `#u` at run time.
                "symbol" => bit("symbol"),
                "unit" => bit("unit"),
                "vector" => bit("vector"),
                "bytevector" => bit("bytevector"),
                "keyword" => bit("keyword"),
                "utf8" => bit("utf8"),
                _ => None,
            },
            Ty::Nat(_) => bit("int"),
            Ty::Nil => bit("nil"),
            Ty::False => bit("bool"),
            Ty::Pair(_, _, _, nil) => Some(bit("pair")? | if *nil { bit("nil")? } else { 0 }),
            Ty::NList { .. } => Some(bit("pair")? | bit("nil")?),
            Ty::Subr { .. } | Ty::Composable { .. } | Ty::AllOf(_) => bit("procedure"),
            // An array is a bloblet as `(bloblet …)` is, of the same kind.
            Ty::Array(..) | Ty::Bloblet { .. } => bit("bloblet"),
            Ty::Ref(..) => bit("box"),
            Ty::Sum(..) => bit("sum"),
            Ty::Product(..) => bit("product"),
            Ty::Union(ms) => {
                if seen.contains(&t) {
                    return None;
                }
                seen.push(t);
                let s = ms.iter().try_fold(0, |acc, m| Some(acc | self.shape_in(*m, seen)?));
                seen.pop();
                s
            }
            Ty::Void => Some(0),
            _ => None,
        }
    }

    /// The union of `members`, `(oneof …)`, normalized: unions in it
    /// flattened, `nil` and a pair that is not `nil` made the pair that may
    /// be, sums made one, and one member itself. Each member must have a
    /// known shape, and no two the same but sums with no tag in common
    /// (`docs/research/logical-types.md`, L1 and §8.5).
    pub(crate) fn union_of(&mut self, members: &[TyId], span: fixpt_read::Span) -> R<TyId> {
        self.union_formed(members, span, false)
    }

    /// The true union of `members`, `(anyof …)` (`logical-types.md` §8.5,
    /// U2), normalized as `union_of` is, but members may overlap: `void`
    /// and a member the same as one before it dropped, and sums made one
    /// with a tag in several the union of its payloads. Only a member that
    /// may be written must still be told apart from every other.
    pub(crate) fn anyof_of(&mut self, members: &[TyId], span: fixpt_read::Span) -> R<TyId> {
        self.union_formed(members, span, true)
    }

    fn union_formed(&mut self, members: &[TyId], span: fixpt_read::Span, any: bool) -> R<TyId> {
        let mut flat: Vec<TyId> = Vec::new();
        for &m in members {
            let m = self.arena.resolve(m);
            match self.arena.get(m).clone() {
                Ty::Union(ms) => flat.extend(ms.iter().map(|x| self.arena.resolve(*x))),
                _ => flat.push(m),
            }
        }
        if any {
            self.anyof_trimmed(&mut flat);
        }
        // A member not yet known (a recursive type's own name, read before
        // its definition is): the union checked once it is.
        let open = |c: &Self, m: TyId| matches!(c.arena.get(c.arena.resolve(m)), Ty::Link(None));
        let pending = flat.iter().any(|m| open(self, *m));
        if !pending {
            self.union_members_known(&flat, span, any)?;
        }
        let mut flat = self.nil_merged(flat);
        if pending {
            let u = self.arena.ty(Ty::Union(flat));
            self.pending_unions.push((u, span, any));
            return Ok(u);
        }
        if any {
            // Its sums kept as written: their head form made where one sum is
            // needed (`sum_head`), which must be one, checked now.
            self.sums_joined_of(&flat, span)?;
            self.anyof_written_apart(&flat, span)?;
        } else {
            self.union_members_differ(&flat, span)?;
            self.union_sums_merged(&mut flat);
        }
        Ok(self.union_built(flat))
    }

    /// `ms` with `nil` beside one pair made the pair that may be `nil`.
    fn nil_merged(&mut self, mut ms: Vec<TyId>) -> Vec<TyId> {
        if let Some(n) = ms.iter().position(|m| matches!(self.arena.get(self.arena.resolve(*m)), Ty::Nil)) {
            let pair = |c: &Self, m: TyId| matches!(c.arena.get(c.arena.resolve(m)), Ty::Pair(..));
            let pairs: Vec<usize> = (0..ms.len()).filter(|&i| pair(self, ms[i])).collect();
            if let [p] = pairs[..] {
                if let Ty::Pair(a, b, r, false) = self.arena.get(self.arena.resolve(ms[p])).clone() {
                    ms[p] = self.arena.ty(Ty::Pair(a, b, r, true));
                }
                ms.remove(n);
            }
        }
        ms
    }

    /// A union of `ms`, normal already: `void` for none, one itself.
    pub(crate) fn union_built(&mut self, ms: Vec<TyId>) -> TyId {
        match ms[..] {
            [] => self.arena.ty(Ty::Void),
            [m] => m,
            _ => self.arena.ty(Ty::Union(ms)),
        }
    }

    /// `ms` without `void`, and without a member the same as one before it.
    fn anyof_trimmed(&mut self, ms: &mut Vec<TyId>) {
        let mut kept: Vec<TyId> = Vec::new();
        for &m in ms.iter() {
            if !matches!(self.arena.get(m), Ty::Void) && !kept.iter().any(|k| self.same_ty(*k, m, &mut Vec::new())) {
                kept.push(m);
            }
        }
        *ms = kept;
    }

    /// `sums` made one: each tag once, its payload the `anyof` of its
    /// payloads in them (`logical-types.md` §8.5: the same values, since a
    /// sum's representation names its tag, not its type's tags). An
    /// `anyof`'s sums are kept as written; this is their head form
    /// (§8.8), made where one sum is needed.
    pub(crate) fn sums_joined(&mut self, sums: &[TyId], span: fixpt_read::Span) -> R<TyId> {
        let mut tags: Vec<(Sym, Vec<TyId>)> = Vec::new();
        for &m in sums {
            let Ty::Sum(ps, _) = self.arena.get(self.arena.resolve(m)).clone() else { unreachable!("a sum") };
            for (l, t) in ps {
                match tags.iter_mut().find(|(m, _)| *m == l) {
                    Some((_, ts)) => ts.push(t),
                    None => tags.push((l, vec![t])),
                }
            }
        }
        let mut parts = Vec::new();
        for (l, ts) in tags {
            let t = if let [t] = ts[..] { t } else { self.anyof_of(&ts, span)? };
            parts.push((l, t));
        }
        let Some(region) = self.data_region_join(sums) else {
            let shown: Vec<String> = sums.iter().map(|t| self.show_ty(*t)).collect();
            return Err(FxError::at(span, format!("sums at regions that do not join, neither place outliving the other: {}", shown.join(" and "))));
        };
        Ok(self.arena.ty(Ty::Sum(parts, region)))
    }

    /// The sums of `ms`, if two or more, made one (`sums_joined`).
    fn sums_joined_of(&mut self, ms: &[TyId], span: fixpt_read::Span) -> R<Option<TyId>> {
        let sums: Vec<TyId> = ms.iter().copied().filter(|m| matches!(self.arena.get(self.arena.resolve(*m)), Ty::Sum(..))).collect();
        if sums.len() < 2 {
            return Ok(None);
        }
        Ok(Some(self.sums_joined(&sums, span)?))
    }

    /// The sums of `ms`, if two or more, made one as `sums_joined` makes
    /// them, but each payload of several the union of those not the same,
    /// unchecked: what subtyping compares with, which may not fail.
    pub(crate) fn sums_joined_raw(&mut self, ms: &[TyId]) -> Option<TyId> {
        let sums: Vec<TyId> = ms.iter().copied().filter(|m| matches!(self.arena.get(self.arena.resolve(*m)), Ty::Sum(..))).collect();
        if sums.len() < 2 {
            return None;
        }
        let mut tags: Vec<(Sym, Vec<TyId>)> = Vec::new();
        for &m in &sums {
            let Ty::Sum(ps, _) = self.arena.get(self.arena.resolve(m)).clone() else { unreachable!("a sum") };
            for (l, t) in ps {
                match tags.iter_mut().find(|(m, _)| *m == l) {
                    Some((_, ts)) => ts.push(t),
                    None => tags.push((l, vec![t])),
                }
            }
        }
        let mut parts = Vec::new();
        for (l, mut ts) in tags {
            let t = if let [t] = ts[..] {
                t
            } else {
                self.anyof_trimmed(&mut ts);
                self.union_built(ts)
            };
            parts.push((l, t));
        }
        let region = self.data_region_join(&sums)?;
        Some(self.arena.ty(Ty::Sum(parts, region)))
    }

    /// Of a union whose members are all sums, its head form: the one sum
    /// they are together (`tagcase` takes that apart).
    pub(crate) fn sum_head(&mut self, t: TyId) -> Option<TyId> {
        let Ty::Union(ms) = self.arena.get(self.arena.resolve(t)).clone() else { return None };
        if !ms.iter().all(|m| matches!(self.arena.get(self.arena.resolve(*m)), Ty::Sum(..))) {
            return None;
        }
        let span = fixpt_read::Span::new(fixpt_read::FileId(0), 0, 0);
        self.sums_joined(&ms, span).ok()
    }

    /// Whether a value of `t` may be written: a cell, an array, a bloblet, or
    /// a pair or list not frozen.
    fn may_be_written(&self, t: TyId) -> bool {
        match self.arena.get(self.arena.resolve(t)) {
            Ty::Ref(..) | Ty::Array(..) | Ty::Bloblet { .. } | Ty::ICell(..) | Ty::MarkKey(..) | Ty::Place(_) => true,
            Ty::Pair(_, _, r, _) | Ty::NList { region: r, .. } => !matches!(r, Region::Frozen(..)),
            _ => false,
        }
    }

    /// An `anyof`'s members that may be written each told apart from every
    /// other at run time (`logical-types.md` §9.2, question 14: a union of
    /// cells, refused until a program needs it).
    fn anyof_written_apart(&mut self, ms: &[TyId], span: fixpt_read::Span) -> R<()> {
        for i in 0..ms.len() {
            for j in i + 1..ms.len() {
                let meet = self.shape(ms[i]).unwrap_or(0) & self.shape(ms[j]).unwrap_or(0) != 0;
                if meet && (self.may_be_written(ms[i]) || self.may_be_written(ms[j])) {
                    return Err(FxError::at(
                        span,
                        format!(
                            "an `anyof`'s members that may be written must be told apart at run time: a {} and a {} cannot be",
                            self.show_ty(ms[i]),
                            self.show_ty(ms[j])
                        ),
                    ));
                }
            }
        }
        Ok(())
    }

    /// Of `ms`, the first that every other is below, if one is: a union's
    /// greatest member of a shape, which inference takes for the union
    /// (`logical-types.md` §8.8).
    pub(crate) fn greatest_of(&mut self, ms: &[TyId]) -> Option<TyId> {
        ms.iter().copied().find(|&m| ms.iter().all(|&o| o == m || self.subtype(o, m)))
    }

    /// Whether no two of `ms` share a shape: a union printed `oneof`.
    pub(crate) fn members_apart(&self, ms: &[TyId]) -> bool {
        let shapes: Vec<u32> = ms.iter().map(|m| self.shape(*m).unwrap_or(0)).collect();
        (0..shapes.len()).all(|i| (i + 1..shapes.len()).all(|j| shapes[i] & shapes[j] == 0))
    }

    fn union_members_known(&mut self, ms: &[TyId], span: fixpt_read::Span, any: bool) -> R<()> {
        let former = if any { "anyof" } else { "oneof" };
        for &m in ms {
            if self.shape(m).is_none() {
                return Err(FxError::at(span, format!("a {} cannot be in a `{former}`: its shape at run time is not known", self.show_ty(m))));
            }
        }
        Ok(())
    }

    fn union_members_differ(&mut self, ms: &[TyId], span: fixpt_read::Span) -> R<()> {
        for i in 0..ms.len() {
            for j in i + 1..ms.len() {
                // Two sums: told apart by their tags, if none is in both.
                let (x, y) = (self.arena.resolve(ms[i]), self.arena.resolve(ms[j]));
                if let (Ty::Sum(a, r), Ty::Sum(b, q)) = (self.arena.get(x), self.arena.get(y)) {
                    if self.frozen_join(*r, *q).is_none() {
                        return Err(FxError::at(
                            span,
                            format!(
                                "a `oneof`'s sums are at regions that join, one place outliving the other: a {} and a {} are not",
                                self.show_ty(ms[i]),
                                self.show_ty(ms[j])
                            ),
                        ));
                    }
                    if let Some((l, _)) = a.iter().find(|(l, _)| b.iter().any(|(m, _)| m == l)) {
                        let l = self.interner.name(*l).to_string();
                        return Err(FxError::at(
                            span,
                            format!(
                                "a `oneof`'s sums must have no tag in common: a {} and a {} both have `{l}`",
                                self.show_ty(ms[i]),
                                self.show_ty(ms[j])
                            ),
                        ));
                    }
                    continue;
                }
                if self.shape(ms[i]).unwrap_or(0) & self.shape(ms[j]).unwrap_or(0) != 0 {
                    return Err(FxError::at(
                        span,
                        format!("a `oneof`'s members must be told apart at run time: a {} and a {} cannot be", self.show_ty(ms[i]), self.show_ty(ms[j])),
                    ));
                }
            }
        }
        Ok(())
    }

    /// `ms`'s sums, whose tags `union_members_differ` found apart, made
    /// one: the same values, which `tagcase` takes apart.
    fn union_sums_merged(&mut self, ms: &mut Vec<TyId>) {
        let sums: Vec<usize> = (0..ms.len()).filter(|&i| matches!(self.arena.get(ms[i]), Ty::Sum(..))).collect();
        let [first, ref rest @ ..] = sums[..] else { return };
        if rest.is_empty() {
            return;
        }
        let mut parts = Vec::new();
        for &i in &sums {
            let Ty::Sum(ps, _) = self.arena.get(ms[i]).clone() else { unreachable!("a sum") };
            parts.extend(ps);
        }
        let joined: Vec<TyId> = sums.iter().map(|&i| ms[i]).collect();
        let region = self.data_region_join(&joined).expect("`union_members_differ` found the sums' regions join");
        ms[first] = self.arena.ty(Ty::Sum(parts, region));
        for &i in rest.iter().rev() {
            ms.remove(i);
        }
    }

    /// The meet of `a` and `b`: the values both are, where that is a type
    /// exactly and soundly (`docs/research/logical-types.md` §8.5, rule 4):
    /// the lesser of two related; of two sums, their tags in common (none,
    /// `void`), payloads met; of two products of the same labels, field by
    /// field; of two procedure types of one convention, their `allof`.
    /// Nothing else meets: in particular no two cells, arrays, writable
    /// pairs or regions that differ, whose meet would be unsound.
    ///
    /// Nor two procedure types that name a region of `fresh`, where the
    /// call allocates (`Err(true)`; `Err(false)`, no meet): typed under
    /// each member, a cell it makes there may be another type under each,
    /// and a procedure kept in the result may read or write it, as one of
    /// those types or the other (Davies and Pfenning's reason to drop the
    /// arrow's distributivity; `docs/research/logical-types.md` §8.5).
    /// Data made frozen, or no cell, is one value of both types.
    pub(crate) fn meet(&mut self, a: TyId, b: TyId, fresh: &[Region]) -> Result<TyId, bool> {
        let (a, b) = (self.arena.resolve(a), self.arena.resolve(b));
        if self.subtype(a, b) {
            return Ok(a);
        }
        if self.subtype(b, a) {
            return Ok(b);
        }
        let procs = |c: &Self, t: TyId| match c.arena.get(t) {
            Ty::Subr { conv, .. } => Some((*conv, vec![t])),
            Ty::AllOf(ms) => match c.arena.get(ms[0]) {
                Ty::Subr { conv, .. } => Some((*conv, ms.clone())),
                _ => None,
            },
            _ => None,
        };
        if let (Some((c1, mut ms)), Some((c2, ns))) = (procs(self, a), procs(self, b)) {
            if c1 != c2 {
                return Err(false);
            }
            let mut named = HashSet::default();
            self.regions_in(a, &mut named);
            self.regions_in(b, &mut named);
            if fresh.iter().any(|r| named.contains(r)) {
                return Err(true);
            }
            ms.extend(ns);
            return Ok(self.arena.ty(Ty::AllOf(ms)));
        }
        match (self.arena.get(a).clone(), self.arena.get(b).clone()) {
            // At the region of the two that lives longer, which both fit:
            // the values both are are in it.
            (Ty::Sum(xs, r), Ty::Sum(ys, q)) => {
                let region = self.frozen_meet(r, q).ok_or(false)?;
                let mut parts = Vec::new();
                for (l, t) in xs {
                    if let Some((_, u)) = ys.iter().find(|(m, _)| *m == l) {
                        parts.push((l, self.meet(t, *u, fresh)?));
                    }
                }
                Ok(if parts.is_empty() { self.void } else { self.arena.ty(Ty::Sum(parts, region)) })
            }
            (Ty::Product(xs, r), Ty::Product(ys, q)) if xs.len() == ys.len() && xs.iter().zip(&ys).all(|((l, _), (m, _))| l == m) => {
                let region = self.frozen_meet(r, q).ok_or(false)?;
                let mut fields = Vec::new();
                for ((l, t), (_, u)) in xs.iter().zip(&ys) {
                    fields.push((*l, self.meet(*t, *u, fresh)?));
                }
                Ok(self.arena.ty(Ty::Product(fields, region)))
            }
            _ => Err(false),
        }
    }

    /// The unions read before what they name was (`pending_unions`), each
    /// whose members are all known now checked as `union_of` would have.
    pub(crate) fn check_pending_unions(&mut self) -> R<()> {
        let open = |c: &Self, m: TyId| matches!(c.arena.get(c.arena.resolve(m)), Ty::Link(None));
        let mut i = 0;
        while i < self.pending_unions.len() {
            let (u, span, any) = self.pending_unions[i];
            let Ty::Union(ms) = self.arena.get(u).clone() else { unreachable!("a union") };
            if ms.iter().any(|m| open(self, *m)) {
                i += 1;
                continue;
            }
            self.pending_unions.remove(i);
            self.union_members_known(&ms, span, any)?;
            if any {
                self.anyof_written_apart(&ms, span)?;
                self.sums_joined_of(&ms, span)?;
                continue;
            }
            self.union_members_differ(&ms, span)?;
            // Made already, its sums cannot be made one now.
            let sum = |c: &Self, m: &TyId| matches!(c.arena.get(c.arena.resolve(*m)), Ty::Sum(..));
            if ms.iter().filter(|m| sum(self, m)).count() > 1 {
                return Err(FxError::at(span, "a `oneof` of sums with a member not yet defined: write the sums as one `sumof`"));
            }
        }
        Ok(())
    }

    /// What `test` narrows, where it holds and where it does not: `(null?
    /// v)`, `v` a variable whose pairs may be `nil`, makes `v` a pair that
    /// is not where it does not hold. Through `not`, and through `and` and
    /// `or` (`(if a b #f)`, `(if a #t b)`) as `test_facts` goes: what both
    /// sides narrow where an `and` holds, or an `or` does not.
    pub(crate) fn narrowings(&mut self, test: ExpId) -> (Vec<Narrowed>, Vec<Narrowed>) {
        let none = (vec![], vec![]);
        if let Exp::If { test: a, then, els } = self.arena.exp_at(test).clone() {
            let (ta, ea) = self.narrowings(a);
            if matches!(self.arena.exp_at(then), Exp::Bool(true)) {
                let (_, eb) = self.narrowings(els);
                return (vec![], [ea, eb].concat());
            }
            if matches!(self.arena.exp_at(els), Exp::Bool(false)) {
                let (tb, _) = self.narrowings(then);
                return ([ta, tb].concat(), vec![]);
            }
            return none;
        }
        if let Exp::App { fun, args } = self.arena.exp_at(test).clone()
            && let [x] = args[..]
            && self.standard_ref(fun).is_some_and(|op| self.interner.name(op) == "not")
        {
            let (t, e) = self.narrowings(x);
            return (e, t);
        }
        // A test: what its callee's type says it proves (its `ensures`), of
        // those of its arguments that are variables.
        let Some((then, els, args)) = self.latent_props(test) else {
            return none;
        };
        let yes = self.props_narrow(&then, &args);
        let no = self.props_narrow(&els, &args);
        (yes, no)
    }

    /// If `test` is a call of a procedure whose type's result is `(bool
    /// …)`, what it proves where true and where false, and its arguments.
    pub(crate) fn latent_props(&self, test: ExpId) -> Option<(Vec<crate::ast::Prop>, Vec<crate::ast::Prop>, Vec<ExpId>)> {
        let Exp::App { fun, args } = self.arena.exp_at(test) else { return None };
        let mut f = *fun;
        while let Exp::Proj { body, .. } | Exp::The { exp: body, .. } = self.arena.exp_at(f) {
            f = *body;
        }
        let t = match self.standard_ref(f) {
            Some(op) => self.standard_type(op)?,
            None => self.callee_binding(f)?.1,
        };
        let (_, inner) = self.binders_of(t);
        let Ty::Subr { spec: Some(spec), .. } = self.arena.get(self.arena.resolve(inner)) else { return None };
        let (then, els) = (crate::specs::latent_facts(&spec.ensures, true), crate::specs::latent_facts(&spec.ensures, false));
        (!then.is_empty() || !els.is_empty()).then(|| (then, els, args.clone()))
    }

    /// The variables and paths among `args` narrowed by `props`, a
    /// conjunction: each proposition of a shape, in turn.
    fn props_narrow(&mut self, props: &[crate::ast::Prop], args: &[ExpId]) -> Vec<Narrowed> {
        let mut out: Vec<Narrowed> = Vec::new();
        for p in props {
            let crate::ast::Prop::Shape { param, shape, negated } = *p else { continue };
            let Some(&a) = args.get(param) else { continue };
            let Some((v, i, steps)) = self.path_of(a) else { continue };
            let k = out.iter().position(|(w, j, s, _, _)| *w == v && *j == i && *s == steps);
            let (t, regions) = match k {
                Some(k) => (out[k].4, out[k].3.clone()),
                None => match self.path_type(v, i, &steps) {
                    Some(x) => x,
                    None => continue,
                },
            };
            let (yes, no) = self.narrowed_by(t, 1u32 << shape);
            let t = match if negated { no } else { yes } {
                Some(t) => t,
                // Checked against a member of an `allof`, a test of a type
                // that cannot pass it (or fail it) leaves its branch no
                // value: `void`, and the branch is skipped (`dead_branch`).
                None if !self.dead_arms.is_empty() => match self.shape(t) {
                    Some(s) if s != 0 && !negated && s & (1u32 << shape) == 0 => self.void,
                    Some(s) if s != 0 && negated && s & !(1u32 << shape) == 0 => self.void,
                    _ => continue,
                },
                None => continue,
            };
            match k {
                Some(k) => out[k].4 = t,
                None => out.push((v, i, steps, regions, t)),
            }
        }
        out
    }

    /// `e` as a path from a variable: the variable, its binding, and the
    /// steps, `car`s, `cdr`s and products' fields, none for the variable.
    pub(crate) fn path_of(&self, e: ExpId) -> Option<(Sym, usize, Vec<crate::ast::Step>)> {
        use crate::ast::Step;
        match self.arena.exp_at(e) {
            Exp::Var(v) => Some((*v, self.env.rpos(*v)?, Vec::new())),
            Exp::App { fun, args } if args.len() == 1 => {
                let step = match self.standard_ref(*fun).map(|op| self.interner.name(op)) {
                    Some("car") => Step::Car,
                    Some("cdr") => Step::Cdr,
                    _ => return None,
                };
                let (v, i, mut steps) = self.path_of(args[0])?;
                steps.push(step);
                Some((v, i, steps))
            }
            Exp::Extract(x, l) => {
                let (v, i, mut steps) = self.path_of(*x)?;
                steps.push(Step::Field(*l));
                Some((v, i, steps))
            }
            _ => None,
        }
    }

    /// The type of the path from `v`, at binding `i`, by `steps`, as the
    /// types say and the facts in force narrow it, and the regions it reads
    /// through: a pair's, for a `car` or `cdr`; none for a product's field,
    /// which nothing writes.
    fn path_type(&self, v: Sym, i: usize, steps: &[crate::ast::Step]) -> Option<(TyId, Vec<Region>)> {
        use crate::ast::Step;
        let mut t = self.arena.resolve(self.lookup(v).unwrap_or(self.env[i].1));
        let mut regions = Vec::new();
        for k in 0..steps.len() {
            t = match (&steps[k], self.arena.get(t).clone()) {
                (Step::Car, Ty::Pair(a, _, r, _)) => {
                    regions.push(r);
                    a
                }
                (Step::Cdr, Ty::Pair(_, b, r, _)) => {
                    regions.push(r);
                    b
                }
                (Step::Field(l), Ty::Product(ps, _)) => ps.iter().find(|(m, _)| m == l)?.1,
                _ => return None,
            };
            t = self.arena.resolve(t);
            if let Some(f) = self.path_fact(v, i, &steps[..=k]) {
                t = self.arena.resolve(f.ty);
            }
        }
        Some((t, regions))
    }

    /// The fact in force of the path from `v` at `i` by `steps`.
    fn path_fact(&self, v: Sym, i: usize, steps: &[crate::ast::Step]) -> Option<&PathFact> {
        self.path_narrowed
            .iter()
            .rev()
            .find(|f| !f.dead && f.depth == self.closure_depth && f.root == v && f.at == i && f.steps == steps)
    }

    /// `e`'s type `t`, or, `e` a path a fact in force narrows, its type there.
    pub(crate) fn path_typed(&self, e: ExpId, t: TyId) -> TyId {
        if self.path_narrowed.is_empty() {
            return t;
        }
        match self.path_of(e) {
            Some((v, i, steps)) if !steps.is_empty() => self.path_fact(v, i, &steps).map_or(t, |f| f.ty),
            _ => t,
        }
    }

    /// Narrowings, of variables and of paths, put in force.
    /// Whether `if` `e`'s branch `side` (0, `then`; 1, `else`) is skipped:
    /// checked against a member of an `allof`, it narrows a variable to
    /// `void`, so cannot run (`docs/research/logical-types.md` §8.5, rule
    /// 2, as a `tagcase`'s arm), unless every member but this last one
    /// skipped it. Noted, so that the member's facts there are not
    /// compared.
    pub(crate) fn dead_branch(&mut self, e: ExpId, side: u8, ns: &[Narrowed]) -> bool {
        let void = ns.iter().any(|n| matches!(self.arena.get(n.4), Ty::Void));
        let branch = match (self.arena.exp_at(e), side) {
            (Exp::If { then, .. }, 0) => *then,
            (Exp::If { els, .. }, _) => *els,
            _ => e,
        };
        let Some(dead) = self.dead_arms.last_mut().filter(|_| void) else { return false };
        let at = dead.at;
        let skipped = dead.branches.entry((e, side)).or_default();
        if at + 1 == dead.members && (0..at).all(|i| skipped.contains(&i)) {
            return false;
        }
        skipped.insert(at);
        dead.now.push(branch);
        true
    }

    pub(crate) fn push_narrowings(&mut self, ns: Vec<Narrowed>) {
        for (v, i, steps, regions, t) in ns {
            if steps.is_empty() {
                self.narrowed.push((v, i, t));
            } else {
                let depth = self.closure_depth;
                self.path_narrowed.push(PathFact { root: v, at: i, steps, regions, ty: t, depth, dead: false });
            }
        }
    }

    /// What effect `eff`, of an expression just checked, ends of the paths'
    /// facts (`TODO.md` §54): a write to a region a path reads through, or
    /// to one that may be it (a region variable may be any region), and
    /// any transfer of control or effect not known (`goto`, `comefrom`,
    /// `await`, an effect variable), after which other code may have run.
    /// A path through frozen data, or products' fields alone, is never
    /// written. Effects are masked already: what they leave out, nothing
    /// visible here reaches.
    pub(crate) fn kill_paths(&mut self, eff: &Effect) {
        if self.path_narrowed.iter().all(|f| f.dead) {
            return;
        }
        // A closure's body, checked deeper, runs only when it is called,
        // which is the call's effect, out here.
        let depth = self.closure_depth;
        let killed: Vec<bool> = self.path_narrowed.iter().map(|f| !f.dead && f.depth == depth && self.path_killed(&f.regions, eff)).collect();
        for (f, k) in self.path_narrowed.iter_mut().zip(killed) {
            if k {
                f.dead = true;
            }
        }
    }

    /// Whether effect `eff` ends a path's fact, the path reading through
    /// `regions` (`kill_paths`; the cells' verifier's too).
    pub(crate) fn path_killed(&self, regions: &[Region], eff: &Effect) -> bool {
        let may_alias = |w: &Region, r: &Region| !self.regions_distinct(*w, *r) && (w == r || matches!(w, Region::Var(_)) || matches!(r, Region::Var(_)));
        let open: Vec<&Region> = regions.iter().filter(|r| !matches!(r, Region::Frozen(..))).collect();
        !open.is_empty()
            && eff.0.iter().any(|a| match a {
                Atom::Write(w) | Atom::Init(w) => open.iter().any(|r| may_alias(w, r)),
                Atom::Goto(_) | Atom::Comefrom(_) | Atom::Await(_) | Atom::Var(_) | Atom::App(_) => true,
                // A process waits at each.
                Atom::Send(_) | Atom::Receive(_) => true,
                _ => false,
            })
    }

    /// Type `t` where a value of it is found of one of the shapes in `mask`,
    /// and where not: a union's members of those shapes, and the rest; a
    /// pair that may be `nil`, the pair that is not, where `null?` does not
    /// hold or `pair?` does. Nothing else is narrowed (a list found `nil`
    /// stays a list, which is what `cons` onto it wants).
    pub(crate) fn narrowed_by(&mut self, t: TyId, mask: u32) -> (Option<TyId>, Option<TyId>) {
        let nil = 1u32 << SHAPES.iter().position(|(n, _)| *n == "nil").expect("nil");
        let pair = 1u32 << SHAPES.iter().position(|(n, _)| *n == "pair").expect("pair");
        match self.arena.get(t).clone() {
            Ty::Pair(a, b, r, true) => {
                let not_nil = self.arena.ty(Ty::Pair(a, b, r, false));
                match mask {
                    m if m == nil => (None, Some(not_nil)),
                    m if m == pair => (Some(not_nil), None),
                    _ => (None, None),
                }
            }
            Ty::Union(ms) => {
                let (mut inside, mut outside) = (Vec::new(), Vec::new());
                for m in ms {
                    // A pair that may be `nil` is two members here.
                    let parts = match self.arena.get(self.arena.resolve(m)).clone() {
                        Ty::Pair(a, b, r, true) if mask & (nil | pair) != 0 && mask & (nil | pair) != nil | pair => {
                            vec![self.arena.ty(Ty::Nil), self.arena.ty(Ty::Pair(a, b, r, false))]
                        }
                        _ => vec![m],
                    };
                    for p in parts {
                        let s = self.shape(p).unwrap_or(0);
                        if s & mask == s {
                            inside.push(p);
                        } else if s & mask == 0 {
                            outside.push(p);
                        } else {
                            inside.push(p);
                            outside.push(p);
                        }
                    }
                }
                // Parts of a normal union: normal but for `nil` beside a pair.
                let (inside, outside) = (self.nil_merged(inside), self.nil_merged(outside));
                (Some(self.union_built(inside)), Some(self.union_built(outside)))
            }
            _ => (None, None),
        }
    }

    /// The type of the global `s` as defined now, broken or not.
    /// The standard bindings' names, which a file's macro may name
    /// (`standard_type`): for the expander written in FX-26.
    pub fn standard_names(&self) -> Vec<String> {
        (0..self.standard_len).map(|i| self.interner.name(self.env[i].0).to_string()).collect()
    }

    /// The type of the binding of global `s`, the newest, though a local
    /// of its name be bound inside it.
    pub(crate) fn global_binding_type(&self, s: Sym) -> Option<TyId> {
        self.env.positions(s).find(|i| self.global_slots.contains(i)).map(|i| self.env[i].1)
    }

    pub fn global_type(&self, s: Sym) -> Option<TyId> {
        self.env.rpos(s).filter(|i| *i >= self.standard_len).map(|i| self.env[i].1)
    }

    /// Where the environment is now, to go back to (`rollback`).
    pub fn mark(&self) -> usize {
        self.env.len()
    }

    /// The environment as it was at `mark`: what was bound since, unbound.
    pub fn rollback(&mut self, mark: usize) {
        self.truncate_env(mark);
        self.broken.retain(|_, (i, _)| *i < mark);
    }

    /// With `record_types`: that `owner`, a `plambda` or a value checked
    /// against a `poly`, binds `binders` over what it makes, a lambda's
    /// signature (`NodeFacts::generalized`), within the levels its own
    /// `plambda` or `poly` (`poly_chain`) gave it, outermost first. `deeper`:
    /// a value checked against a `poly` whose body is another, which it is
    /// checked against next. Each level hands the chain on to the next, so
    /// a lambda checked twice is given its levels once.
    pub(crate) fn note_generalized(&mut self, owner: ExpId, binders: &[(DVar, Kind)], deeper: bool) {
        if !self.record_types {
            return;
        }
        let mut levels = self.poly_chain.remove(&owner).unwrap_or_default();
        levels.push(binders.to_vec());
        match self.arena.exp_at(owner).clone() {
            Exp::PLambda { body, .. } => match self.arena.exp_at(body).clone() {
                Exp::PLambda { .. } => {
                    self.poly_chain.insert(body, levels);
                }
                Exp::Lambda { body: b, .. } => {
                    self.facts.generalized.insert(b, levels);
                }
                _ => {}
            },
            Exp::Lambda { .. } if deeper => {
                self.poly_chain.insert(owner, levels);
            }
            Exp::Lambda { body: b, .. } => {
                self.facts.generalized.insert(b, levels);
            }
            _ => {
                let at = self.facts.gen_values.entry(owner).or_default();
                if !at.iter().any(|l| l[..] == binders[..]) {
                    at.push(binders.to_vec());
                }
            }
        }
    }

    /// The global `s`, as defined now, broken: a use of it is an error
    /// saying `why`, until it is defined again.
    pub fn break_global(&mut self, s: Sym, why: String) {
        if let Some(i) = self.env.rpos(s) {
            self.broken.insert(s, (i, why));
        }
    }

    /// Whether the global `s` is broken, and why.
    pub fn broken_why(&self, s: Sym) -> Option<&str> {
        let i = self.env.rpos(s)?;
        self.broken.get(&s).filter(|(b, _)| *b == i).map(|(_, w)| w.as_str())
    }

    // ------------------------------------------------------------ synthesis
    /// What `e` is, and what evaluating it does; an error found, found in
    /// `e` unless in what is in it (`FxError::origin`).
    pub fn synth(&mut self, e: ExpId) -> R<(TyId, Effect)> {
        crate::debug_stack::enter("synth", self.arena.span_of(e));
        // Tagged where each error leaves, by a plain `match` and a call out
        // of line: no frame more and none larger per level of nesting, which
        // the front end's own sources, checked, would overflow the stack by.
        if self.holes.is_some()
            && let Err(err) = self.at_hole(e, None)
        {
            return Err(err.found_in(e));
        }
        let (t, eff) = match self.synth_node(e) {
            Ok(r) => r,
            Err(err) => return Err(err.found_in(e)),
        };
        let eff = match self.frozen(e, eff) {
            Ok(eff) => eff,
            Err(err) => return Err(err.found_in(e)),
        };
        if let Err(err) = self.marked_kept(e, &eff) {
            return Err(err.found_in(e));
        }
        if !self.arena.withs.shaped.is_empty()
            && let Err(err) = self.shape_kept(e, t)
        {
            return Err(err.found_in(e));
        }
        self.facts.effects.insert(e, eff.clone());
        self.kill_paths(&eff);
        let t = self.path_typed(e, t);
        let t = self.pinned_type(e).unwrap_or(t);
        if self.record_types {
            self.facts.types.insert(e, t);
        }
        Ok((t, eff))
    }

    /// Module expression `e`, of type `t`, held to the shape the expander
    /// wrote for it, if it did (an `extend`'s first, an `include`'s).
    #[inline(never)]
    fn shape_kept(&self, e: ExpId, t: TyId) -> R<()> {
        let Some(shape) = self.arena.withs.shaped.get(&e) else { return Ok(()) };
        let m = match self.arena.exp_at(e) {
            Exp::Var(m) => Some(*m),
            _ => None,
        };
        let past = self.arena.withs.read_past.get(&e).cloned().unwrap_or_default();
        self.shape_held(self.arena.span_of(e), m, t, shape, &[], &past)
    }

    /// A `letrec`: its group checked at the types declared, then its body,
    /// checked against `expected` where one is given (as a `let`'s is), or
    /// synthesised.
    pub(crate) fn letrec(&mut self, e: ExpId, bindings: &[(Sym, TyId, ExpId)], body: ExpId, expected: Option<TyId>) -> R<(TyId, Effect)> {
        let span = self.arena.span_of(e);
        let mut resolved = Vec::new();
        for (n, t, init) in bindings {
            resolved.push((*n, self.resolve_selects(*t, span)?, *init));
        }
        let marked: Vec<bool> = bindings.iter().map(|(_, t, _)| self.arrow_star_tys.contains(t)).collect();
        self.letrec_with(e, &resolved, body, expected, true, &marked)
    }

    /// [`letrec`](Self::letrec), and if a procedure of the group does not
    /// check at its type, and `infer`, the group again at its types with
    /// the globals each reads found, as `define*` finds them
    /// ([`letrec_found`](Self::letrec_found)); the first error if that
    /// finds nothing new.
    fn letrec_with(
        &mut self,
        e: ExpId,
        bindings: &[(Sym, TyId, ExpId)],
        body: ExpId,
        expected: Option<TyId>,
        infer: bool,
        marked: &[bool],
    ) -> R<(TyId, Effect)> {
        let depth = self.env.len();
        self.env.extend(bindings.iter().map(|(n, t, _)| (*n, *t)));
        self.known.extend(bindings.iter().enumerate().map(|(i, (n, _, _))| (*n, depth + i)));
        let rdepth = self.recursive.len();
        // Only lambdas: then nothing runs before every binding
        // exists, and no one sees the knot tied.
        if let Some((n, _, init)) = bindings.iter().find(|(_, _, init)| !self.is_lambda(*init)) {
            self.truncate_env(depth);
            return Err(FxError::at(self.arena.span_of(*init), letrec_not_lambda(self.interner.name(*n))));
        }
        // A group whose every run ends needs no `spin`.
        let ends = self.note_termination(bindings);
        // With `->*`, the group at the types found.
        let found;
        let mut settled = Vec::new();
        let (bindings, infer) = match marked.contains(&true) {
            false => (bindings, infer),
            true => match self.arrow_star_group(bindings, marked, depth, false) {
                Ok((f, s)) => {
                    for (i, (_, t, _)) in f.iter().enumerate() {
                        self.env.set_ty(depth + i, *t);
                    }
                    self.recursive.truncate(rdepth);
                    self.note_ending(&f, &ends);
                    found = f;
                    settled = s;
                    (&found[..], false)
                }
                Err(err) => {
                    self.recursive.truncate(rdepth);
                    self.truncate_env(depth);
                    return Err(err);
                }
            },
        };
        // An error, and whether a procedure of the group made it.
        let r = (|| {
            let mut eff = Effect::pure();
            for (i, (n, t, init)) in bindings.iter().enumerate() {
                let ie = match settled.get(i) {
                    Some(Some(lt)) => self.arrow_star_settled(*init, *lt, *t),
                    _ => self.check(*init, *t),
                };
                let ie = ie.map_err(|err| (self.declared_error(*n, *t, *init, err), true))?;
                eff = eff.union(&ie);
            }
            // The body's calls of the group are not recursion.
            self.recursive.truncate(rdepth);
            let (bt, be) = match expected {
                Some(want) => (want, self.check(body, want).map_err(|err| (err, false))?),
                None => self.synth(body).map_err(|err| (err, false))?,
            };
            Ok((bt, eff.union(&be)))
        })();
        self.recursive.truncate(rdepth);
        self.truncate_env(depth);
        let (t, eff) = match r {
            Ok(r) => r,
            Err((err, true)) if infer => match self.letrec_found(bindings) {
                Some(found) => return self.letrec_with(e, &found, body, expected, false, &[]),
                None => return Err(err),
            },
            Err((err, _)) => return Err(err),
        };
        let eff = self.mask(e, &eff, t);
        Ok((t, eff))
    }

    /// A `letrec` group's types with the globals each procedure reads put
    /// in its latent effect, as `define*` finds them for a definition: each
    /// checked as though its type said it read any global, and the globals
    /// its body read taken, again until the group's calls of each other
    /// add none. `None` if that fails, or adds nothing.
    fn letrec_found(&mut self, bindings: &[(Sym, TyId, ExpId)]) -> Option<Vec<(Sym, TyId, ExpId)>> {
        let any = Effect::atom(Atom::Read(Region::Globals));
        let mut types: Vec<TyId> = bindings.iter().map(|b| b.1).collect();
        for _ in 0..=bindings.len() + 1 {
            let depth = self.env.len();
            self.env.extend(bindings.iter().zip(&types).map(|((n, _, _), t)| (*n, *t)));
            self.known.extend(bindings.iter().enumerate().map(|(i, (n, _, _))| (*n, depth + i)));
            let rdepth = self.recursive.len();
            let group: Vec<(Sym, TyId, ExpId)> = bindings.iter().zip(&types).map(|((n, _, x), t)| (*n, *t, *x)).collect();
            let _ = self.note_termination(&group);
            let mut next = Vec::new();
            let mut ok = true;
            for (i, (_, declared, init)) in bindings.iter().enumerate() {
                let wide = self.with_latent(types[i], &any).unwrap_or(types[i]);
                if self.check(*init, wide).is_err() {
                    ok = false;
                    break;
                }
                let reads = self.globals_read_by(*init);
                next.push(self.with_latent(*declared, &reads).unwrap_or(*declared));
            }
            self.recursive.truncate(rdepth);
            self.truncate_env(depth);
            if !ok {
                return None;
            }
            let same = |a: &[TyId], b: &[TyId]| a.iter().zip(b).all(|(x, y)| self.latent_of(*x) == self.latent_of(*y));
            if same(&next, &types) {
                let declared: Vec<TyId> = bindings.iter().map(|b| b.1).collect();
                if same(&next, &declared) {
                    return None;
                }
                return Some(bindings.iter().zip(next).map(|((n, _, x), t)| (*n, t, *x)).collect());
            }
            types = next;
        }
        None
    }

    /// A group with `->*` members (`marked`), bound at their types from env
    /// slot `base` and its termination noted, at the types found. Its
    /// strongly connected components (by the members each names) are taken
    /// callees first (`components`), so that each is told the types found
    /// of the members it names outside itself: each `->*` member's own
    /// effect found from its `lambda` in one pass, its component's calls of
    /// each other standing for nothing more; then each one's with the
    /// effects of the rest of its component (but a polymorphic one's, which
    /// say its own binders), and `spin` if that reads a member's global, as
    /// `no_reaching_itself` asks; and its binding given the type found, a
    /// call of it still recursion where the group's is. A component of one
    /// that names not itself saw no placeholder, so that pass was its check
    /// (`settled`, its `lambda`'s type); the others are checked again at
    /// the types found, which refuses what they leave out.
    #[allow(clippy::type_complexity)]
    pub(crate) fn arrow_star_group(
        &mut self,
        bindings: &[(Sym, TyId, ExpId)],
        marked: &[bool],
        base: usize,
        globals: bool,
    ) -> R<(Vec<(Sym, TyId, ExpId)>, Vec<Option<TyId>>)> {
        if let Some((_, _, x)) = bindings.iter().zip(marked).find(|((_, _, x), m)| **m && !matches!(self.arena.exp_at(*x), Exp::Lambda { .. })).map(|(b, _)| b) {
            return Err(FxError::at(self.arena.span_of(*x), "`->*` finds a procedure's effect from its `lambda`: define it as one"));
        }
        let names: Vec<Sym> = bindings.iter().map(|b| b.0).collect();
        let poly: Vec<bool> = bindings.iter().map(|b| matches!(self.arena.get(self.arena.resolve(b.1)), Ty::Poly { .. })).collect();
        let refs: Vec<Vec<usize>> = bindings
            .iter()
            .map(|(_, _, x)| {
                let free = self.free_vars(*x);
                (0..names.len()).filter(|j| free.contains(&names[*j])).collect()
            })
            .collect();
        let mut out: Vec<(Sym, TyId, ExpId)> = bindings.to_vec();
        let mut settled = vec![None; names.len()];
        for comp in components(&refs) {
            if !comp.iter().any(|i| marked[*i]) {
                continue;
            }
            let (mut own, mut lts) = (Vec::new(), Vec::new());
            for &i in &comp {
                let (o, lt) = match marked[i] {
                    false => (self.latent_of(out[i].1).unwrap_or_default(), None),
                    true => {
                        let (lt, o) = self.arrow_star_latent(out[i].1, out[i].2)?;
                        (o, Some(lt))
                    }
                };
                own.push(o);
                lts.push(lt);
            }
            let alone = comp.len() == 1 && !refs[comp[0]].contains(&comp[0]);
            for (k, &i) in comp.iter().enumerate() {
                if !marked[i] {
                    continue;
                }
                let mut eff = Effect::pure();
                for (l, &j) in comp.iter().enumerate() {
                    if j == i || !poly[j] {
                        eff = eff.union(&own[l]);
                    }
                }
                // A group of globals (or a module's, which a global may
                // hold) that reads any global may reach itself (`no_reaching_itself`).
                if names.iter().any(|m| eff.contains(Atom::Read(Region::Global(*m)))) || (globals && eff.contains(Atom::Read(Region::Globals))) {
                    eff = eff.union(&Effect::atom(Atom::Spin));
                }
                let (old, found) = (out[i].1, self.with_latent(out[i].1, &eff).expect("`->*` reads as a `subr`"));
                self.env.set_ty(base + i, found);
                for r in self.recursive.iter_mut().filter(|r| **r == (names[i], old)) {
                    r.1 = found;
                }
                for w in self.spin_why.iter_mut().filter(|w| w.0 == (names[i], old)) {
                    w.0.1 = found;
                }
                if let Some(m) = self.member_spins.remove(&(names[i], old)) {
                    self.member_spins.insert((names[i], found), m);
                }
                out[i].1 = found;
                if alone && self.holes.is_none() {
                    settled[i] = lts[k];
                }
            }
        }
        Ok((out, settled))
    }

    /// The latent effect of `t`, a `subr` under any `poly`s.
    pub(crate) fn latent_of(&self, t: TyId) -> Option<Effect> {
        match self.arena.get(self.arena.resolve(t)) {
            Ty::Poly { body, .. } => self.latent_of(*body),
            Ty::Subr { effect, .. } => Some(effect.clone()),
            _ => None,
        }
    }

    /// Subeffecting with effect variables' bounds (`TODO.md` §226): each
    /// atom of `a` is within `b`, or is a variable whose bound is.
    pub(crate) fn effect_le(&self, a: &Effect, b: &Effect) -> bool {
        self.effect_le_by(a, b, &|v| self.arena.effect_bound(v).cloned())
    }

    /// [`effect_le`](Self::effect_le), the bounds of variables as `bound`
    /// gives them: a comparison's labels' as well (`BinderEnv`). A bound
    /// names only the binders before its own, so this ends.
    fn effect_le_by(&self, a: &Effect, b: &Effect, bound: &dyn Fn(DVar) -> Option<Effect>) -> bool {
        a.0.iter().all(|x| {
            Effect::atom(*x).within(b) || matches!(x, Atom::Var(v) if bound(*v).is_some_and(|bv| self.effect_le_by(&bv, b, bound)))
        })
    }

    /// [`effect_le`](Self::effect_le) within a comparison of types, whose
    /// binders' labels have the bounds `env` gives them.
    fn effect_le_in(&self, a: &Effect, b: &Effect, env: &BinderEnv) -> bool {
        self.effect_le_by(a, b, &|v| env.bounds.get(&v).cloned().or_else(|| self.arena.effect_bound(v).cloned()))
    }

    /// The second line of an "is expected here" message, where `got` and
    /// `want` are procedures: the atoms of `got`'s latent effect that
    /// `want`'s does not cover, which the two whole types can bury.
    pub(crate) fn effect_delta(&self, got: TyId, want: TyId) -> String {
        let (Some(g), Some(w)) = (self.latent_of(got), self.latent_of(want)) else { return self.hidden_delta(got, want) };
        let beyond = Effect(g.0.into_iter().filter(|a| !self.effect_le(&Effect::atom(*a), &w)).collect());
        if beyond.is_pure() {
            return self.spec_delta(got, want).to_string();
        }
        // Control beyond it: what a `prompt` would have taken away, which it
        // does only where it delimits (`docs/fx26.md`, "Control, typed").
        let control = beyond.0.iter().any(|a| matches!(a, Atom::Goto(_) | Atom::Comefrom(_)));
        let why = if control { format!("\n  {UNDELIMITED}") } else { String::new() };
        format!("\n  beyond what is expected, it has {}{why}", self.show_effect(&beyond))
    }

    /// `eff` with what it does to data frozen in the heap taken out, since
    /// reading it and making it are pure; or an error, if it writes frozen
    /// data. What it does to data frozen into a place stays: the place
    /// ends, and the atom is what ties a closure that reads the data to it
    /// (`docs/research/soundness-findings.md`, F2), until masking removes
    /// it where the place is no longer seen.
    pub(crate) fn frozen(&mut self, e: ExpId, eff: Effect) -> R<Effect> {
        if !eff.0.iter().any(|a| a.region().is_some_and(Region::is_frozen)) {
            return Ok(eff);
        }
        if let Some(r) = eff.0.iter().find_map(|a| match a {
            Atom::Write(r) | Atom::Init(r) if r.is_frozen() => Some(*r),
            _ => None,
        }) {
            let shown = self.show_region(r);
            return Err(FxError::at(self.arena.span_of(e), format!("this writes frozen data, whose region is `{shown}`")));
        }
        let in_heap = |r: &Region| matches!(r, Region::Frozen(None, _));
        // An I-cell frozen in the heap cannot be filled after, so a wait on
        // one is dropped as masking drops one: leaving `spin`.
        let kept = Effect(eff.0.iter().copied().filter(|a| !matches!(a, Atom::Read(r) | Atom::Alloc(r) | Atom::Await(r) if in_heap(r))).collect());
        self.note_waits_spun(e, &eff, &kept, "on an I-cell frozen in the heap, which nothing can fill");
        Ok(eff.waits_dropped(kept))
    }

    /// A summary of an effect, for a compiler, each a stronger claim on what
    /// the code may do than the one before, so that the greater of two is
    /// the safe one: 0 pure (no atom at all, so no `spin` either), 1 reads
    /// only, 2 anything else, 3 anything else that may also keep its
    /// continuation for later (`comefrom`), write a global, or do what an
    /// effect variable stands for, which a global's value may change
    /// across. `check-env.fx`'s `k-summary` says the same.
    pub fn effect_summary(eff: &Effect) -> u8 {
        if eff.is_pure() {
            0
        } else if eff.0.iter().all(|a| matches!(a, Atom::Read(_))) {
            1
        } else if eff.0.iter().any(|a| matches!(a, Atom::Comefrom(_) | Atom::Var(_) | Atom::App(_) | Atom::Write(Region::Global(_) | Region::Globals))) {
            3
        } else {
            2
        }
    }

    /// Each expression's effect summary ([`Self::effect_summary`]), by
    /// expression: the greater where it was noted twice.
    pub fn effect_summaries_by_exp(&self) -> HashMap<ExpId, u8> {
        let mut out: HashMap<ExpId, u8> = HashMap::default();
        for (e, eff) in &self.facts.effects {
            let k = out.entry(*e).or_insert(0);
            *k = (*k).max(Self::effect_summary(eff));
        }
        out
    }

    /// The same by where each expression starts and ends, in its file (a
    /// `load-module`'s file has positions of its own): the greatest of
    /// those of one span, as the checker written in FX-26's
    /// `checked-effects` are compared with them.
    pub fn effect_summaries(&self) -> HashMap<(u32, u32, u32), u8> {
        let mut out: HashMap<(u32, u32, u32), u8> = HashMap::default();
        for (e, s) in self.effect_summaries_by_exp() {
            let span = self.arena.span_of(e);
            let k = out.entry((span.file.0, span.start, span.end)).or_insert(s);
            *k = (*k).max(s);
        }
        out
    }

    /// Call `e`, of `flatarray-ref` or `flatarray-set!` instantiated as
    /// `inst`, of an integer element (`i32`, `u32`, `i64`, `u64`): its
    /// layout noted (`Datum::Layout`; the FX-26 checker's `k-note-flat-at`),
    /// which register code gives its primitive, so that machine code reads
    /// or writes the element with no look at the layout but one compare
    /// (`%fx26-flatarray-ref-at`, `%fx26-flatarray-set-at!`; Heist's
    /// `fx26-surprises.md`, entry 51). An `f64`'s and an `f32`'s are left to
    /// `%fx26-flatarray-ref`, whose raw `f64` the machines read.
    pub(crate) fn note_flat_at(&mut self, e: ExpId, inst: TyId) {
        let Some(&s) = self.facts.standard_operator.get(&e) else { return };
        let read = match self.interner.name(s) {
            "flatarray-ref" => true,
            "flatarray-set!" => false,
            _ => return,
        };
        let Ty::Subr { params, result, .. } = self.arena.get(self.arena.resolve(inst)).clone() else { return };
        let element = if read { result } else if let [_, _, t] = params[..] { t } else { return };
        if let Ty::Base(b) = *self.arena.get(self.arena.resolve(element))
            && let Some(code) = flat_code(self.interner.name(b))
            && (fixpt_heap::layout::FLAT_I32..=fixpt_heap::layout::FLAT_U64).contains(&code)
        {
            self.facts.datum.insert(e, Datum::Layout(code as usize));
        }
    }

    /// Whether `s`, where it is used, is the initial environment's binding.
    pub(crate) fn is_standard(&self, s: Sym) -> bool {
        self.env.rpos(s).is_some_and(|i| i < self.standard_len)
    }

    /// The standard operations a rule checks at each call, by their name
    /// there: named only as a call's operator, so that no other name, and
    /// no procedure given one, can call them unchecked (F15, F16).
    pub(crate) fn second_class(&self, s: Sym) -> bool {
        matches!(self.interner.name(s), "cwcc" | "certify-length" | "certify-acyclic" | "certify-nat" | "native-procedure" | "%stage" | "%eqv?" | "%data->bytes" | "%bytes->data" | "%mapping->file" | "%mmap-mapping-file" | "%mmap-mapping-store" | "%mapping-store-add!" | "%mapping-store-merge!" | "%mapping-store-commit!")
    }

    pub(crate) fn named_only_to_call(&self, span: fixpt_read::Span, s: Sym) -> FxError {
        let n = self.interner.name(s);
        FxError::at(span, format!("`{n}` is named only to call it: its calls are checked where it is named"))
    }

    /// Whether `m` is `#%fx`, the module of the standard bindings, which
    /// nothing binds: `(with #%fx n)` is the standard `n` wherever it is,
    /// shadowed or redefined (`TODO.md` §46).
    pub(crate) fn is_fx_module(&self, m: Sym) -> bool {
        self.interner.name(m) == "#%fx"
    }

    /// Whether `m` is `#%toplevel`, the top level's module, which nothing
    /// binds: `(with #%toplevel n)` is the top level's `n` as it is where it
    /// is named, whatever binds `n` between: what a template's free name
    /// expands to (`typed-macros.md`, item 5).
    pub(crate) fn is_toplevel_module(&self, m: Sym) -> bool {
        self.interner.name(m) == "#%toplevel"
    }

    /// Whether `m` is a module only a name is, `#%fx` or `#%toplevel`.
    pub(crate) fn is_named_module(&self, m: Sym) -> bool {
        self.is_fx_module(m) || self.is_toplevel_module(m)
    }

    /// Where `s` is bound where it is named, of what may be seen there (a
    /// file loaded sees the standard environment alone: `hidden`), the
    /// innermost; and where the top level binds it, the newest of the
    /// program's globals of that name, else the standard binding.
    fn scope_pos(&self, s: Sym, top: bool) -> Option<usize> {
        let hidden = self.hidden.map(|(e, _)| e);
        let seen = |i: usize| !hidden.is_some_and(|(a, b)| (a..b).contains(&i)) || self.shared_globals.contains(&s);
        let i = self.env.positions(s).find(|i| seen(*i) && (!top || *i < self.standard_len || self.global_slots.contains(i)))?;
        if i < self.standard_len && self.in_built_in == 0 && built_in_only(self.interner.name(s)) {
            return None;
        }
        Some(i)
    }

    /// What to hide to read as the top level reads (`(select #%toplevel T)`),
    /// or, `standard`, as the standard environment does (`(select #%fx T)`):
    /// what the form being checked binds, or all past the standard
    /// environment. In a file loaded, which sees the standard environment
    /// alone, its top level is that.
    pub(crate) fn toplevel_hidden(&self, standard: bool) -> ((usize, usize), (usize, usize)) {
        let (env, ds) = (self.env.len(), self.dscope.len());
        match self.form_began {
            Some((e, d)) if !standard && self.hidden.is_none() => ((e, env), (d, ds)),
            _ => ((self.standard_len, env), (self.standard_dscope, ds)),
        }
    }

    /// Whether `s` is `#%toplevel:n`, the top level's `n` (a template's free
    /// name: `typed-macros.md`, "Decided: a template's free description
    /// names, one qualified name each").
    pub(crate) fn is_toplevel_qualified(&self, s: Sym) -> bool {
        self.interner.name(s).starts_with("#%toplevel:")
    }

    /// `n`, of `#%toplevel:n`.
    pub(crate) fn toplevel_unqualified(&mut self, s: Sym) -> Option<Sym> {
        let n = self.interner.name(s).strip_prefix("#%toplevel:")?.to_string();
        Some(self.interner.intern(&n))
    }

    /// What `read` gives, read as the top level reads, as `(select
    /// #%toplevel T)` reads `T`: what the form being checked binds hidden,
    /// and no module's `include`s around it consulted.
    pub(crate) fn at_toplevel<T>(&mut self, read: impl FnOnce(&mut Self) -> T) -> T {
        let outer = self.hidden.replace(self.toplevel_hidden(false));
        let includes = std::mem::replace(&mut self.include_scope, 0);
        let r = read(self);
        self.hidden = outer;
        self.include_scope = includes;
        r
    }

    /// Where the top level binds `s` ([`Self::scope_pos`]).
    pub(crate) fn toplevel_pos(&self, s: Sym) -> Option<usize> {
        self.scope_pos(s, true)
    }

    /// Whether `(with #%toplevel s)` is the plain `s`: nothing shadows the
    /// top level's `s` where it is named.
    pub(crate) fn toplevel_unshadowed(&self, s: Sym) -> bool {
        self.toplevel_pos(s).is_some_and(|i| self.scope_pos(s, false) == Some(i))
    }

    /// The standard binding of `s`'s type, whatever binds `s` since.
    pub(crate) fn standard_type(&self, s: Sym) -> Option<TyId> {
        self.env.positions(s).find(|i| *i < self.standard_len).map(|i| self.env[i].1)
    }

    /// Notes `e`, a `(with #%fx n)` where nothing shadows `n`, as the plain
    /// `n` it is (`fx_plain`, the fact -502), for the compilers, which read
    /// it so (`Compiler::exp_at`); once, by the application it is the
    /// operator of, or else by the `with`, as `k-note-fx-plain` does.
    pub(crate) fn plain_fx(&mut self, e: ExpId) {
        if let Exp::With { module, body } = *self.arena.exp_at(e)
            && let Exp::Var(n) = *self.arena.exp_at(body)
            && ((self.is_fx_module(module) && self.is_standard(n)) || (self.is_toplevel_module(module) && self.toplevel_unshadowed(n)))
        {
            self.facts.fx_plain.insert(e, body);
        }
    }

    /// Notes `e`, a syscall's call's operator `(the T %syscallN)`, which
    /// gives it its declared effect (`syscall.rs`), as the plain
    /// `%syscallN` it is, as `plain_fx` notes a `with`, as
    /// `k-note-sys-plain` does.
    pub(crate) fn plain_syscall(&mut self, e: ExpId) {
        if let Exp::The { exp, .. } = *self.arena.exp_at(e)
            && let Exp::Var(n) = *self.arena.exp_at(exp)
            && self.interner.name(n).starts_with("%syscall")
            && self.is_standard(n)
        {
            self.facts.fx_plain.insert(e, exp);
        }
    }

    /// The standard type of `(with module body)`, if `module` is `#%fx` and
    /// `body` a standard name whose type is polymorphic.
    pub(crate) fn fx_poly(&self, module: Sym, body: ExpId) -> Option<TyId> {
        let Exp::Var(n) = *self.arena.exp_at(body) else { return None };
        let t = if self.is_fx_module(module) {
            self.standard_type(n)
        } else if self.is_toplevel_module(module) {
            self.toplevel_pos(n).filter(|i| self.broken.get(&n).is_none_or(|(b, _)| b != i)).map(|i| self.env[i].1)
        } else {
            None
        };
        t.filter(|t| matches!(self.arena.get(*t), Ty::Poly { .. }))
    }

    /// The standard name `e` refers to, if it refers to one: a variable the
    /// initial environment binds where it is used, `(with #%fx n)`, or
    /// `(with #%toplevel n)` where the top level's `n` is the standard one.
    /// Every rule for a standard operation asks this.
    pub(crate) fn standard_ref(&self, e: ExpId) -> Option<Sym> {
        match self.arena.exp_at(e) {
            Exp::Var(s) if self.is_standard(*s) => Some(*s),
            Exp::With { module, body } if self.is_fx_module(*module) => match self.arena.exp_at(*body) {
                Exp::Var(n) if self.standard_type(*n).is_some() => Some(*n),
                _ => None,
            },
            Exp::With { module, body } if self.is_toplevel_module(*module) => match self.arena.exp_at(*body) {
                Exp::Var(n) if self.toplevel_pos(*n).is_some_and(|i| i < self.standard_len) => Some(*n),
                _ => None,
            },
            _ => None,
        }
    }

    fn synth_node(&mut self, e: ExpId) -> R<(TyId, Effect)> {
        let span = self.arena.span_of(e);
        // Each large arm its own function, out of this one: every level of
        // nesting has this frame, which a debug build makes room in for
        // every local of every arm.
        match self.arena.exp_at(e).clone() {
            Exp::Var(s) if self.second_class(s) && self.is_standard(s) && self.operator_at != Some(e) => {
                Err(self.named_only_to_call(span, s))
            }
            Exp::Var(s) => match self.lookup(s) {
                Some(t) if self.shared_globals.contains(&s) => Ok((self.strengthened(t), self.naming_effect(s, t))),
                Some(t) => Ok((t, self.naming_effect(s, t))),
                None => match self.broken_why(s) {
                    Some(why) => Err(FxError::at(span, format!("`{}` is broken, {why}: define it again to use it", self.interner.name(s)))),
                    None => Err(FxError::at(span, crate::top::unbound_says(self.interner.name(s)))),
                },
            },
            Exp::Int(_) => Ok((self.int, Effect::pure())),
            Exp::Bool(_) => Ok((self.bool_, Effect::pure())),
            Exp::Str(_) => Ok((self.string, Effect::pure())),
            Exp::Char(_) => Ok((self.char_, Effect::pure())),
            Exp::Float(_) => Ok((self.f64_, Effect::pure())),
            Exp::Symbol(_) => Ok((self.symbol, Effect::pure())),
            Exp::Quote { ty, .. } => Ok((ty, Effect::pure())),
            Exp::Materialize { kind, ty, form } => self.synth_materialize(e, kind, ty, form),
            Exp::Unit => Ok((self.unit, Effect::pure())),
            Exp::Lambda { .. } => self.synth_lambda(e, None),
            Exp::RLambda { region, lambda } => self.synth_rlambda(e, region, lambda, None),
            Exp::App { fun, args } => self.synth_app(e, fun, &args, None),
            Exp::The { .. } => self.synth_node_the(e),
            Exp::Convention { .. } => self.synth_node_convention(e),
            Exp::PLambda { .. } => self.synth_node_p_lambda(e),
            Exp::Proj { .. } => self.synth_node_proj(e),
            Exp::If { .. } => self.synth_node_if(e),
            Exp::Letrec { bindings, body } => self.letrec(e, &bindings, body, None),
            Exp::Let { .. } => self.synth_node_let(e),
            Exp::Prompt { tag, body, handler } => self.synth_prompt(e, tag, body, handler),
            Exp::Module(items) => self.synth_module(e, &items),
            Exp::With { module, body } => self.synth_with(e, module, body),
            // The region's name is a variable too, of type `(place r)`,
            // when the form makes a place: to allocate in (`rcons`).
            Exp::LetRegion { .. } => self.synth_node_let_region(e),
            Exp::Bloblet { op, args } => self.synth_bloblet(e, op, &args, None),
            Exp::Product(..) => self.synth_node_product(e),
            Exp::Extract(..) => self.synth_node_extract(e),
            Exp::Sum(tag, x) => {
                let (t, eff) = self.synth(x)?;
                let t = self.arena.ty(Ty::Sum(vec![(tag, t)], Region::DATA));
                let eff = self.mask(e, &eff, t);
                Ok((t, eff))
            }
            Exp::TagCase { scrutinee, arms, els } => self.synth_tagcase(e, scrutinee, &arms, &els, None),
            Exp::Begin(..) => self.synth_node_begin(e),
        }
    }

    /// `Exp::The`, of `synth_node`.
    fn synth_node_the(&mut self, e: ExpId) -> R<(TyId, Effect)> {
        let span = self.arena.span_of(e);
        let Exp::The { ty, exp } = self.arena.exp_at(e).clone() else { unreachable!("synth_node: not a The") };
        if self.arena.withs.sealed.contains_key(&ty) && matches!(self.arena.get(ty), Ty::Link(None)) {
            return self.the_sealed(ty, exp);
        }
        let ty = self.resolve_selects(ty, span)?;
        let eff = self.check(exp, ty)?;
        // `(the (arrayof T R) (make-array n …))`: the region said,
        // the length kept (`TODO.md` §77).
        let ty = match self.arena.exp_at(exp).clone() {
            Exp::App { fun, args } => self.array_sized(exp, fun, &args, ty),
            _ => ty,
        };
        Ok((ty, eff))
    }

    /// `Exp::Convention`, of `synth_node`.
    fn synth_node_convention(&mut self, e: ExpId) -> R<(TyId, Effect)> {
        let span = self.arena.span_of(e);
        let Exp::Convention { conv, exp } = self.arena.exp_at(e).clone() else { unreachable!("synth_node: not a Convention") };
        let (t, eff) = self.synth(exp)?;
        let t = self.arena.resolve(t);
        let Ty::Subr { conv: from, effect, params, result, spec } = self.arena.get(t).clone() else {
            return Err(FxError::at(span, format!("`convention` takes a procedure, and this is a {}", self.show_ty(t))));
        };
        if from != conv {
            if from == Conv::Held && matches!(conv, Conv::Var(_)) {
                return Err(FxError::at(span, "a convention binder is of the program's own state: convert the procedure, of another, to `native` first"));
            }
            self.convert_at(e, conv, params.len(), from == Conv::Held);
        }
        Ok((self.arena.ty(Ty::Subr { conv, effect, params, result, spec }), eff))
    }

    /// `Exp::PLambda`, of `synth_node`.
    fn synth_node_p_lambda(&mut self, e: ExpId) -> R<(TyId, Effect)> {
        let span = self.arena.span_of(e);
        let Exp::PLambda { binders, body } = self.arena.exp_at(e).clone() else { unreachable!("synth_node: not a PLambda") };
        self.note_generalized(e, &binders, false);
        let (t, eff) = self.synth(body)?;
        if !self.generalizable(body, &eff) {
            return Err(FxError::at(span, format!("a `plambda` body must be pure, and this one has {}", self.show_effect(&eff))));
        }
        Ok((self.arena.ty(Ty::Poly { binders, body: t }), eff))
    }

    /// `Exp::Proj`, of `synth_node`.
    fn synth_node_proj(&mut self, e: ExpId) -> R<(TyId, Effect)> {
        let span = self.arena.span_of(e);
        let Exp::Proj { body, args } = self.arena.exp_at(e).clone() else { unreachable!("synth_node: not a Proj") };
        let (t, eff) = self.synth(body)?;
        let Ty::Poly { binders, body: inner } = self.arena.get(t).clone() else {
            return Err(FxError::at(span, format!("`proj` needs a polymorphic value, not a {}", self.show_ty(t))));
        };
        if binders.len() != args.len() {
            return Err(FxError::at(span, format!("this `poly` binds {} description(s); `proj` gave {}", binders.len(), args.len())));
        }
        let mut map = HashMap::default();
        let mut given = Vec::new();
        for ((v, k), d) in binders.iter().zip(args) {
            let d = self.d_as_kind(d, *k);
            // A function given as a `select`: resolved first.
            let d = match d {
                D::Fun(f) | D::Type(f) if matches!(k, Kind::Arrow(_)) && matches!(self.arena.get(f), Ty::Select(..)) => {
                    D::Fun(self.resolve_selects(f, span)?)
                }
                // A type given, its `select`s resolved, as an
                // annotation's are: a type a module re-exports may be
                // inside it.
                D::Type(x) => D::Type(self.resolve_selects(x, span)?),
                // An effect given, likewise: an effect a module
                // re-exports, `(select m e)`, may be in it.
                D::Effect(x) => {
                    let unit = self.unit;
                    let carrier = self.arena.ty(Ty::Subr { conv: self.conv_default, effect: x, params: Vec::new(), result: unit, spec: None });
                    let resolved = self.resolve_selects(carrier, span)?;
                    match self.arena.get(resolved).as_subr() {
                        Some((x, _, _)) => D::Effect(x),
                        None => unreachable!("a subroutine resolved is one"),
                    }
                }
                d => d,
            };
            if !self.d_fits(&d, *k) {
                let word = self.kind_word(*k);
                return Err(FxError::at(span, format!("`{}` is bound as a {word}, and the description given is not one", self.interner.name(self.arena.dvar_name(*v)))));
            }
            if matches!(d, D::Conv(Conv::Held)) {
                return Err(FxError::at(
                    span,
                    format!(
                        "`{}` is a convention binder, of the program's own state, and the convention given is of another (`TODO.md` §352): its procedures are converted, not instantiated at",
                        self.interner.name(self.arena.dvar_name(*v))
                    ),
                ));
            }
            if self.record_types {
                given.push(d.clone());
            }
            map.insert(*v, d);
        }
        if self.record_types {
            self.facts.proj_args.insert(e, given);
        }
        self.check_bounds(&binders, &map, span)?;
        self.check_distinct(&binders, &map, inner, span)?;
        self.check_finite_sizes(&binders, &map, inner, span)?;
        let result = self.subst(inner, &map);
        self.no_hidden_knot(inner, &map, span)?;
        let result = self.spin_for_cyclic(inner, result, &map);
        self.no_knot(result, span)?;
        let eff = self.mask(e, &eff, result);
        Ok((result, eff))
    }

    /// `Exp::If`, of `synth_node`.
    fn synth_node_if(&mut self, e: ExpId) -> R<(TyId, Effect)> {
        let span = self.arena.span_of(e);
        let Exp::If { test, then, els } = self.arena.exp_at(e).clone() else { unreachable!("synth_node: not a If") };
        let (tt, te) = self.synth(test)?;
        if !self.subtype(tt, self.bool_) {
            return Err(FxError::at(self.arena.span_of(test), "an `if` test must be a bool"));
        }
        let certified = self.acyclic_test(test);
        self.certified.extend(certified);
        let lengths = self.length_test(test);
        self.certified_lengths.extend(lengths.clone());
        let nats = self.nat_test(test);
        self.certified_nats.extend(nats);
        let (yes, no) = self.test_facts(test);
        let (narrow_yes, narrow_no) = self.narrowings(test);
        let depth = self.size_facts.len();
        let narrowed = (self.narrowed.len(), self.path_narrowed.len());
        let dead = [self.dead_branch(e, 0, &narrow_yes), self.dead_branch(e, 1, &narrow_no)];
        self.size_facts.extend(yes);
        self.push_narrowings(narrow_yes);
        let a = if dead[0] { Ok((self.void, Effect::pure())) } else { self.synth(then) };
        self.size_facts.truncate(depth);
        self.narrowed.truncate(narrowed.0);
        self.path_narrowed.truncate(narrowed.1);
        if certified.is_some() {
            self.certified.pop();
        }
        if lengths.is_some() {
            self.certified_lengths.pop();
        }
        if nats.is_some() {
            self.certified_nats.pop();
        }
        let (a, ae) = a?;
        self.size_facts.extend(no);
        self.push_narrowings(narrow_no);
        let b = if dead[1] { Ok((self.void, Effect::pure())) } else { self.synth(els) };
        self.size_facts.truncate(depth);
        self.narrowed.truncate(narrowed.0);
        self.path_narrowed.truncate(narrowed.1);
        let (b, be) = b?;
        // `nil`, beside another branch, is what that is if `nil` is
        // one (`TODO.md` §48); beside `nil`, the type `nil`; beside
        // a pair, the pair that may be `nil`.
        let [a, b] = self.join_with_nil(&[a, b])[..] else { unreachable!() };
        let Some(t) = self.branch_join(a, b, 0) else {
            return Err(FxError::at(span, format!("the branches are a {} and a {}", self.show_ty(a), self.show_ty(b))));
        };
        let eff = self.mask(e, &te.union(&ae).union(&be), t);
        Ok((t, eff))
    }

    /// `Exp::Let`, of `synth_node`.
    fn synth_node_let(&mut self, e: ExpId) -> R<(TyId, Effect)> {
        let span = self.arena.span_of(e);
        let Exp::Let { bindings, body } = self.arena.exp_at(e).clone() else { unreachable!("synth_node: not a Let") };
        let mut eff = Effect::pure();
        let mut bound = Vec::new();
        // Where the bindings will be in `env`.
        let base = self.env.len();
        for (i, (n, init)) in bindings.iter().enumerate() {
            let (t, ie) = self.synth(*init)?;
            eff = eff.union(&ie);
            if self.is_lambda(*init) {
                self.known.insert((*n, base + i));
            }
            // A path to a module keeps the path's types (`module_path_type`).
            bound.push((*n, t, self.module_path_type(*init)));
        }
        let depth = self.env.len();
        let named = self.skolems.len();
        for ((n, t, kept), (_, init)) in bound.into_iter().zip(bindings.iter()) {
            if let Some((k, at)) = kept {
                let k = self.kept_here(k, at);
                self.env.push((n, k));
                continue;
            }
            let opened_from = self.skolems.len();
            let opened = self.name_nat(n, t);
            if self.record_types && opened != t {
                let vars = self.skolems[opened_from..].to_vec();
                self.facts.let_opened.insert(*init, (opened, vars));
            }
            self.env.push((n, opened));
        }
        let r = self.synth(body);
        self.truncate_env(depth);
        let r = r.and_then(|(t, be)| Ok((self.forget_nats(named, t, span)?, be)));
        self.skolems.truncate(named);
        let (t, be) = r?;
        let eff = self.mask(e, &eff.union(&be), t);
        Ok((t, eff))
    }

    /// `Exp::LetRegion`, of `synth_node`.
    fn synth_node_let_region(&mut self, e: ExpId) -> R<(TyId, Effect)> {
        let span = self.arena.span_of(e);
        let Exp::LetRegion { form, region, body } = self.arena.exp_at(e).clone() else { unreachable!("synth_node: not a LetRegion") };
        let name = self.arena.dvar_name(region);
        let rt = self.arena.ty(Ty::Place(Region::Var(region)));
        let depth = self.env.len();
        if !matches!(form, RegionForm::Region | RegionForm::Freeze(_)) {
            self.env.push((name, rt));
        }
        if matches!(form, RegionForm::Freeze(_)) {
            self.freezing.push((region, false));
        }
        let r = self.synth(body);
        let written = if matches!(form, RegionForm::Freeze(_)) { self.freezing.pop().expect("pushed").1 } else { true };
        self.truncate_env(depth);
        let (t, eff) = r?;
        // A `letfreeze`'s value leaves with its region's data frozen:
        // `r` made `const`, unless something in it could still write.
        let t = if let RegionForm::Freeze(into) = form {
            if self.writes_in(t, Region::Var(region)) {
                let name = self.interner.name(name);
                return Err(FxError::at(span, format!("the value of `letfreeze {name}` could still write its region's data: its type is {}", self.show_ty(t))));
            }
            self.subst(t, &HashMap::from_iter([(region, D::Region(Region::Frozen(into, !written)))]))
        } else {
            t
        };
        self.close_region(e, form.keyword(), region, t, eff)
    }

    /// `Exp::Product`, of `synth_node`.
    fn synth_node_product(&mut self, e: ExpId) -> R<(TyId, Effect)> {
        let Exp::Product(fields) = self.arena.exp_at(e).clone() else { unreachable!("synth_node: not a Product") };
        let mut eff = Effect::pure();
        let mut tys = Vec::new();
        for (l, x) in &fields {
            let (t, xe) = self.synth(*x)?;
            eff = eff.union(&xe);
            tys.push((*l, t));
        }
        let t = self.arena.ty(Ty::Product(tys, Region::DATA));
        let eff = self.mask(e, &eff, t);
        Ok((t, eff))
    }

    /// `Exp::Extract`, of `synth_node`.
    fn synth_node_extract(&mut self, e: ExpId) -> R<(TyId, Effect)> {
        let span = self.arena.span_of(e);
        let Exp::Extract(x, label) = self.arena.exp_at(e).clone() else { unreachable!("synth_node: not a Extract") };
        let (pt, eff) = self.synth(x)?;
        // A blobref to a flat product: one to its field, at its offset.
        if let Some((b, f)) = self.blobref_parts(pt) {
            let Some((at, g)) = self.flat_field(f, label) else {
                return Err(FxError::at(span, format!("a {} has no `{}` laid out", self.show_ty(pt), self.interner.name(label))));
            };
            self.facts.datum.insert(e, Datum::BlobrefField(at));
            let t = self.blobref_of(b, g);
            let eff = self.mask(e, &eff, t);
            return Ok((t, eff));
        }
        let Ty::Product(fields, region) = self.arena.get(pt).clone() else {
            return Err(FxError::at(self.arena.span_of(x), format!("a product is expected here, and this is a {}", self.show_ty(pt))));
        };
        let Some(i) = fields.iter().position(|(l, _)| *l == label) else {
            return Err(FxError::at(span, format!("a {} has no `{}`", self.show_ty(pt), self.interner.name(label))));
        };
        let mut eff = eff;
        Self::read_data_at(&mut eff, region);
        self.facts.datum.insert(e, Datum::Field(i));
        let t = fields[i].1;
        let eff = self.mask(e, &eff, t);
        Ok((t, eff))
    }

    /// Reading a sum or product at `region`: an effect on its place where
    /// it is placed (`(read (acyclic p))`, as reading data frozen into a
    /// place is, so that what reads it is tied to the place); nothing of
    /// the heap's, which never ends (`docs/fx26.md`, "Sums and products in a
    /// place").
    pub(crate) fn read_data_at(eff: &mut Effect, region: Region) {
        if !matches!(region, Region::Frozen(None, _)) {
            eff.0.insert(Atom::Read(region));
        }
    }

    /// `Exp::Begin`, of `synth_node`.
    fn synth_node_begin(&mut self, e: ExpId) -> R<(TyId, Effect)> {
        let Exp::Begin(items) = self.arena.exp_at(e).clone() else { unreachable!("synth_node: not a Begin") };
        let mut eff = Effect::pure();
        let mut last = self.unit;
        for i in &items {
            let (t, ie) = self.synth(*i)?;
            eff = eff.union(&ie);
            last = t;
        }
        let eff = self.mask(e, &eff, last);
        Ok((last, eff))
    }


    // --------------------------------------------------------------- masking
    /// Remove from `effect` what cannot be observed outside expression `e`,
    /// whose type is `result`. See the module docs for the rule.
    /// `(letrena r …)`'s or `(letreap r …)`'s body, of type `t` and effect
    /// `eff`, closed: its
    /// value may not mention `r`, and no continuation captured in it may
    /// outlive it; what it does to `r` is masked, as nothing outside can
    /// name `r`.
    pub(crate) fn close_region(&mut self, e: ExpId, form: &str, r: DVar, t: TyId, eff: Effect) -> R<(TyId, Effect)> {
        let span = self.arena.span_of(e);
        let name = self.interner.name(self.arena.dvar_name(r)).to_string();
        let mut in_t = HashSet::default();
        self.regions_in(t, &mut in_t);
        if in_t.contains(&Region::Var(r)) {
            return Err(FxError::at(span, region_escapes(form, &name, &self.show_ty(t))));
        }
        let masked = self.mask(e, &eff, t);
        if masked.0.iter().any(|a| matches!(a, Atom::Comefrom(_))) {
            return Err(FxError::at(span, region_captured(form, &name, &self.show_effect(&masked))));
        }
        Ok((t, masked))
    }

    /// Whether a `plambda` body `x` with effect `eff` may be generalized:
    /// pure, as the value restriction has it; or an `rlambda`, under
    /// ascriptions and other `plambda`s, whose effect only allocates. Making
    /// a closure makes no mutable data a type could be generalized over: it
    /// holds only variables bound outside.
    pub(crate) fn generalizable(&self, mut x: ExpId, eff: &Effect) -> bool {
        // A global read: the same whatever the binders, as the body is run
        // once (a `plambda` is erased), so its value is every instance's;
        // a global of a `poly` type given where one is wanted, say (Heist's,
        // `TODO.md` §211, 5).
        let reads_global = |a: &Atom| matches!(a, Atom::Read(Region::Global(_) | Region::Globals));
        if eff.0.iter().all(reads_global) {
            return true;
        }
        loop {
            match self.arena.exp_at(x) {
                Exp::PLambda { body, .. } | Exp::The { exp: body, .. } => x = *body,
                Exp::RLambda { .. } => return eff.0.iter().all(|a| matches!(a, Atom::Alloc(_)) || reads_global(a)),
                _ => return false,
            }
        }
    }

    /// An `rlambda`'s type: its `lambda`'s, told `expected`'s parameter and
    /// result types if it is a subroutine's, with `(read R)` in its latent
    /// effect, since calling it reads the closure; making it allocates in
    /// `R`, the region `region` names.
    pub(crate) fn synth_rlambda(&mut self, e: ExpId, region: ExpId, lambda: ExpId, expected: Option<TyId>) -> R<(TyId, Effect)> {
        let (rt, reff) = self.synth(region)?;
        let Ty::Place(g) = self.arena.get(rt).clone() else {
            return Err(FxError::at(self.arena.span_of(region), format!("a region is expected here, and this is a {}", self.show_ty(rt))));
        };
        let hint = expected.and_then(|t| self.arena.get(t).as_subr());
        let (lt, _) = match hint {
            Some((_, want, result)) => {
                let Exp::Lambda { params, .. } = self.arena.exp_at(lambda) else { unreachable!("parsed") };
                if want.len() != params.len() {
                    let span = self.arena.span_of(e);
                    return Err(FxError::at(span, format!("a subroutine of {} parameter(s) is expected, and this `rlambda` has {}", want.len(), params.len())));
                }
                let spec = expected.and_then(|t| self.spec_of(t));
                self.synth_lambda_as(lambda, Some(&want), Some(result), spec)?
            }
            None => self.synth_lambda(lambda, None)?,
        };
        let Ty::Subr { conv, mut effect, params, result, spec } = self.arena.get(lt).clone() else { unreachable!("a lambda's type") };
        effect.0.insert(Atom::Read(g));
        let t = self.arena.ty(Ty::Subr { conv, effect, params, result, spec });
        let eff = reff.union(&Effect::atom(Atom::Alloc(g)));
        let eff = self.mask(e, &eff, t);
        Ok((t, eff))
    }

    /// Whether `x` is a lambda, under any type abstractions and ascriptions.
    /// Naming `s`: pure, but for a member of a recursive group that may not
    /// end, named in the group. Called, the call says `spin`; given away,
    /// whoever calls it could loop through it, so naming it does.
    pub(crate) fn naming_effect(&self, s: Sym, t: TyId) -> Effect {
        let mut e = Effect::pure();
        if self.recursive.contains(&(s, t)) {
            e.0.insert(Atom::Spin);
        }
        if self.globals_effects && !(self.staged && self.shared_globals.contains(&s)) && self.env.rpos(s).is_some_and(|i| self.global_slots.contains(&i)) {
            e.0.insert(Atom::Read(Region::Global(s)));
        }
        e
    }

    /// Bind `name`, at top level, to a value of type `t`: a global.
    pub(crate) fn push_global(&mut self, name: Sym, t: TyId) {
        let t = self.name_module(name, t);
        self.push_global_kept(name, t);
    }

    /// Bind `name`, at top level, to a value of type `t` as it is: a path's
    /// (`module_path_type`), or one named already.
    pub(crate) fn push_global_kept(&mut self, name: Sym, t: TyId) {
        self.global_slots.insert(self.env.len());
        self.env.push((name, t));
        self.link_aliases(name);
    }

    /// Whether the group `bindings` ends; if not, its members are recursion
    /// that says `spin`, and why is kept for an error.
    /// The member `e` is taken as (`pinned`), if it is.
    pub(crate) fn pinned_type(&self, e: ExpId) -> Option<TyId> {
        self.pinned.iter().rev().find(|(x, _)| *x == e).map(|(_, t)| *t)
    }

    pub(crate) fn note_termination(&mut self, bindings: &[(Sym, TyId, ExpId)]) -> Result<(), String> {
        let ends = self.termination(bindings);
        self.note_ending(bindings, &ends);
        ends
    }

    /// The group `bindings` noted as [`note_termination`](Self::note_termination)
    /// notes it, whether it ends found already (`ends`): at other types of
    /// the same procedures, as `->*` and `define*` find them, it is the same.
    pub(crate) fn note_ending(&mut self, bindings: &[(Sym, TyId, ExpId)], ends: &Result<(), String>) {
        if let Err(why) = ends {
            for (n, t, _) in bindings {
                self.recursive.push((*n, *t));
                self.spin_why.push(((*n, *t), why.clone()));
            }
        }
    }

    /// The waits of `effect`, `e`'s, that `kept` has not, noted with why
    /// they may not end (`waits_spun`).
    fn note_waits_spun(&mut self, e: ExpId, effect: &Effect, kept: &Effect, how: &str) {
        let dropped = Effect(effect.0.iter().copied().filter(|a| matches!(a, Atom::Await(_) | Atom::Receive(_)) && !kept.0.contains(a)).collect());
        if !dropped.is_pure() {
            let why = format!("it waits, {}, {how}", self.show_effect(&dropped));
            self.waits_spun.push((self.arena.span_of(e), why));
        }
    }

    /// An error checking `init` against `t`, the type `n` is declared: at
    /// `init` itself it says so, and, if it is about `spin` and `n`'s group
    /// may not end, why not.
    pub(crate) fn declared_error(&self, n: Sym, t: TyId, init: ExpId, err: FxError) -> FxError {
        if err.span != self.arena.span_of(init) {
            return err;
        }
        let mut msg = format!("`{}` is declared a {}: {}", self.interner.name(n), self.show_ty(t), err.message);
        // Why it may not end: its group's, else the first wait inside it
        // masked or frozen away.
        let at = self.arena.span_of(init);
        let waits = || {
            let inside = self.waits_spun.iter().filter(|(s, _)| s.file == at.file && at.start <= s.start && s.end <= at.end);
            inside.min_by_key(|(s, _)| (s.start, s.end)).map(|(_, why)| why)
        };
        let why = self.spin_why.iter().rev().find(|(k, _)| *k == (n, t)).map(|(_, why)| why).or_else(waits);
        if about_spin(&err.message)
            && let Some(why) = why
        {
            // On the line it is about: before why control was not masked.
            let tail = format!("; it may not end: {why}");
            match msg.find(&format!("\n  {UNDELIMITED}")) {
                Some(i) => msg.insert_str(i, &tail),
                None => msg.push_str(&tail),
            }
        }
        err.reworded(err.span, msg)
    }

    pub fn is_lambda(&self, mut x: ExpId) -> bool {
        loop {
            match self.arena.exp_at(x) {
                Exp::PLambda { body, .. } | Exp::The { exp: body, .. } => x = *body,
                Exp::Lambda { .. } | Exp::RLambda { .. } => return true,
                _ => return false,
            }
        }
    }

    pub(crate) fn mask(&mut self, e: ExpId, effect: &Effect, result: TyId) -> Effect {
        // A write to a region a `letfreeze` is freezing, noted before
        // masking could hide it: that region's data may be cyclic.
        for (v, written) in self.freezing.iter_mut() {
            if effect.0.contains(&Atom::Write(Region::Var(*v))) || effect.0.contains(&Atom::Init(Region::Var(*v))) {
                *written = true;
            }
        }
        if !self.masking || effect.is_pure() {
            return effect.clone();
        }
        let mut visible = HashSet::default();
        NAMED_REFS.with(|r| *r.borrow_mut() = Some(Vec::new()));
        let free = self.free_vars(e);
        let named = NAMED_REFS.with(|r| r.borrow_mut().take()).unwrap_or_default();
        for v in free {
            if let Some(t) = self.lookup(v) {
                self.regions_in(t, &mut visible);
            }
        }
        self.named_regions(named, &mut visible);
        let mut in_result = HashSet::default();
        self.regions_in(result, &mut in_result);
        let kept = Effect(effect.0.iter().copied().filter(|a| Self::mask_keeps(*a, &visible, &in_result)).collect());
        self.note_waits_spun(e, effect, &kept, "on what nothing outside it sees");
        let kept = effect.waits_dropped(kept);
        // Where masking dropped something, noted for the cells' verifier,
        // which masks the expression's cells as it finds them seen.
        if self.record_types && kept.0.len() < effect.0.len() {
            self.facts.masked.insert(e);
        }
        let allocates = |x: &Effect| x.0.iter().any(|a| matches!(a, Atom::Alloc(_)));
        // Masking alone does not show the allocation dead: a closure in
        // the value may hold it, its type saying nothing of the region
        // (`docs/research/soundness-findings.md`, F6). A value of data whose
        // type names the region of all it reaches holds none of it.
        if allocates(effect) && !allocates(&kept) && self.first_order(result) {
            self.facts.no_escape.insert(e);
        }
        kept
    }

    /// What `(with #%toplevel n)` or `(with #%fx n)` names is the top
    /// level's or the standard binding, whatever binds `n` where it is
    /// used: its type's regions are seen, not those of the `n` in scope
    /// (`mask`). Out of line, so that the frames `mask` is inlined into
    /// stay as they were.
    #[inline(never)]
    fn named_regions(&mut self, named: Vec<(bool, Sym)>, visible: &mut HashSet<Region>) {
        for (toplevel, n) in named {
            let t = match (toplevel, self.toplevel_pos(n)) {
                (true, Some(i)) => Some(self.toplevel_type(n, i)),
                (true, None) => None,
                (false, _) => self.standard_type(n),
            };
            if let Some(t) = t {
                self.regions_in(t, visible);
            }
        }
    }

    /// Whether masking keeps atom `a` of an expression's effect: its region
    /// is seen from outside, `visible` (in the types of what the expression
    /// is given), or, for memory and control, in its result's type,
    /// `in_result` (`mask`; the cells' verifier's too). Reads and writes
    /// there are kept too, as Lucassen and Gifford's rule keeps them (Heist's
    /// report, 2026-10-29): dropped, a procedure that writes what it makes
    /// and returns could say only `alloc`, and be instantiated at `acyclic`,
    /// whose data was never written (`regions/result-write-is-kept.fx`).
    pub(crate) fn mask_keeps(a: Atom, visible: &HashSet<Region>, in_result: &HashSet<Region>) -> bool {
        match a.region() {
            None => true,
            // Reading data frozen into a place, or awaiting it, is masked as
            // what is done to the place is: where nothing outside sees the
            // place.
            Some(r @ Region::Frozen(Some(p), _)) if !matches!(a, Atom::Write(_)) => {
                let place = Region::Var(p);
                visible.contains(&r) || visible.contains(&place) || ((in_result.contains(&r) || in_result.contains(&place)) && matches!(a, Atom::Alloc(_)))
            }
            // What else is done to frozen data is never masked: writing it
            // is an error wherever it happens (`frozen`).
            Some(Region::Frozen(..)) => true,
            // Globals' bindings are seen everywhere: never masked.
            Some(Region::Global(_) | Region::Globals) => true,
            Some(r) if visible.contains(&r) => true,
            Some(r) if in_result.contains(&r) => {
                matches!(a, Atom::Read(_) | Atom::Write(_) | Atom::Alloc(_) | Atom::Goto(_) | Atom::Comefrom(_))
            }
            Some(_) => false,
        }
    }

    /// Whether a value of type `t` reaches only storage its type names:
    /// data, references, arrays, cells and bloblets of such, with no
    /// procedure, continuation, tag, key, generative type or type variable
    /// anywhere that could hold what its type does not say.
    fn first_order(&self, t: TyId) -> bool {
        let mut seen = HashSet::default();
        let mut stack = vec![t];
        while let Some(t) = stack.pop() {
            let t = self.arena.resolve(t);
            if !seen.insert(t) {
                continue;
            }
            match self.arena.get(t) {
                Ty::Base(_) | Ty::Nat(_) | Ty::Void | Ty::Nil | Ty::Place(_) => {}
                Ty::Pair(a, b, _, _) => stack.extend([*a, *b]),
                Ty::NList { elem: a, .. } | Ty::Ref(a, _) | Ty::Array(a, _, _) | Ty::ICell(a, _) => stack.push(*a),
                Ty::Bloblet { fields, .. } => stack.extend(fields),
                Ty::Product(ps, _) | Ty::Sum(ps, _) => stack.extend(ps.iter().map(|(_, x)| *x)),
                Ty::Union(ms) | Ty::AllOf(ms) => stack.extend(ms.iter().copied()),
                _ => return false,
            }
        }
        true
    }

    /// The value variables free in `e`.
    pub(crate) fn free_vars(&self, e: ExpId) -> Vec<Sym> {
        let mut out = Vec::new();
        self.free_into(e, &mut Vec::new(), &mut out);
        out
    }

    pub(crate) fn free_into(&self, e: ExpId, bound: &mut Vec<Sym>, out: &mut Vec<Sym>) {
        self.free_into_in(e, bound, &mut Vec::new(), out);
    }

    /// `free_into`, `locals` the names in `bound` (by where they are in
    /// it) that a `let` binds to a module written there, with the values
    /// it gives: what a `with` of one binds in its body before it is
    /// checked.
    fn free_into_in(&self, e: ExpId, bound: &mut Vec<Sym>, locals: &mut Vec<(usize, Vec<Sym>)>, out: &mut Vec<Sym>) {
        // The node by reference, not cloned (`TODO.md` §126: its clone
        // was a tenth of the checker's allocations loading kayak's compiler).
        match self.arena.exp_at(e) {
            &Exp::Var(s) => {
                if !bound.contains(&s) && !out.contains(&s) {
                    out.push(s);
                }
            }
            Exp::Int(_) | Exp::Bool(_) | Exp::Str(_) | Exp::Char(_) | Exp::Float(_) | Exp::Symbol(_) | Exp::Quote { .. } | Exp::Materialize { .. } | Exp::Unit => {}
            Exp::Lambda { params, body } => {
                let depth = bound.len();
                bound.extend(params.iter().map(|(n, _)| *n));
                self.free_into_in(*body, bound, locals, out);
                bound.truncate(depth);
            }
            Exp::App { fun, args } => {
                self.free_into_in(*fun, bound, locals, out);
                for a in args {
                    self.free_into_in(*a, bound, locals, out);
                }
            }
            Exp::PLambda { body, .. } | Exp::Proj { body, .. } => self.free_into_in(*body, bound, locals, out),
            Exp::RLambda { region, lambda } => {
                self.free_into_in(*region, bound, locals, out);
                self.free_into_in(*lambda, bound, locals, out);
            }
            &Exp::LetRegion { region, body, .. } => {
                bound.push(self.arena.dvar_name(region));
                self.free_into_in(body, bound, locals, out);
                bound.pop();
            }
            Exp::If { test, then, els } => {
                for x in [test, then, els] {
                    self.free_into_in(*x, bound, locals, out);
                }
            }
            Exp::Letrec { bindings, body } => {
                let depth = bound.len();
                bound.extend(bindings.iter().map(|(n, _, _)| *n));
                for (_, _, init) in bindings.iter() {
                    self.free_into_in(*init, bound, locals, out);
                }
                self.free_into_in(*body, bound, locals, out);
                bound.truncate(depth);
            }
            // Every item sees every name, as a `letrec*`'s (`crate::modorder`).
            Exp::Module(items) => {
                let depth = bound.len();
                for item in items.iter() {
                    match item {
                        crate::ast::ModItem::Abs { up, down, .. } => bound.extend([*up, *down]),
                        crate::ast::ModItem::Desc { .. } => {}
                        crate::ast::ModItem::Val { name, .. } => bound.push(*name),
                        crate::ast::ModItem::Rec(group) => bound.extend(group.iter().map(|(n, _, _)| *n)),
                    }
                }
                for item in items.iter() {
                    match item {
                        crate::ast::ModItem::Val { init, .. } => self.free_into_in(*init, bound, locals, out),
                        crate::ast::ModItem::Rec(group) => {
                            for (_, _, init) in group {
                                self.free_into_in(*init, bound, locals, out);
                            }
                        }
                        _ => {}
                    }
                }
                bound.truncate(depth);
            }
            // The names the module gives, once it is checked; before, none,
            // so that what may be its values counts as free, unless the
            // module is an earlier item of one being ordered, a module as
            // written (`hazard_modules`).
            // The standard `n`: nothing free; for `mask`, the binding named.
            &Exp::With { module, body } if self.is_fx_module(module) => {
                if let Exp::Var(n) = *self.arena.exp_at(body) {
                    NAMED_REFS.with(|r| r.borrow_mut().as_mut().map(|refs| refs.push((false, n))));
                }
            }
            // The top level's `n`: a use of it, whatever binds `n` here;
            // for `mask`, the binding named.
            &Exp::With { module, body } if self.is_toplevel_module(module) => {
                if let Exp::Var(n) = *self.arena.exp_at(body) {
                    NAMED_REFS.with(|r| r.borrow_mut().as_mut().map(|refs| refs.push((true, n))));
                    if !out.contains(&n) {
                        out.push(n);
                    }
                }
            }
            &Exp::With { module, body } => {
                let unbound = !bound.contains(&module);
                if unbound && !out.contains(&module) {
                    out.push(module);
                }
                let depth = bound.len();
                match self.facts.with_vals.get(&e) {
                    Some(vals) => bound.extend(vals.iter().map(|(n, _)| *n)),
                    // Not checked yet: what the expander found the module
                    // gives, of what its body names (`#:relied`), which its
                    // type is held to.
                    None if matches!(self.arena.withs.opened.get(&e), Some(Some(_))) => {
                        let Some(Some(r)) = self.arena.withs.opened.get(&e) else { unreachable!("a record") };
                        bound.extend(r.vals.iter().copied());
                    }
                    None if unbound => {
                        bound.extend(self.hazard_modules.iter().filter(|(m, _)| *m == module).flat_map(|(_, ns)| ns.iter().copied()));
                        // A module in scope, not one of the items being
                        // ordered: its values' names, known from its type.
                        if !self.hazard_items.is_empty()
                            && !self.hazard_items.contains(&module)
                            && let Some(t) = self.lookup(module)
                            && let Ty::Module { vals, .. } = self.arena.get(self.arena.resolve(t))
                        {
                            bound.extend(vals.iter().map(|(n, _)| *n));
                        }
                    }
                    // A module a `let` binds to one written there: its values.
                    None => {
                        let at = bound.iter().rposition(|n| *n == module);
                        if let Some((_, vals)) = locals.iter().rev().find(|(i, _)| Some(*i) == at) {
                            bound.extend(vals.iter().copied());
                        }
                    }
                }
                self.free_into_in(body, bound, locals, out);
                bound.truncate(depth);
            }
            Exp::Let { bindings, body } => {
                for (_, init) in bindings.iter() {
                    self.free_into_in(*init, bound, locals, out);
                }
                let (depth, known) = (bound.len(), locals.len());
                for (k, (n, init)) in bindings.iter().enumerate() {
                    bound.push(*n);
                    if let Some(vals) = self.written_module_values(*init) {
                        locals.push((depth + k, vals));
                    }
                }
                self.free_into_in(*body, bound, locals, out);
                bound.truncate(depth);
                locals.truncate(known);
            }
            Exp::Begin(items) => {
                for i in items {
                    self.free_into_in(*i, bound, locals, out);
                }
            }
            Exp::Prompt { tag, body, handler } => {
                for x in [tag, body, handler] {
                    self.free_into_in(*x, bound, locals, out);
                }
            }
            Exp::The { exp, .. } | Exp::Convention { exp, .. } => self.free_into_in(*exp, bound, locals, out),
            Exp::Bloblet { args, .. } => {
                for a in args {
                    self.free_into_in(*a, bound, locals, out);
                }
            }
            Exp::Product(fields) => {
                for (_, x) in fields {
                    self.free_into_in(*x, bound, locals, out);
                }
            }
            Exp::Extract(x, _) | Exp::Sum(_, x) => self.free_into_in(*x, bound, locals, out),
            Exp::TagCase { scrutinee, arms, els } => {
                self.free_into_in(*scrutinee, bound, locals, out);
                for arm in arms.iter() {
                    let depth = bound.len();
                    bound.extend(arm.names());
                    self.free_into_in(arm.body, bound, locals, out);
                    bound.truncate(depth);
                }
                if let Some((y, body)) = els {
                    bound.push(*y);
                    self.free_into_in(*body, bound, locals, out);
                    bound.pop();
                }
            }
        }
    }

    /// Every region mentioned in type `t`, following recursive types once.
    /// The values a module written as `e`, `(module item …)`, gives, as
    /// its type will say: its definitions not hidden; none known if it
    /// includes others, whose values it gives too.
    fn written_module_values(&self, e: ExpId) -> Option<Vec<Sym>> {
        use crate::ast::ModItem;
        let Exp::Module(items) = self.arena.exp_at(e) else { return None };
        let hidden: Vec<&str> = items
            .iter()
            .filter_map(|it| match it {
                ModItem::Desc { name, .. } => self.interner.name(*name).strip_prefix("§hiddenv:"),
                _ => None,
            })
            .collect();
        let mut vals = Vec::new();
        for it in items {
            let names: Vec<Sym> = match it {
                ModItem::Val { name, .. } => vec![*name],
                ModItem::Rec(bs) => bs.iter().map(|(n, _, _)| *n).collect(),
                _ => Vec::new(),
            };
            for n in names {
                let shown = self.interner.name(n);
                if shown.starts_with("§include") {
                    return None;
                }
                if !shown.starts_with(fixpt_read::INTERNAL) && !hidden.contains(&shown) {
                    vals.push(n);
                }
            }
        }
        Some(vals)
    }

    pub fn regions_in(&self, t: TyId, out: &mut HashSet<Region>) {
        let t = self.arena.resolve(t);
        if let Some(rs) = self.regions_memo.borrow().get(&t) {
            out.extend(rs.iter().copied());
            return;
        }
        let mut seen = crate::ast::TySet::default();
        let mut found = HashSet::default();
        let outer = self.regions_open.replace(false);
        self.regions_walk(t, &mut seen, &mut found);
        // Frozen data mentions the place it is in.
        let places: Vec<Region> = found.iter().filter_map(|r| match r {
            Region::Frozen(Some(p), _) => Some(Region::Var(*p)),
            _ => None,
        }).collect();
        found.extend(places);
        if !self.regions_open.replace(outer) {
            self.regions_memo.borrow_mut().insert(t, found.iter().copied().collect());
        }
        out.extend(found);
    }

    fn regions_walk(&self, t: TyId, seen: &mut crate::ast::TySet, out: &mut HashSet<Region>) {
        let t = self.arena.resolve(t);
        if !seen.insert(t) {
            return;
        }
        match self.arena.get(t).clone() {
            Ty::Base(_) | Ty::Nat(_) | Ty::Void | Ty::Nil | Ty::False | Ty::Var(_) | Ty::Select(..) | Ty::ParamSel(..) | Ty::MemberSel(..) => {}
            Ty::Link(None) => self.regions_open.set(true),
            Ty::Union(ms) | Ty::AllOf(ms) => {
                for m in ms {
                    self.regions_walk(m, seen, out);
                }
            }
            Ty::Link(Some(_)) => unreachable!("resolved"),
            // A description function applied, which cannot be looked into:
            // what it was given; a function, what its body names.
            Ty::App { args: ds, .. } => {
                for d in &ds {
                    for x in self.d_types(d) {
                        self.regions_walk(x, seen, out);
                    }
                    out.extend(self.d_regions(d));
                }
            }
            Ty::Lam { body, .. } => {
                for x in self.d_types(&body) {
                    self.regions_walk(x, seen, out);
                }
                out.extend(self.d_regions(&body));
            }
            Ty::Module { descs, vals, .. } => {
                for (_, x) in descs.iter().chain(&vals) {
                    self.regions_walk(*x, seen, out);
                }
            }
            Ty::Subr { effect, params, result, .. } => {
                out.extend(effect.0.iter().filter_map(|a| a.region()));
                for p in params {
                    self.regions_walk(p, seen, out);
                }
                self.regions_walk(result, seen, out);
            }
            Ty::Poly { body, .. } => self.regions_walk(body, seen, out),
            Ty::Ref(a, r) | Ty::Array(a, _, r) | Ty::ICell(a, r) => {
                out.insert(r);
                self.regions_walk(a, seen, out);
            }
            Ty::Place(r) => {
                out.insert(r);
            }
            Ty::Pair(a, b, r, _) => {
                out.insert(r);
                self.regions_walk(a, seen, out);
                self.regions_walk(b, seen, out);
            }
            Ty::PromptTag { answer: a, payload: b, effect, region: r }
            | Ty::Composable { arg: b, answer: a, effect, region: r, .. } => {
                out.insert(r);
                out.extend(effect.0.iter().filter_map(|x| x.region()));
                self.regions_walk(a, seen, out);
                self.regions_walk(b, seen, out);
            }
            Ty::MarkKey(t, r) => {
                out.insert(r);
                self.regions_walk(t, seen, out);
            }
            Ty::Bloblet { fields, region, .. } => {
                out.insert(region);
                for f in fields {
                    self.regions_walk(f, seen, out);
                }
            }
            // A placed one's region; the heap's frozen data, which never
            // ends and is read purely, is no region to keep track of, as it
            // was before sums and products had one.
            Ty::Product(parts, r) | Ty::Sum(parts, r) => {
                if r != Region::DATA {
                    out.insert(r);
                }
                for (_, t) in parts {
                    self.regions_walk(t, seen, out);
                }
            }
            Ty::NList { elem, region, .. } => {
                out.insert(region);
                self.regions_walk(elem, seen, out);
            }
            // Transparent to safety: what its representation holds, its
            // parameters' regions standing for what it was given.
            Ty::Named { which, args } => {
                let mut inner = HashSet::default();
                self.regions_walk(self.generatives[which as usize].rep, seen, &mut inner);
                out.extend(inner.into_iter().filter(|r| !self.is_generative_param(*r)));
                for d in args {
                    match d {
                        D::Type(t) => self.regions_walk(t, seen, out),
                        D::Region(r) => {
                            out.insert(r);
                        }
                        D::Effect(e) => out.extend(e.0.iter().filter_map(|a| a.region())),
                        D::Conv(_) => {}
                        D::Size(_) => {}
                        D::Fun(_) => {
                            for x in self.d_types(&d) {
                                self.regions_walk(x, seen, out);
                            }
                            out.extend(self.d_regions(&d));
                        }
                    }
                }
            }
        }
    }

    /// The regions of everything in `t` that can be written: storage a
    /// generative type's representation may keep what it was given in.
    pub(crate) fn storage_regions(&self, t: TyId, seen: &mut crate::ast::TySet, out: &mut Vec<Region>) {
        let t = self.arena.resolve(t);
        if !seen.insert(t) {
            return;
        }
        let add = |r: Region, out: &mut Vec<Region>| {
            if !out.contains(&r) {
                out.push(r);
            }
        };
        let kids: Vec<TyId> = match self.arena.get(t).clone() {
            Ty::Ref(a, r) | Ty::Array(a, _, r) | Ty::ICell(a, r) | Ty::MarkKey(a, r) => {
                add(r, out);
                vec![a]
            }
            Ty::Pair(a, b, r, _) => {
                if !r.is_frozen() {
                    add(r, out);
                }
                vec![a, b]
            }
            Ty::Bloblet { fields, region } => {
                if !region.is_frozen() {
                    add(region, out);
                }
                fields
            }
            Ty::Subr { params, result, .. } => params.into_iter().chain([result]).collect(),
            Ty::NList { elem, .. } => vec![elem],
            Ty::Poly { body, .. } => vec![body],
            Ty::Product(ps, _) | Ty::Sum(ps, _) => ps.into_iter().map(|(_, x)| x).collect(),
            Ty::Union(ms) | Ty::AllOf(ms) => ms,
            Ty::PromptTag { answer: a, payload: b, .. } | Ty::Composable { arg: a, answer: b, .. } => vec![a, b],
            // Its representation keeps what it is given at a region of its
            // own parameters, which is the region given here.
            Ty::Named { which, args } => {
                for d in &args {
                    if let D::Region(r) = d
                        && !r.is_frozen()
                    {
                        add(*r, out);
                    }
                }
                [self.generatives[which as usize].rep].into_iter().chain(args.iter().flat_map(|d| self.d_types(d))).collect()
            }
            Ty::App { args, .. } => args.iter().flat_map(|d| self.d_types(d)).collect(),
            _ => vec![],
        };
        for k in kids {
            self.storage_regions(k, seen, out);
        }
    }

    /// Whether `t` is data: built only from base types, `datum`, products
    /// and sums, and pairs and bloblets that are frozen, of data; and type
    /// variables of kind `data`. No procedure, no storage that can be
    /// written, no generative type.
    pub(crate) fn is_data(&self, t: TyId) -> bool {
        self.data_walk(t, &mut Default::default(), None)
    }

    /// Whether `t` is data at `place` (a place variable, or `heap`): data
    /// whose frozen parts are in the heap or in `place`, so that reading it
    /// reads no other place (`(t data p)`, F13).
    pub(crate) fn is_data_at(&self, t: TyId, place: Region) -> bool {
        self.data_walk(t, &mut Default::default(), Some(place))
    }

    /// Where data at region `r` is: the place it is frozen into, or the
    /// place or region it was made at, or else the heap.
    fn data_place(r: Region) -> Region {
        match r {
            Region::Frozen(Some(p), _) | Region::Var(p) => Region::Var(p),
            _ => Region::Heap,
        }
    }

    /// Where the data a `data` variable stands for is: its bound, or the heap.
    fn data_var_place(&self, v: DVar) -> Region {
        self.arena.bound(v).unwrap_or(Region::Heap)
    }

    fn data_walk(&self, t: TyId, seen: &mut crate::ast::TySet, place: Option<Region>) -> bool {
        let t = self.arena.resolve(t);
        if !seen.insert(t) {
            return true;
        }
        let here = |q: Region| place.is_none_or(|p| q == Region::Heap || q == p);
        match self.arena.get(t).clone() {
            Ty::Base(_) | Ty::Nat(_) | Ty::Void | Ty::Nil => true,
            Ty::Var(v) => self.arena.is_data_var(v) && here(self.data_var_place(v)),
            // Never written, whatever its region: data where its place is.
            Ty::Product(ps, r) | Ty::Sum(ps, r) => here(Self::data_place(r)) && ps.iter().all(|(_, x)| self.data_walk(*x, seen, place)),
            Ty::Union(ms) | Ty::AllOf(ms) => ms.iter().all(|x| self.data_walk(*x, seen, place)),
            Ty::Pair(a, b, r, _) => {
                r.is_frozen() && here(Self::data_place(r)) && self.data_walk(a, seen, place) && self.data_walk(b, seen, place)
            }
            Ty::Bloblet { fields, region } => {
                region.is_frozen() && here(Self::data_place(region)) && fields.iter().all(|f| self.data_walk(*f, seen, place))
            }
            Ty::NList { elem, region, .. } => here(Self::data_place(region)) && self.data_walk(elem, seen, place),
            _ => false,
        }
    }

    /// Whether a field of type `t` may be forgotten from a bloblet at
    /// `region`, frozen or not, as a bloblet type of fewer fields does
    /// (`(bloblet (fields T …) R)` lists at least its fields, `TODO.md` §77):
    /// only what no analysis of the wider type would have needed. Of a
    /// frozen bloblet, data at its place, so that it is still data; of one
    /// not frozen, what mentions no region but `region` and the heap,
    /// stores only in `region`, and holds no procedure, nor a variable that
    /// could be one: so the regions a type mentions (escape, masking), its
    /// storage, and the knots tied through it are all in what it lists.
    pub(crate) fn forgettable(&self, t: TyId, region: Region, frozen: bool) -> bool {
        if frozen {
            return self.is_data_at(t, Self::data_place(region));
        }
        self.forget_walk(t, region, &mut Default::default())
    }

    fn forget_walk(&self, t: TyId, r: Region, seen: &mut crate::ast::TySet) -> bool {
        let t = self.arena.resolve(t);
        if !seen.insert(t) {
            return true;
        }
        // Frozen data's region, as near as `r`: the heap's, or `r`'s place.
        let near = |q: Region| match q {
            Region::Frozen(None, _) | Region::Heap => true,
            Region::Frozen(Some(p), _) => Region::Var(p) == r,
            q => q == r,
        };
        match self.arena.get(t).clone() {
            Ty::Base(_) | Ty::Nat(_) | Ty::Void | Ty::Nil => true,
            Ty::Var(v) => self.arena.is_data_var(v) && near(self.data_var_place(v)),
            Ty::Ref(a, q) | Ty::Array(a, _, q) | Ty::ICell(a, q) => q == r && self.forget_walk(a, r, seen),
            Ty::Pair(a, b, q, _) => {
                (if q.is_frozen() { near(q) } else { q == r }) && self.forget_walk(a, r, seen) && self.forget_walk(b, r, seen)
            }
            Ty::Bloblet { fields, region: q } => {
                (if q.is_frozen() { near(q) } else { q == r }) && fields.iter().all(|f| self.forget_walk(*f, r, seen))
            }
            Ty::Product(ps, q) | Ty::Sum(ps, q) => (if q.is_frozen() { near(q) } else { q == r }) && ps.iter().all(|(_, x)| self.forget_walk(*x, r, seen)),
            Ty::Union(ms) | Ty::AllOf(ms) => ms.iter().all(|x| self.forget_walk(*x, r, seen)),
            Ty::NList { elem, region: q, .. } => near(q) && self.forget_walk(elem, r, seen),
            _ => false,
        }
    }

    /// The places, other than the heap, that data `t`'s parts are in.
    pub(crate) fn data_places(&self, t: TyId, seen: &mut crate::ast::TySet, out: &mut Vec<Region>) {
        let t = self.arena.resolve(t);
        if !seen.insert(t) {
            return;
        }
        let mut note = |q: Region| {
            if q != Region::Heap && !out.contains(&q) {
                out.push(q);
            }
        };
        match self.arena.get(t).clone() {
            Ty::Var(v) if self.arena.is_data_var(v) => note(self.data_var_place(v)),
            Ty::Product(ps, r) | Ty::Sum(ps, r) => {
                note(Self::data_place(r));
                ps.iter().for_each(|(_, x)| self.data_places(*x, seen, out));
            }
            Ty::Union(ms) | Ty::AllOf(ms) => ms.iter().for_each(|x| self.data_places(*x, seen, out)),
            Ty::Pair(a, b, r, _) => {
                note(Self::data_place(r));
                self.data_places(a, seen, out);
                self.data_places(b, seen, out);
            }
            Ty::Bloblet { fields, region, .. } => {
                note(Self::data_place(region));
                fields.iter().for_each(|f| self.data_places(*f, seen, out));
            }
            Ty::NList { elem, region, .. } => {
                note(Self::data_place(region));
                self.data_places(elem, seen, out);
            }
            _ => {}
        }
    }

    /// What `test` certifies where it holds, as its callee's type says
    /// (`(acyclic i)`, `(nat i)`, `(length i j)`; `acyclic?`, `nat?`,
    /// `length-is?`): the first such proposition of the kind `pick` takes.
    fn certified_by<T>(&self, test: ExpId, pick: impl Fn(&Self, &crate::ast::Prop, &[ExpId]) -> Option<T>) -> Option<T> {
        let (then, _, args) = self.latent_props(test)?;
        then.iter().find_map(|p| pick(self, p, &args))
    }

    /// Argument `i` of `args`, a variable, as the binding it is.
    fn arg_var(&self, args: &[ExpId], i: usize) -> Option<(Sym, usize)> {
        match self.arena.exp_at(*args.get(i)?) {
            Exp::Var(v) => Some((*v, self.env.rpos(*v)?)),
            _ => None,
        }
    }

    /// If `test` certifies a variable acyclic (`acyclic?`), it, as the
    /// binding it is.
    pub(crate) fn acyclic_test(&self, test: ExpId) -> Option<(Sym, usize)> {
        self.certified_by(test, |c, p, args| match p {
            crate::ast::Prop::Acyclic(i) => c.arg_var(args, *i),
            _ => None,
        })
    }

    /// If `test` certifies a variable a natural (`nat?`), it.
    pub(crate) fn nat_test(&self, test: ExpId) -> Option<(Sym, usize)> {
        self.certified_by(test, |c, p, args| match p {
            crate::ast::Prop::Nat(i) => c.arg_var(args, *i),
            _ => None,
        })
    }

    /// If `test` certifies a variable's length (`length-is?`), the
    /// variable, as the binding it is, and the length, as a size.
    pub(crate) fn length_test(&self, test: ExpId) -> Option<(Sym, usize, Size)> {
        self.certified_by(test, |c, p, args| match p {
            crate::ast::Prop::Length(i, j) => c.length_arg(*args.get(*i)?, *args.get(*j)?),
            _ => None,
        })
    }

    /// `v` and `k` of `(length-is? v k)` or `(certify-length v k)`: the
    /// variable, its binding, and the length, a natural literal or a
    /// variable of type `(nat s)`.
    pub(crate) fn length_arg(&self, a: ExpId, n: ExpId) -> Option<(Sym, usize, Size)> {
        let Exp::Var(v) = self.arena.exp_at(a) else { return None };
        if !matches!(self.arena.exp_at(n), Exp::Int(_) | Exp::Var(_)) {
            return None;
        }
        Some((*v, self.env.rpos(*v)?, self.nat_size(n)?))
    }

    /// `t` with its frozen regions made finite: what data `acyclic?` has
    /// found acyclic is.
    pub(crate) fn finitized(&mut self, t: TyId) -> TyId {
        self.finitize_memo(t, &mut Default::default())
    }

    fn finitize_memo(&mut self, t: TyId, memo: &mut crate::ast::TyMap<TyId>) -> TyId {
        let t = self.arena.resolve(t);
        if let Some(x) = memo.get(&t) {
            return *x;
        }
        let fin = |r: Region| match r {
            Region::Frozen(p, false) => Region::Frozen(p, true),
            r => r,
        };
        let ty = self.arena.get(t).clone();
        if !matches!(ty, Ty::Pair(..) | Ty::Product(..) | Ty::Sum(..) | Ty::Union(_) | Ty::Bloblet { .. }) {
            return t;
        }
        let slot = self.arena.ty(Ty::Link(None));
        memo.insert(t, slot);
        let new = match ty {
            Ty::Pair(a, b, r, n) => Ty::Pair(self.finitize_memo(a, memo), self.finitize_memo(b, memo), fin(r), n),
            Ty::Product(ps, r) => Ty::Product(ps.into_iter().map(|(l, x)| (l, self.finitize_memo(x, memo))).collect(), fin(r)),
            Ty::Sum(ps, r) => Ty::Sum(ps.into_iter().map(|(l, x)| (l, self.finitize_memo(x, memo))).collect(), fin(r)),
            Ty::Union(ms) => Ty::Union(ms.into_iter().map(|x| self.finitize_memo(x, memo)).collect()),
            Ty::Bloblet { fields, region } => Ty::Bloblet {
                fields: fields.into_iter().map(|f| self.finitize_memo(f, memo)).collect(),
                region: fin(region),
            },
            other => other,
        };
        let id = self.arena.ty(new);
        self.arena.set_link(slot, id);
        slot
    }

    /// Whether `r` is, or is frozen into, a generative type's parameter.
    pub(crate) fn is_generative_param(&self, r: Region) -> bool {
        let v = match r {
            Region::Var(v) | Region::Frozen(Some(v), _) => v,
            _ => return false,
        };
        self.generatives.iter().any(|g| g.params.iter().any(|(p, _)| *p == v))
    }

    /// The `which`th generative type's representation, for `args`.
    pub(crate) fn unfold(&mut self, which: u32, args: &[D]) -> TyId {
        let g = self.generatives[which as usize].clone();
        let map: HashMap<DVar, D> = g.params.iter().map(|(v, _)| *v).zip(args.iter().cloned()).collect();
        self.subst(g.rep, &map)
    }

    /// Whether the `which`th generative type's representation bears out the
    /// variance declared for its parameters: each occurs only where its
    /// variance allows (a covariant one only positively, and so on).
    pub(crate) fn check_variance(&self, which: u32, span: fixpt_read::Span) -> R<()> {
        let g = &self.generatives[which as usize];
        for ((v, _), want) in g.params.iter().zip(&g.variance) {
            if *want == Variance::Inv {
                continue;
            }
            let mut found = Vec::new();
            self.polarity(g.rep, *v, Variance::Co, &mut HashSet::default(), &mut found);
            let bad = found.iter().any(|p| *p != *want);
            if bad {
                return Err(FxError::at(
                    span,
                    format!(
                        "`{}` is declared {} in `{}`, but occurs where it may not",
                        self.interner.name(self.arena.dvar_name(*v)),
                        if *want == Variance::Co { "covariant (+)" } else { "contravariant (-)" },
                        self.interner.name(g.name)
                    ),
                ));
            }
        }
        Ok(())
    }

    /// `v` anywhere in description `d`, given to a description function,
    /// which may use what it is given either way: invariantly.
    fn polarity_fun(&self, d: &D, v: DVar, seen: &mut HashSet<(TyId, u8)>, found: &mut Vec<Variance>) {
        for x in self.d_types(d) {
            self.polarity(x, v, Variance::Inv, seen, found);
        }
        let mentions = |r: &Region| matches!(r, Region::Var(x) | Region::Frozen(Some(x), _) if *x == v);
        if self.d_regions(d).iter().any(mentions)
            || self.d_effects(d).iter().any(|e| e.0.contains(&Atom::Var(v)))
            || matches!(d, D::Fun(f) if matches!(self.arena.get(*f), Ty::Var(x) if *x == v))
        {
            found.push(Variance::Inv);
        }
    }

    /// Each polarity at which `v` occurs in `t`, reached at polarity `at`.
    fn polarity(&self, t: TyId, v: DVar, at: Variance, seen: &mut HashSet<(TyId, u8)>, found: &mut Vec<Variance>) {
        let t = self.arena.resolve(t);
        let key = match at {
            Variance::Co => 0,
            Variance::Contra => 1,
            Variance::Inv => 2,
        };
        if !seen.insert((t, key)) {
            return;
        }
        let flip = |p: Variance| match p {
            Variance::Co => Variance::Contra,
            Variance::Contra => Variance::Co,
            Variance::Inv => Variance::Inv,
        };
        let eff = |e: &Effect, p: Variance, found: &mut Vec<Variance>| {
            if e.0.iter().any(|a| matches!(a, Atom::Var(x) if *x == v)) {
                found.push(p);
            }
            // In an effect function applied: either way.
            if e.0.iter().any(|a| matches!(a, Atom::App(n) if self.arena.effect_apps.mentions(*n, &|x| x == v))) {
                found.push(Variance::Inv);
            }
            if e.0.iter().any(|a| matches!(a.region(), Some(Region::Var(x)) if x == v)) {
                found.push(Variance::Inv);
            }
        };
        let reg = |r: Region, found: &mut Vec<Variance>| {
            if matches!(r, Region::Var(x) | Region::Frozen(Some(x), _) if x == v) {
                found.push(Variance::Inv);
            }
        };
        match self.arena.get(t).clone() {
            Ty::Var(x) if x == v => found.push(at),
            Ty::Subr { effect, params, result, .. } => {
                eff(&effect, at, found);
                for p in params {
                    self.polarity(p, v, flip(at), seen, found);
                }
                self.polarity(result, v, at, seen, found);
            }
            Ty::Poly { body, .. } => self.polarity(body, v, at, seen, found),
            Ty::Ref(a, r) | Ty::Array(a, _, r) | Ty::ICell(a, r) | Ty::MarkKey(a, r) => {
                reg(r, found);
                self.polarity(a, v, Variance::Inv, seen, found);
            }
            Ty::Pair(a, b, r, _) => {
                reg(r, found);
                let p = if r.is_frozen() { at } else { Variance::Inv };
                self.polarity(a, v, p, seen, found);
                self.polarity(b, v, p, seen, found);
            }
            Ty::Bloblet { fields, region } => {
                reg(region, found);
                for f in fields {
                    self.polarity(f, v, if region.is_frozen() { at } else { Variance::Inv }, seen, found);
                }
            }
            Ty::Product(parts, r) | Ty::Sum(parts, r) => {
                reg(r, found);
                for (_, x) in parts {
                    self.polarity(x, v, at, seen, found);
                }
            }
            // Immutable, as a sum: covariant in its members.
            Ty::Union(ms) | Ty::AllOf(ms) => {
                for x in ms {
                    self.polarity(x, v, at, seen, found);
                }
            }
            Ty::PromptTag { answer: a, payload: b, effect, region }
            | Ty::Composable { arg: a, answer: b, effect, region, .. } => {
                reg(region, found);
                eff(&effect, Variance::Inv, found);
                self.polarity(a, v, Variance::Inv, seen, found);
                self.polarity(b, v, Variance::Inv, seen, found);
            }
            Ty::Place(r) => reg(r, found),
            Ty::NList { elem, region, .. } => {
                reg(region, found);
                self.polarity(elem, v, at, seen, found);
            }
            Ty::Named { which, args } => {
                let vs = self.generatives[which as usize].variance.clone();
                for (d, w) in args.iter().zip(vs) {
                    let p = match (w, at) {
                        (Variance::Inv, _) | (_, Variance::Inv) => Variance::Inv,
                        (Variance::Co, p) => p,
                        (Variance::Contra, p) => flip(p),
                    };
                    match d {
                        D::Type(x) => self.polarity(*x, v, p, seen, found),
                        D::Region(r) => reg(*r, found),
                        D::Effect(e) => eff(e, p, found),
                        D::Size(_) | D::Conv(_) => {}
                        D::Fun(_) => self.polarity_fun(d, v, seen, found),
                    }
                }
            }
            // What a description function is given, it may use either way.
            Ty::App { fun, args } => {
                if matches!(self.arena.get(fun), Ty::Var(x) if *x == v) {
                    found.push(Variance::Inv);
                }
                for d in &args {
                    self.polarity_fun(d, v, seen, found);
                }
            }
            _ => {}
        }
    }

    /// A polymorphic value of type `inner`, instantiated by `map` as `t`:
    /// if a type it was given is cyclic (a procedure of it could be given
    /// itself, [`Checker::cyclic`]) and the value is given a procedure whose
    /// type mentions that binder, its code may call that procedure on what
    /// it is given, a self-application its body could not see (kayak's
    /// report: `((proj app T) w w)`, `app` calling its `f` on its `x`, `T` a
    /// procedure type taking a `T`, looped typed `pure`). So each procedure
    /// it gives says `spin`: the procedure itself, what it returns, those in
    /// products and sums. `cons`, given no procedure, is untouched. In both
    /// checkers (`k-spin-for-cyclic`).
    pub(crate) fn spin_for_cyclic(&mut self, inner: TyId, t: TyId, map: &HashMap<DVar, D>) -> TyId {
        let cyclic: Vec<DVar> = map.iter().filter(|(_, d)| self.d_types(d).into_iter().any(|x| self.cyclic(x))).map(|(v, _)| *v).collect();
        if cyclic.is_empty() || !self.calls_through(inner, &cyclic, true, &mut Default::default()) {
            return t;
        }
        self.spin_positive(t, &mut Default::default())
    }

    /// Whether `t` has, below its top (`top`), a procedure type that
    /// mentions one of `vars`: what code of type `t` could call.
    fn calls_through(&self, t: TyId, vars: &[DVar], top: bool, seen: &mut crate::ast::TySet) -> bool {
        let t = self.arena.resolve(t);
        if !seen.insert(t) {
            return false;
        }
        let kids: Vec<TyId> = match self.arena.get(t) {
            Ty::Subr { params, result, .. } => {
                if !top && vars.iter().any(|v| self.mentions_var(t, *v)) {
                    return true;
                }
                params.iter().copied().chain([*result]).collect()
            }
            Ty::Composable { arg, answer, .. } => {
                if vars.iter().any(|v| self.mentions_var(t, *v)) {
                    return true;
                }
                vec![*arg, *answer]
            }
            Ty::Poly { body, .. } => vec![*body],
            Ty::Ref(a, _) | Ty::Array(a, _, _) | Ty::ICell(a, _) | Ty::MarkKey(a, _) => vec![*a],
            Ty::Pair(a, b, _, _) => vec![*a, *b],
            Ty::Bloblet { fields, .. } => fields.clone(),
            Ty::Product(ps, _) | Ty::Sum(ps, _) => ps.iter().map(|(_, x)| *x).collect(),
            Ty::Union(ms) | Ty::AllOf(ms) => ms.clone(),
            Ty::NList { elem, .. } => vec![*elem],
            Ty::PromptTag { answer, payload, .. } => vec![*answer, *payload],
            Ty::Named { which, args } => [self.generatives[*which as usize].rep].into_iter().chain(args.iter().flat_map(|d| self.d_types(d))).collect(),
            Ty::App { args, .. } => args.iter().flat_map(|d| self.d_types(d)).collect(),
            _ => vec![],
        };
        kids.into_iter().any(|k| self.calls_through(k, vars, false, seen))
    }

    /// `t` with `spin` in the latent effect of each procedure it gives:
    /// itself, what it returns, those in products and sums (not in what
    /// may be written, a pair's or a reference's). `done`: each node made
    /// so far, as a slot linked once made, so a cycle is made a cycle.
    fn spin_positive(&mut self, t: TyId, done: &mut crate::ast::TyMap<TyId>) -> TyId {
        let t = self.arena.resolve(t);
        if let Some(x) = done.get(&t) {
            return *x;
        }
        if !matches!(self.arena.get(t), Ty::Subr { .. } | Ty::Poly { .. } | Ty::Product(..) | Ty::Sum(..)) {
            return t;
        }
        let slot = self.arena.ty(Ty::Link(None));
        done.insert(t, slot);
        let mut spin = |c: &mut Self, x: TyId| c.spin_positive(x, done);
        let made = match self.arena.get(t).clone() {
            Ty::Subr { conv, mut effect, params, result, spec } => {
                effect.0.insert(Atom::Spin);
                Ty::Subr { conv, effect, params, result: spin(self, result), spec }
            }
            Ty::Poly { binders, body } => Ty::Poly { binders, body: spin(self, body) },
            Ty::Product(ps, r) => Ty::Product(ps.into_iter().map(|(l, x)| (l, spin(self, x))).collect(), r),
            Ty::Sum(ps, r) => Ty::Sum(ps.into_iter().map(|(l, x)| (l, spin(self, x))).collect(), r),
            _ => unreachable!("only those made"),
        };
        let made = self.arena.ty(made);
        self.arena.set_link(slot, made);
        slot
    }

    /// `Ok`, unless `t` keeps, in storage at some region `r`, a procedure
    /// whose latent effect reads or awaits `r` and does not say `spin`. Such
    /// a procedure could be fetched from `r` by a procedure fetched from
    /// `r`: a knot tied through the store, a loop with no recursive call,
    /// which only its type can show (`docs/research/type-and-effect-directions.md`,
    /// R6).
    pub(crate) fn no_knot(&self, t: TyId, span: fixpt_read::Span) -> R<()> {
        let mut seen = crate::ast::IdSet::default();
        match self.knot_in(t, &[], &mut seen) {
            None => Ok(()),
            Some((r, p)) => {
                let r = self.show_region(r);
                Err(FxError::at(
                    span,
                    format!("a procedure kept in `{r}` reads `{r}`, so it could reach itself: it must say `spin`, and it is a {}", self.show_ty(p)),
                ))
            }
        }
    }

    fn knot_in(&self, t: TyId, kept: &[Region], seen: &mut crate::ast::IdSet<(TyId, Vec<Region>)>) -> Option<(Region, TyId)> {
        let t = self.arena.resolve(t);
        if !seen.insert((t, kept.to_vec())) {
            return None;
        }
        let with = |r: Region| -> Vec<Region> {
            let mut k = kept.to_vec();
            if !k.contains(&r) {
                k.push(r);
            }
            k
        };
        let reads_kept = |e: &Effect| {
            if e.0.contains(&Atom::Spin) {
                return None;
            }
            // `@globals` among the regions kept stands for every region
            // (no procedure is kept in globals' bindings).
            let everywhere = kept.contains(&Region::Globals);
            e.0.iter().find_map(|a| match a {
                Atom::Read(r) | Atom::Await(r) if kept.contains(r) => Some(*r),
                Atom::Read(r) | Atom::Await(r) if everywhere && !r.is_frozen() && !r.is_globals() => Some(*r),
                _ => None,
            })
        };
        match self.arena.get(t).clone() {
            Ty::Ref(a, r) | Ty::Array(a, _, r) | Ty::ICell(a, r) | Ty::MarkKey(a, r) => self.knot_in(a, &with(r), seen),
            Ty::Pair(a, b, r, _) => {
                let k = if r.is_frozen() { kept.to_vec() } else { with(r) };
                self.knot_in(a, &k, seen).or_else(|| self.knot_in(b, &k, seen))
            }
            Ty::Bloblet { fields, region } => {
                let k = if region.is_frozen() { kept.to_vec() } else { with(region) };
                fields.iter().find_map(|f| self.knot_in(*f, &k, seen))
            }
            Ty::Product(parts, _) | Ty::Sum(parts, _) => parts.iter().find_map(|(_, x)| self.knot_in(*x, kept, seen)),
            Ty::Union(ms) | Ty::AllOf(ms) => ms.iter().find_map(|x| self.knot_in(*x, kept, seen)),
            Ty::NList { elem, .. } => self.knot_in(elem, kept, seen),
            Ty::Poly { body, .. } => self.knot_in(body, kept, seen),
            // A procedure: kept where it is, it may not read there unsaid;
            // nor may what it gives, which whoever fetches it can have from
            // it, or, cautiously, what it takes. One that says `spin` has
            // whatever calls it say so.
            Ty::Subr { effect, params, result, .. } => {
                let kept: &[Region] = if effect.0.contains(&Atom::Spin) { &[] } else { kept };
                reads_kept(&effect).map(|r| (r, t)).or_else(|| params.iter().chain([&result]).find_map(|x| self.knot_in(*x, kept, seen)))
            }
            Ty::Composable { arg, answer, effect, .. } => {
                let kept: &[Region] = if effect.0.contains(&Atom::Spin) { &[] } else { kept };
                reads_kept(&effect).map(|r| (r, t)).or_else(|| [arg, answer].iter().find_map(|x| self.knot_in(*x, kept, seen)))
            }
            // A module, as a product of its values.
            Ty::Module { vals, .. } => vals.iter().find_map(|(_, x)| self.knot_in(*x, kept, seen)),
            Ty::PromptTag { answer, payload, .. } => [answer, payload].iter().find_map(|x| self.knot_in(*x, &[], seen)),
            // Transparent to safety: its representation, and what it was
            // given, kept, cautiously, wherever its representation keeps
            // anything and in every region it was given.
            Ty::Named { which, args } => {
                // A procedure of its representation reads what the type is
                // given: an effect, or a region.
                if let Some(r) = args.iter().flat_map(|d| self.d_effects(d)).find_map(|e| reads_kept(&e)) {
                    return Some((r, t));
                }
                let given = args.iter().find_map(|d| if let D::Region(r) = d { reads_kept(&Effect::atom(Atom::Read(*r))) } else { None });
                if let Some(r) = given
                    && self.reads_given(which)
                {
                    return Some((r, t));
                }
                let rep = self.generatives[which as usize].rep;
                let mut k = kept.to_vec();
                let mut storage = Vec::new();
                let mut met = Default::default();
                self.storage_regions(rep, &mut met, &mut storage);
                // A description function given may keep what its
                // representation applies it to.
                for x in args.iter().filter(|d| matches!(d, D::Fun(_))).flat_map(|d| self.d_types(d)) {
                    self.storage_regions(x, &mut met, &mut storage);
                }
                for r in storage.into_iter().chain(args.iter().filter_map(|d| match d {
                    D::Region(r) => Some(*r),
                    _ => None,
                })) {
                    if !self.is_generative_param(r) && !r.is_frozen() && !k.contains(&r) {
                        k.push(r);
                    }
                }
                self.knot_in(rep, kept, seen).or_else(|| args.iter().flat_map(|d| self.d_types(d)).find_map(|x| self.knot_in(x, &k, seen)))
            }
            // A module's abstract type constructor applied: its
            // representation, unseen, may keep what it was given anywhere.
            // A `poly`'s variable applied is checked as it is instantiated.
            Ty::App { fun, args } => {
                let abstract_head = matches!(self.arena.get(fun), Ty::Var(v) if self.abstract_funs.contains(v));
                let k = if abstract_head { with(Region::Globals) } else { kept.to_vec() };
                args.iter().flat_map(|d| self.d_types(d)).find_map(|x| self.knot_in(x, &k, seen))
            }
            _ => None,
        }
    }

    /// Whether a latent effect anywhere in `t` writes `r`: what a
    /// `letfreeze`'s value may not do to its region.
    pub(crate) fn writes_in(&self, t: TyId, r: Region) -> bool {
        let mut seen = HashSet::default();
        let mut todo = vec![t];
        // A generative type's representation writing one of its parameters
        // writes whatever it was given: cautiously, any region given any.
        let (mut writes_param, mut given) = (false, false);
        while let Some(t) = todo.pop() {
            let t = self.arena.resolve(t);
            if !seen.insert(t) {
                continue;
            }
            let (effects, kids): (Vec<&Effect>, Vec<TyId>) = match self.arena.get(t) {
                Ty::Subr { effect, params, result, .. } => (vec![effect], params.iter().copied().chain([*result]).collect()),
                Ty::PromptTag { answer, payload, effect, .. } => (vec![effect], vec![*answer, *payload]),
                Ty::Composable { arg, answer, effect, .. } => (vec![effect], vec![*arg, *answer]),
                Ty::Poly { body, .. } => (vec![], vec![*body]),
                Ty::Ref(a, _) | Ty::Array(a, _, _) | Ty::ICell(a, _) | Ty::MarkKey(a, _) => (vec![], vec![*a]),
                Ty::Pair(a, b, _, _) => (vec![], vec![*a, *b]),
                Ty::NList { elem, .. } => (vec![], vec![*elem]),
                Ty::Bloblet { fields, .. } => (vec![], fields.clone()),
                Ty::Product(parts, _) | Ty::Sum(parts, _) => (vec![], parts.iter().map(|(_, t)| *t).collect()),
                Ty::Union(ms) | Ty::AllOf(ms) => (vec![], ms.clone()),
                Ty::Named { which, args } => {
                    let mut kids = vec![self.generatives[*which as usize].rep];
                    for d in args {
                        kids.extend(self.d_types(d));
                        given |= self.d_writes(d, r);
                    }
                    (vec![], kids)
                }
                // A description function applied, unseen: it may write
                // whatever it was given.
                Ty::App { args, .. } => {
                    let mut kids = Vec::new();
                    for d in args {
                        kids.extend(self.d_types(d));
                        if self.d_writes(d, r) {
                            given = true;
                            writes_param = true;
                        }
                    }
                    (vec![], kids)
                }
                _ => (vec![], vec![]),
            };
            if effects.iter().any(|e| e.0.contains(&Atom::Write(r)) || e.0.contains(&Atom::Init(r))) {
                return true;
            }
            writes_param |= effects.iter().any(|e| {
                e.0.iter().any(|a| matches!(a, Atom::Write(x) | Atom::Init(x) if self.is_generative_param(*x)) || matches!(a, Atom::Var(v) if self.generatives.iter().any(|g| g.params.iter().any(|(p, _)| p == v))))
            });
            todo.extend(kids);
        }
        writes_param && given
    }

    // ------------------------------------------------------------- subtyping
    /// Whether descriptions `x` and `y` are the same under `env`: types
    /// each a subtype of the other.
    fn d_same(&mut self, x: &D, y: &D, env: &BinderEnv, st: &mut SubState) -> bool {
        match (x, y) {
            (D::Type(x), D::Type(y)) => self.sub(*x, *y, env, st) && self.sub(*y, *x, &env.flip(), st),
            (D::Region(r), D::Region(s)) => env.region(&env.a, *r) == env.region(&env.b, *s),
            (D::Effect(d), D::Effect(e)) => env.effect(&env.a, d, &self.arena.effect_apps) == env.effect(&env.b, e, &self.arena.effect_apps),
            (D::Size(m), D::Size(n)) => self.size_eq(m, n),
            (D::Conv(Conv::Var(x)), D::Conv(Conv::Var(y))) => env.var(&env.a, *x) == env.var(&env.b, *y),
            (D::Conv(c), D::Conv(d)) => c == d,
            (D::Fun(f), D::Fun(g)) => self.fun_same(*f, *g, env, st),
            _ => false,
        }
    }

    /// Whether description functions `f` and `g` are the same under `env`:
    /// the same variable, or `dlambda`s of the same kinds whose bodies are
    /// the same, their parameters named alike. They are reduced and
    /// eta-contracted as they are made, so nothing else is.
    fn fun_same(&mut self, f: TyId, g: TyId, env: &BinderEnv, st: &mut SubState) -> bool {
        let (f, g) = (self.arena.resolve(f), self.arena.resolve(g));
        if f == g && env.is_empty() {
            return true;
        }
        match (self.arena.get(f).clone(), self.arena.get(g).clone()) {
            (Ty::Var(x), Ty::Var(y)) => env.var(&env.a, x) == env.var(&env.b, y),
            // A dependent procedure's parameter's, or a `select` as written.
            (Ty::ParamSel(k, p, x), Ty::ParamSel(j, q, y)) => k == j && p == q && x == y,
            (Ty::MemberSel(k, _, x), Ty::MemberSel(j, _, y)) => k == j && x == y,
            (Ty::Select(m, x), Ty::Select(n, y)) => m == n && x == y,
            (Ty::Lam { params: pa, body: ba }, Ty::Lam { params: pb, body: bb }) => {
                if pa.len() != pb.len() || pa.iter().zip(&pb).any(|((_, k), (_, l))| k != l) {
                    return false;
                }
                let mut inner = env.clone();
                for (i, ((va, _), (vb, _))) in pa.iter().zip(&pb).enumerate() {
                    let n = st.labels.len() as u32;
                    let l = *st.labels.entry((f, g, i)).or_insert(DVar(u32::MAX - n));
                    inner.a.insert(*va, l);
                    inner.b.insert(*vb, l);
                }
                self.d_same(&ba, &bb, &inner, st)
            }
            _ => false,
        }
    }

    /// Of union members `ns`, those that may hold an `a`: of its shapes, or
    /// either's not known.
    fn shaped_like(&self, a: TyId, ns: &[TyId]) -> Vec<TyId> {
        let s = self.shape(a);
        ns.iter().copied().filter(|n| matches!((s, self.shape(*n)), (Some(x), Some(y)) if x & y != 0) || s.is_none() || self.shape(*n).is_none()).collect()
    }

    /// `a` below union `b`, of candidates `ns`, none of which takes it
    /// whole (`logical-types.md` §8.8): `a`, a product, a sum or a frozen
    /// pair that is not `nil`, split at its first field whose type is a
    /// union and on which two candidates of its kind differ, each piece
    /// below `b`. Exact, as those are never written: a value of `(pairof
    /// (anyof A B) C acyclic)` is one of `(pairof A C acyclic)` or of
    /// `(pairof B C acyclic)`. Each split spends one of the question's
    /// `splits_left`; none left, `a` is not shown below.
    fn split_below(&mut self, a: TyId, ns: &[TyId], b: TyId, env: &BinderEnv, st: &mut SubState) -> bool {
        if self.splits_left == 0 {
            return false;
        }
        let Some(fields) = self.split_fields(a) else { return false };
        let kin: Vec<Vec<TyId>> = ns.iter().filter_map(|n| self.kin_fields(a, *n)).collect();
        if kin.len() < 2 {
            return false;
        }
        for (i, f) in fields.iter().enumerate() {
            let Ty::Union(ms) = self.arena.get(self.arena.resolve(*f)).clone() else { continue };
            if kin.iter().all(|k| self.same_ty(k[i], kin[0][i], &mut Vec::new())) {
                continue;
            }
            self.splits_left -= 1;
            return ms.iter().all(|m| {
                let piece = self.with_field(a, i, *m);
                self.sub(piece, b, env, st)
            });
        }
        false
    }

    /// The fields of `a` that `split_below` may split, in order: a product's
    /// or a sum's, a frozen pair's head and tail.
    fn split_fields(&self, a: TyId) -> Option<Vec<TyId>> {
        match self.arena.get(self.arena.resolve(a)) {
            Ty::Product(ps, _) | Ty::Sum(ps, _) => Some(ps.iter().map(|(_, t)| *t).collect()),
            Ty::Pair(x, y, Region::Frozen(..), false) => Some(vec![*x, *y]),
            _ => None,
        }
    }

    /// The fields of candidate `n` matching `a`'s, if `n` is of `a`'s kind:
    /// a product of the same labels, a sum with each of `a`'s tags, a pair.
    fn kin_fields(&self, a: TyId, n: TyId) -> Option<Vec<TyId>> {
        match (self.arena.get(self.arena.resolve(a)), self.arena.get(self.arena.resolve(n))) {
            (Ty::Product(ps, _), Ty::Product(qs, _)) if ps.len() == qs.len() && ps.iter().zip(qs).all(|((l, _), (m, _))| l == m) => {
                Some(qs.iter().map(|(_, t)| *t).collect())
            }
            (Ty::Sum(ps, _), Ty::Sum(qs, _)) => ps.iter().map(|(l, _)| qs.iter().find(|(m, _)| m == l).map(|(_, t)| *t)).collect(),
            (Ty::Pair(..), Ty::Pair(x, y, _, _)) => Some(vec![*x, *y]),
            _ => None,
        }
    }

    /// `a` with its `i`th field (`split_fields`) of type `m`.
    fn with_field(&mut self, a: TyId, i: usize, m: TyId) -> TyId {
        let t = match self.arena.get(self.arena.resolve(a)).clone() {
            Ty::Product(mut ps, r) => {
                ps[i].1 = m;
                Ty::Product(ps, r)
            }
            Ty::Sum(mut ps, r) => {
                ps[i].1 = m;
                Ty::Sum(ps, r)
            }
            Ty::Pair(x, y, r, n) => {
                if i == 0 {
                    Ty::Pair(m, y, r, n)
                } else {
                    Ty::Pair(x, m, r, n)
                }
            }
            _ => unreachable!("split_fields"),
        };
        self.arena.ty(t)
    }

    /// `a ≤ b`. Recursive types are compared coinductively: a pair already
    /// being compared is assumed to hold, which is what makes comparing two
    /// cycles terminate — FX-87's `trail`, Amadio and Cardelli's assumption
    /// set. Every rule is a conjunction, so an assumption left behind by a
    /// comparison that failed is never relied on: the failure is the answer.
    pub fn subtype(&mut self, a: TyId, b: TyId) -> bool {
        let mut st = SubState::default();
        let outer = std::mem::replace(&mut self.splits_left, SPLIT_BUDGET);
        let r = self.sub(a, b, &BinderEnv::default(), &mut st);
        self.splits_left = outer;
        r
    }

    /// `a ≤ b` under `env`, which names each `poly` binder in scope on either
    /// side by the pair of `poly` nodes that bound it, so their bodies are
    /// compared as they are, not substituted: a cycle through a `poly` comes
    /// back to a pair, and an environment, already on the trail.
    fn sub(&mut self, a: TyId, b: TyId, env: &BinderEnv, st: &mut SubState) -> bool {
        if self.lemmas.is_empty() {
            return self.sub_rules(a, b, env, st);
        }
        let (ra, rb) = (self.arena.resolve(a), self.arena.resolve(b));
        if !self.lemma_may_apply(ra, rb) {
            return self.sub_rules(a, b, env, st);
        }
        // The rules first. A comparison that failed may have left
        // assumptions on the trail, so it is put back as it was.
        let saved = st.clone();
        if self.sub_rules(a, b, env, st) {
            return true;
        }
        *st = saved;
        // Then a lemma, whose hypotheses are compared assuming what is
        // being shown, coinductively, as the rules are.
        st.trail.insert((ra, rb, env.clone()));
        for hyps in self.lemma_instances(ra, rb) {
            let saved = st.clone();
            if hyps.iter().all(|(x, y)| self.sub(*x, *y, env, st)) {
                return true;
            }
            *st = saved;
        }
        false
    }

    /// `a ≤ b` for frozen data (`Region::frozen_le`), and covariant in the
    /// order of lifetimes (Kayak's, 2026-10-28): `(const a)` where `(const
    /// b)` is expected, `(acyclic a)` where `(acyclic b)` or `(const b)` is,
    /// if `a` outlives `b`, the heap every place. Sound as nothing writes
    /// frozen data: a pointer into data that lives longer can never be made
    /// to point into data that does not (Rust's `&'static T` as `&'a T`).
    pub(crate) fn frozen_le(&self, a: Region, b: Region) -> bool {
        Region::frozen_le(a, b)
            || match (a, b) {
                (Region::Frozen(p, fa), Region::Frozen(q, fb)) => (fa || !fb) && self.outlives(p, q),
                _ => false,
            }
    }

    /// The least region both `a` and `b` fit as frozen data (`frozen_le`),
    /// if one of them is it: where sums or products at two regions join,
    /// the one of the place that ends first (`docs/fx26.md`, "Sums and
    /// products in a place"). None for regions in no such order.
    pub(crate) fn frozen_join(&self, a: Region, b: Region) -> Option<Region> {
        if a == b || self.frozen_le(b, a) {
            Some(a)
        } else if self.frozen_le(a, b) {
            Some(b)
        } else {
            None
        }
    }

    /// The greatest region that fits both `a` and `b` as frozen data, if one
    /// of them is it: `frozen_join`'s other way round.
    pub(crate) fn frozen_meet(&self, a: Region, b: Region) -> Option<Region> {
        if a == b || self.frozen_le(a, b) {
            Some(a)
        } else if self.frozen_le(b, a) {
            Some(b)
        } else {
            None
        }
    }

    /// The `frozen_join` of the regions of the sums or products `ts`.
    pub(crate) fn data_region_join(&self, ts: &[TyId]) -> Option<Region> {
        let mut out: Option<Region> = None;
        for t in ts {
            let r = match self.arena.get(self.arena.resolve(*t)) {
                Ty::Sum(_, r) | Ty::Product(_, r) => *r,
                _ => continue,
            };
            out = Some(match out {
                None => r,
                Some(o) => self.frozen_join(o, r)?,
            });
        }
        Some(out.unwrap_or(Region::DATA))
    }

    /// Whether place `p` outlives place `q` (`None` the heap): the same, the
    /// heap, or one bound around `q`'s binder, which `q` won't outlive.
    fn outlives(&self, p: Option<DVar>, q: Option<DVar>) -> bool {
        match (p, q) {
            (None, _) => true,
            (Some(_), None) => false,
            (Some(p), Some(q)) => p == q || self.arena.outer(q).contains(&p),
        }
    }

    /// `t`, `string`, as the `(stringof const)` it is, where `other` is a
    /// `stringof`: so that the two are matched region by region; and
    /// `bytevector`, `(bytevectorof const)`, `bytes` and `str` so
    /// (`Arena::frozen_bases`). Where `other` is of the same family, a
    /// whole buffer's type or its view's (`VIEWS`), as well, given or made
    /// as a frozen base type too: `bytevector` against `bytes`, each named.
    pub(crate) fn string_as_named(&self, t: Ty, other: &Ty) -> Ty {
        let Ty::Base(s) = &t else { return t };
        let Some(g) = self.arena.base_frozen(*s) else { return t };
        let h = match other {
            Ty::Named { which, .. } => Some(*which),
            Ty::Base(o) => self.arena.base_frozen(*o).filter(|h| *h != g),
            _ => None,
        };
        match h {
            Some(h) if h == g || views_related(g, h) => Ty::Named { which: g, args: vec![D::Region(Region::Frozen(None, false))] },
            _ => t,
        }
    }

    /// What `equal?` of values of types `x` and `y` runs as (`EqualAs`),
    /// or `None`, itself: `eq?` where every value of one is an atom equal
    /// to itself alone, else the comparison of both's kind.
    pub(crate) fn equal_as(&self, x: TyId, y: TyId) -> Option<EqualAs> {
        let (kx, ky) = (self.equal_kind(x), self.equal_kind(y));
        match (kx, ky) {
            (Some(EqualAs::Eq), _) | (_, Some(EqualAs::Eq)) => Some(EqualAs::Eq),
            (Some(a), Some(b)) if a == b => Some(a),
            _ => None,
        }
    }

    /// Of what kind every value of type `t` is, as `equal_as` compares
    /// them: `Eq`, atoms; or one of the others; or `None`, any other or
    /// not known (a variable, an abstract type).
    pub(crate) fn equal_kind(&self, t: TyId) -> Option<EqualAs> {
        let named = |g: u32| match g {
            STRINGOF_INDEX => Some(EqualAs::String),
            BYTEVECTOROF_INDEX => Some(EqualAs::Bytevector),
            _ => None,
        };
        match self.arena.get(self.arena.resolve(t)) {
            Ty::Base(s) => match self.interner.name(*s) {
                // `i8` to `u32` are fixnums at run time (`docs/fx26.md`);
                // `i64` and `u64` may be bignums, `int`s.
                "symbol" | "bool" | "char" | "unit" | "i8" | "u8" | "i32" | "u32" => Some(EqualAs::Eq),
                "int" | "i64" | "u64" => Some(EqualAs::Int),
                "utf8" => Some(EqualAs::Utf8),
                _ => self.arena.base_frozen(*s).and_then(named),
            },
            Ty::Nil | Ty::False => Some(EqualAs::Eq),
            Ty::Nat(_) => Some(EqualAs::Int),
            Ty::Named { which, .. } => named(*which),
            Ty::Union(ms) => ms.iter().all(|m| self.equal_kind(*m) == Some(EqualAs::Eq)).then_some(EqualAs::Eq),
            _ => None,
        }
    }

    /// `x ≤ y` as what a place that can be written holds, at `r`: invariant,
    /// since what is written through one type is read through the other.
    /// Covariant where `st` asks ([`loosened`](Self::loosened)), the first
    /// place whose contents only that lets fit noted, before what it holds
    /// is compared, so that an outer place is named before an inner one.
    fn held(&mut self, part: (&'static str, &'static str), r: Region, x: TyId, y: TyId, env: &BinderEnv, st: &mut SubState) -> bool {
        if !st.covariant {
            return self.sub(x, y, env, st) && self.sub(y, x, &env.flip(), st);
        }
        if st.loosened.is_none() {
            let mut strict = SubState::default();
            if !(self.sub(x, y, env, &mut strict) && self.sub(y, x, &env.flip(), &mut strict)) {
                st.loosened = Some(Loosened { kind: part.0, part: part.1, region: r, got: x, want: y });
            }
        }
        self.sub(x, y, env, st)
    }

    /// Where `got ≤ want` fails only because what a place that can be
    /// written holds must be the type expected, not one within it: the
    /// first such place of a derivation with those places covariant, as a
    /// frozen pair's are. None if `got` is not below `want` even so.
    pub(crate) fn loosened(&mut self, got: TyId, want: TyId) -> Option<Loosened> {
        let mut st = SubState { covariant: true, ..SubState::default() };
        let outer = std::mem::replace(&mut self.splits_left, SPLIT_BUDGET);
        let r = self.sub(got, want, &BinderEnv::default(), &mut st);
        self.splits_left = outer;
        if r { st.loosened } else { None }
    }

    /// The line an "is expected here" message adds for [`loosened`]
    /// (Self::loosened): why, and where.
    pub(crate) fn loosened_note(&self, l: &Loosened) -> String {
        let pair = l.kind == "a pair";
        format!(
            "\n  {} at {} can be written, so what it holds must be the type expected, not one within it: in {}, a {} where a {} is expected{}",
            l.kind,
            self.show_region(l.region),
            l.part,
            self.show_ty(l.got),
            self.show_ty(l.want),
            if pair { " (a frozen pair's need only fit)" } else { "" }
        )
    }

    /// `a ≤ b` by the rules alone: see [`sub`](Self::sub).
    fn sub_rules(&mut self, a: TyId, b: TyId, env: &BinderEnv, st: &mut SubState) -> bool {
        let (a, b) = (self.arena.resolve(a), self.arena.resolve(b));
        if (a == b && env.is_empty()) || !st.trail.insert((a, b, env.clone())) {
            return true;
        }
        let (ta, tb) = (self.arena.get(a).clone(), self.arena.get(b).clone());
        let ra = |r: Region| env.region(&env.a, r);
        let rb = |r: Region| env.region(&env.b, r);
        let apps = self.arena.effect_apps.clone();
        let ea = |e: &Effect| env.effect(&env.a, e, &apps);
        let eb = |e: &Effect| env.effect(&env.b, e, &apps);
        let flip = env.flip();
        // Inside a generative type's own conversions, its name is its
        // representation; everywhere else it is only itself.
        let (ta, tb) = (self.string_as_named(ta.clone(), &tb), self.string_as_named(tb, &ta));
        let same_named = matches!((&ta, &tb), (Ty::Named { which: g, .. }, Ty::Named { which: h, .. }) if g == h);
        if !same_named && !matches!(ta, Ty::Void) {
            if let Ty::Named { which, args } = &ta
                && self.transparent.contains(which)
            {
                let a2 = self.unfold(*which, args);
                return self.sub(a2, b, env, st);
            }
            if let Ty::Named { which, args } = &tb
                && self.transparent.contains(which)
            {
                let b2 = self.unfold(*which, args);
                return self.sub(a, b2, env, st);
            }
        }
        // A composable continuation can be called, so it can stand where a
        // subroutine is wanted: one that ensures nothing.
        if let (Ty::Composable { .. }, Ty::Subr { spec, .. }) = (&ta, &tb) {
            let (xa, pa, qa) = ta.as_subr().expect("callable");
            let (xb, pb, qb) = tb.as_subr().expect("callable");
            return pa.len() == pb.len()
                && self.effect_le_in(&ea(&xa), &eb(&xb), env)
                && pa.iter().zip(&pb).all(|(x, y)| self.sub(*y, *x, &flip, st))
                && self.sub(qa, qb, env, st)
                && crate::logic::spec_within(None, spec.as_deref());
        }
        // A type is below an `allof` if below each member; an `allof` is
        // below what one of its members is (`logical-types.md` §8.5).
        if let Ty::AllOf(ns) = &tb {
            return ns.clone().iter().all(|n| self.sub(a, *n, env, st));
        }
        if let Ty::AllOf(ms) = &ta {
            return ms.clone().iter().any(|m| {
                let saved = st.clone();
                let ok = self.sub(*m, b, env, st);
                if !ok {
                    *st = saved;
                }
                ok
            });
        }
        // A union is below what each of its members is; a type is below a
        // union if below a member, or, a pair that may be `nil`, if `nil`
        // and the pair that is not are each below one.
        if !matches!(ta, Ty::Void) {
            if let Ty::Union(ms) = &ta {
                return ms.clone().iter().all(|m| self.sub(*m, b, env, st));
            }
            if let Ty::Union(ns) = &tb {
                // Only the members of `a`'s own shapes may hold it.
                let ns = self.shaped_like(a, ns);
                let below_one = |c: &mut Self, x: TyId, st: &mut SubState| {
                    ns.iter().any(|n| {
                        let saved = st.clone();
                        let ok = c.sub(x, *n, env, st);
                        if !ok {
                            *st = saved;
                        }
                        ok
                    })
                };
                if below_one(self, a, st) {
                    return true;
                }
                if let Ty::Pair(x, y, r, true) = ta {
                    let (nil, pair) = (self.arena.ty(Ty::Nil), self.arena.ty(Ty::Pair(x, y, r, false)));
                    return below_one(self, nil, st) && below_one(self, pair, st);
                }
                // A sum below the union's sums made one (their head form):
                // its tags may be some of one member's, some of another's.
                if matches!(ta, Ty::Sum(..)) {
                    if let Some(joined) = self.sums_joined_raw(&ns) {
                        let saved = st.clone();
                        if self.sub(a, joined, env, st) {
                            return true;
                        }
                        *st = saved;
                    }
                }
                return self.split_below(a, &ns, b, env, st);
            }
        }
        match (ta, tb) {
            // `void` is the bottom type: nothing is ever returned as one.
            (Ty::Void, _) => true,
            // `nil` is the empty list, so any list of no elements.
            (Ty::Nil, Ty::Nil) | (Ty::Nil, Ty::Pair(_, _, _, true)) => true,
            // `false` is `#f`, a `bool`.
            (Ty::False, Ty::False) => true,
            (Ty::False, Ty::Base(y)) => self.interner.name(y) == "bool",
            (Ty::Nil, Ty::NList { size, .. }) => self.size_le(&Size::lit(0), &size),
            // An `i32` or `u32` is the fixnum it stands for, an `i64` or
            // `u64` the exact integer (a bignum past a fixnum): an `int`
            // (`TODO.md` §63; native code boxes a raw one where a value is
            // wanted, `direct/reps.rs`).
            (Ty::Base(x), Ty::Base(y)) => {
                x == y || (matches!(self.interner.name(x), "i8" | "u8" | "i32" | "u32" | "i64" | "u64") && self.interner.name(y) == "int")
            }
            // A natural is an integer; one of a known size, a natural.
            (Ty::Nat(_), Ty::Base(y)) => self.interner.name(y) == "int",
            (Ty::Nat(m), Ty::Nat(n)) => self.size_le(&m, &n),
            (Ty::Var(x), Ty::Var(y)) => env.var(&env.a, x) == env.var(&env.b, y),
            (
                Ty::Subr { conv: ca, effect: xa, params: pa, result: qa, spec: sa },
                Ty::Subr { conv: cb, effect: xb, params: pb, result: qb, spec: sb },
            ) => {
                // Conventions: the same, or any of FX-26's own as `fx`;
                // variables by the binders they stand for.
                let conv_ok = match (ca, cb) {
                    (Conv::Var(x), Conv::Var(y)) => env.var(&env.a, x) == env.var(&env.b, y),
                    _ => ca.fits(cb),
                };
                conv_ok
                    && pa.len() == pb.len()
                    && self.effect_le_in(&ea(&xa), &eb(&xb), env)
                    && pa.iter().zip(&pb).all(|(x, y)| self.sub(*y, *x, &flip, st))
                    && self.sub(qa, qb, env, st)
                    && crate::logic::spec_within(sa.as_deref(), sb.as_deref())
            }
            // References and pairs are mutable, so their contents are
            // invariant: FX-87's `ref` rule, and its pairs.
            (Ty::Place(r), Ty::Place(s)) => ra(r) == rb(s),
            (Ty::Ref(x, r), Ty::Ref(y, s)) => ra(r) == rb(s) && self.held(("a reference", "its contents"), r, x, y, env, st),
            (Ty::ICell(x, r), Ty::ICell(y, s)) => ra(r) == rb(s) && self.held(("an i-cell", "its contents"), r, x, y, env, st),
            // An array's length never changes, so it may be forgotten, as a
            // `nlist`'s is.
            (Ty::Array(x, m, r), Ty::Array(y, n, s)) => {
                ra(r) == rb(s) && self.size_le(&m, &n) && self.held(("an array", "its elements"), r, x, y, env, st)
            }
            // Frozen pairs cannot be written, so, as a frozen bloblet's
            // fields, their contents are covariant.
            // A pair that may be `nil` fits only a pair that may be too.
            (Ty::Pair(x1, x2, r, n), Ty::Pair(y1, y2, s, m)) if r.is_frozen() && self.frozen_le(ra(r), rb(s)) => {
                (!n || m) && self.sub(x1, y1, env, st) && self.sub(x2, y2, env, st)
            }
            (Ty::Pair(x1, x2, r, n), Ty::Pair(y1, y2, s, m)) => {
                (!n || m)
                    && ra(r) == rb(s)
                    && self.held(("a pair", "its head"), r, x1, y1, env, st)
                    && self.held(("a pair", "its tail"), r, x2, y2, env, st)
            }
            // A tag both delivers and receives values of its types, so it is
            // invariant in all of them, as a reference is in its contents.
            (
                Ty::PromptTag { answer: a1, payload: h1, effect: d1, region: r1 },
                Ty::PromptTag { answer: a2, payload: h2, effect: d2, region: r2 },
            ) => {
                ra(r1) == rb(r2)
                    && ea(&d1) == eb(&d2)
                    && self.sub(a1, a2, env, st)
                    && self.sub(a2, a1, &flip, st)
                    && self.sub(h1, h2, env, st)
                    && self.sub(h2, h1, &flip, st)
            }
            // Called like a subroutine: contravariant in what it takes,
            // covariant in what it gives and does.
            (
                Ty::Composable { arg: t1, answer: a1, effect: d1, region: r1, once: o1 },
                Ty::Composable { arg: t2, answer: a2, effect: d2, region: r2, once: o2 },
            ) => o1 == o2 && ra(r1) == rb(r2) && self.effect_le_in(&ea(&d1), &eb(&d2), env) && self.sub(t2, t1, &flip, st) && self.sub(a1, a2, env, st),
            (Ty::MarkKey(x, r), Ty::MarkKey(y, s)) => ra(r) == rb(s) && self.sub(x, y, env, st) && self.sub(y, x, &flip, st),
            // A bloblet's fields are invariant, as a reference's contents
            // are, unless they are frozen, when nothing can store into them.
            // A type lists at least a bloblet's fields: one of more fields
            // fits one of fewer, since fields count from the suffix, so
            // each keeps its offset (`TODO.md` §77).
            // Freezing is a change of type, never a subtype: a bloblet seen
            // as frozen through one name could still be written through
            // another.
            (
                Ty::Bloblet { fields: fa, region: r },
                Ty::Bloblet { fields: fb, region: s },
            ) => {
                // Frozen where its region is `(const r)` (TODO.md §367).
                let za = r.is_frozen();
                (ra(r) == rb(s) || (za && self.frozen_le(ra(r), rb(s))))
                    && za == s.is_frozen()
                    && fa.len() >= fb.len()
                    && fa.iter().zip(&fb).all(|(x, y)| self.sub(*x, *y, env, st) && (za || self.sub(*y, *x, &flip, st)))
                    // Fields past the wider type's are forgotten: only
                    // those no analysis of it needed (`forgettable`).
                    && fa[fb.len()..].iter().all(|x| self.forgettable(*x, r, za))
            }
            // Immutable, so covariant: a product in its fields, a sum in its
            // variants, and a sum with fewer tags fits one with more; and
            // each in its region, as frozen data is in the order of
            // lifetimes (`frozen_le`): the heap's where a place's is expected.
            (Ty::Product(pa, r), Ty::Product(pb, s)) => {
                (ra(r) == rb(s) || self.frozen_le(ra(r), rb(s)))
                    && pa.len() == pb.len()
                    && pa.iter().zip(&pb).all(|((la, x), (lb, y))| la == lb && self.sub(*x, *y, env, st))
            }
            (Ty::Sum(sa, r), Ty::Sum(sb, s)) => {
                (ra(r) == rb(s) || self.frozen_le(ra(r), rb(s)))
                    && sa.iter().all(|(la, x)| sb.iter().find(|(lb, _)| lb == la).is_some_and(|(_, y)| self.sub(*x, *y, env, st)))
            }
            // A `nlist` is frozen, so covariant in its elements; its size must
            // be the same, or forgotten as `finite`.
            (Ty::NList { elem: x, size: m, region: r }, Ty::NList { elem: y, size: n, region: s }) => {
                self.frozen_le(ra(r), rb(s)) && self.size_le(&m, &n) && self.sub(x, y, env, st)
            }
            // Any `nlist` is a finite list; a finite list is a `nlist` of some
            // length.
            (Ty::NList { elem: x, size, region: r }, Ty::Pair(y, tail, s, m)) => {
                // Not `nil` only if of at least one element.
                if !m && !self.size_le(&Size::lit(1), &size) {
                    return false;
                }
                // Of no elements, it has no tail to compare.
                // A `nlist` of some length has for its tail the same type.
                let rest = match size {
                    Size::Finite => Some(a),
                    _ if size.as_lit() == Some(0) => None,
                    _ => Some(self.arena.ty(Ty::NList { elem: x, size: self.tail_size(&size), region: r })),
                };
                self.frozen_le(ra(r), rb(s)) && self.sub(x, y, env, st) && rest.is_none_or(|rest| self.sub(rest, tail, env, st))
            }
            (Ty::Pair(x, tail, r, _), Ty::NList { elem: y, size: Size::Finite, region: s }) if matches!(r, Region::Frozen(_, true)) => {
                self.frozen_le(ra(r), rb(s)) && self.sub(x, y, env, st) && self.sub(tail, b, env, st)
            }
            // A generative type is related only to itself, argument by
            // argument, as its variance says; and a whole buffer's to its
            // view's (`TODO.md` §310), at the same arguments, the view's.
            (Ty::Named { which: g, args: xa }, Ty::Named { which: h, args: xb }) if g == h => self.named_sub(g, xa, &xb, env, st),
            (Ty::Named { which: g, args: xa }, Ty::Named { which: h, args: xb }) if VIEWS.contains(&(g, h)) => self.named_sub(h, xa, &xb, env, st),
            // A description function applied: the same function, given
            // the same descriptions (FX-91's congruence).
            (Ty::App { fun: f, args: xa }, Ty::App { fun: g, args: xb }) => {
                xa.len() == xb.len() && self.fun_same(f, g, env, st) && xa.iter().zip(&xb).all(|(x, y)| self.d_same(x, y, env, st))
            }
            // Modules: their values the same, in order, since a module is
            // a product of them; their types fewer, an abstract one met by
            // a transparent one (`first-class-modules.md`, M4).
            (Ty::Module { abs: aa, descs: da, vals: va }, Ty::Module { abs: ab, descs: db, vals: vb }) => {
                self.module_sub((a, b), (&aa, &da, &va), (&ab, &db, &vb), env, st)
            }
            (Ty::ParamSel(k, p, x), Ty::ParamSel(j, q, y)) => k == j && p == q && x == y,
            (Ty::MemberSel(k, _, x), Ty::MemberSel(j, _, y)) => k == j && x == y,
            // Two description functions (a module's transparent ones).
            (Ty::Lam { .. }, Ty::Lam { .. }) => self.fun_same(a, b, env, st),
            (Ty::Poly { binders: ba, body: xa }, Ty::Poly { binders: bb, body: xb }) => self.poly_sub((a, b), (&ba, xa), (&bb, xb), env, st),
            _ => false,
        }
    }

    /// `poly` ≤ `poly`, of `sub_rules`: the binders paired, of the same
    /// kinds and bounds, and showing the same (`#:show`, `TODO.md` §359:
    /// part of the type, so that what a body prints never depends on which
    /// of two types a check kept), and the bodies compared under them.
    fn poly_sub(&mut self, (a, b): (TyId, TyId), (ba, xa): (&[(DVar, Kind)], TyId), (bb, xb): (&[(DVar, Kind)], TyId), env: &BinderEnv, st: &mut SubState) -> bool {
        if ba.len() != bb.len() || ba.iter().zip(bb).any(|((v1, k1), (v2, k2))| k1 != k2 || self.arena.show_of(*v1) != self.arena.show_of(*v2)) {
            return false;
        }
        // Each pair of binders is named by the pair of nodes and its
        // position: entering the same pair again rebinds the same
        // name, as re-entering a scope shadows it, so the
        // environments stay finitely many.
        let mut inner = env.clone();
        for (i, ((va, _), (vb, _))) in ba.iter().zip(bb).enumerate() {
            let n = st.labels.len() as u32;
            let l = *st.labels.entry((a, b, i)).or_insert(DVar(u32::MAX - n));
            inner.a.insert(*va, l);
            inner.b.insert(*vb, l);
        }
        // Bounded region binders must have the same bounds; a
        // `distinct` one of `a`'s must be one of `b`'s, whose callers
        // promise at least what `a` needs.
        let bounds = ba.iter().zip(bb).all(|((va, _), (vb, _))| {
            let same = match (self.arena.bound(*va), self.arena.bound(*vb)) {
                (None, None) => true,
                (Some(x), Some(y)) => inner.region(&inner.a, x) == inner.region(&inner.b, y),
                _ => false,
            };
            same && (!self.arena.is_distinct(*va) || self.arena.is_distinct(*vb))
        });
        // An effect binder's bound (`TODO.md` §226): the expected
        // side's within the other's, none the loosest, so that
        // what may be given there may be given here; assumed in
        // comparing the bodies. As `F<:`'s rule, decidable here as
        // effects are finite sets.
        let mut effects = true;
        for ((va, _), (vb, _)) in ba.iter().zip(bb) {
            let l = inner.var(&inner.a, *va);
            let (x, y) = (self.arena.effect_bound(*va).cloned(), self.arena.effect_bound(*vb).cloned());
            let apps = self.arena.effect_apps.clone();
            let x = x.map(|x| inner.effect(&inner.a, &x, &apps));
            let y = y.map(|y| inner.effect(&inner.b, &y, &apps));
            effects &= match (&x, &y) {
                (None, _) => true,
                (Some(_), None) => false,
                (Some(x), Some(y)) => self.effect_le_in(y, x, &inner),
            };
            if let Some(y) = y {
                inner.bounds.insert(l, y);
            }
        }
        bounds && effects && self.sub(xa, xb, &inner, st)
    }

    /// Generative type `g` of `xa` ≤ of `xb`, of `sub_rules`: each argument
    /// as `g`'s variance there says.
    fn named_sub(&mut self, g: u32, mut xa: Vec<D>, xb: &[D], env: &BinderEnv, st: &mut SubState) -> bool {
        let ra = |r: Region| env.region(&env.a, r);
        let rb = |r: Region| env.region(&env.b, r);
        let apps = self.arena.effect_apps.clone();
        let ea = |e: &Effect| env.effect(&env.a, e, &apps);
        let eb = |e: &Effect| env.effect(&env.b, e, &apps);
        let flip = env.flip();
        // A blobref to an array that runs to the end of the suffix,
        // its length named where it was bound, is one of length
        // `finite`, which means just that (`TODO.md` §77).
        if g == BLOBREF_INDEX
            && let ([_, D::Type(xf)], [_, D::Type(yf)]) = (&xa[..], xb)
            && self.unsized_length(*yf) == Some(Size::Finite)
            && matches!(self.unsized_length(*xf), Some(Size::Lin { k: 0, terms }) if matches!(terms[..], [(v, 1)] if self.to_end_sizes.contains(&v)))
        {
            xa[1] = D::Type(self.with_unsized_length(*xf, Size::Finite));
        }
        let variance = self.generatives[g as usize].variance.clone();
        xa.iter().zip(xb).zip(variance).all(|((x, y), v)| match (x, y) {
            (D::Type(x), D::Type(y)) => match v {
                Variance::Co => self.sub(*x, *y, env, st),
                Variance::Contra => self.sub(*y, *x, &flip, st),
                Variance::Inv => self.sub(*x, *y, env, st) && self.sub(*y, *x, &flip, st),
            },
            // Frozen data is never written: at a region that
            // outlives the one expected, as a pair's (Kayak's).
            (D::Region(r), D::Region(s)) => ra(*r) == rb(*s) || (ra(*r).is_frozen() && self.frozen_le(ra(*r), rb(*s))),
            (D::Size(m), D::Size(n)) => self.size_eq(m, n),
            (D::Conv(Conv::Var(x)), D::Conv(Conv::Var(y))) => env.var(&env.a, *x) == env.var(&env.b, *y),
            (D::Conv(c), D::Conv(d)) => c == d,
            (D::Effect(d), D::Effect(e)) => match v {
                Variance::Co => self.effect_le_in(&ea(d), &eb(e), env),
                Variance::Contra => self.effect_le_in(&eb(e), &ea(d), env),
                Variance::Inv => ea(d) == eb(e),
            },
            (D::Fun(f), D::Fun(g)) => self.fun_same(*f, *g, env, st),
            _ => false,
        })
    }

    /// `n`, without the mark `restrict` gives an abstract type it keeps
    /// unnamed (`§hidden:t` is `t`).
    pub(crate) fn bare_name(&mut self, n: Sym) -> Sym {
        match self.interner.name(n).strip_prefix("§hidden:") {
            Some(m) => {
                let m = m.to_string();
                self.interner.intern(&m)
            }
            None => n,
        }
    }

    /// Whether value `a` of one module type is value `b` of another: the
    /// same name, or `b` the one `restrict` keeps unnamed (`§hidden:a`), a
    /// member a kept one's type names. Not the other way: a member kept
    /// unnamed is named by no client.
    pub(crate) fn val_fits_name(&self, a: Sym, b: Sym) -> bool {
        a == b || self.interner.name(b).strip_prefix("§hidden:") == Some(self.interner.name(a))
    }

    /// Module type `a` ≤ `b`: each abstract type of `b`'s an abstract type
    /// of `a`'s (paired as a `poly`'s binders are) or a transparent one
    /// (`b`'s abstract type is then what `a` says it is); each description
    /// of `b`'s one of `a`'s, the same; and their values the same names, in
    /// order, each `a`'s a subtype of `b`'s, since a module is a product of
    /// its values. Fewer values, or another order, `expect` makes by
    /// reshaping (`Checker::reshape`).
    fn module_sub(&mut self, (a, b): (TyId, TyId), (aa, da, va): ModuleView, (ab, db, vb): ModuleView, env: &BinderEnv, st: &mut SubState) -> bool {
        if aa.iter().any(|(n, _)| db.iter().any(|(m, _)| m == n)) || va.len() != vb.len() || va.iter().zip(vb).any(|((n, _), (m, _))| !self.val_fits_name(*n, *m)) {
            return false;
        }
        // A dependent module type's members naming earlier ones'
        // (`Ty::MemberSel`): `a`'s by `a`'s own, and `b`'s by `a`'s, so that a
        // later member is compared with the earlier ones `a`'s
        // (`docs/research/dependent-moduleof.md`, §4.4).
        let (va_closed, vb_closed);
        let (va, vb): (&[(Sym, TyId)], &[(Sym, TyId)]) = if self.dependent_vals(va) || self.dependent_vals(vb) {
            va_closed = self.members_closed(va);
            vb_closed = self.members_closed_as(vb, &va_closed);
            (&va_closed, &vb_closed)
        } else {
            (va, vb)
        };
        // An abstract type a type restricted to other names keeps unnamed,
        // `§hidden:t` (`restrict`), is still `t`'s.
        let bare = |c: &mut Self, ps: &[(Sym, DVar)]| -> Vec<(Sym, DVar)> { ps.iter().map(|(n, v)| (c.bare_name(*n), *v)).collect() };
        let (aa, ab) = (&bare(self, aa), &bare(self, ab));
        let mut inner = env.clone();
        for (i, (n, y)) in ab.iter().enumerate() {
            match aa.iter().find(|(m, _)| m == n) {
                Some((_, x)) if self.arena.dvar_kind_known(*x) != self.arena.dvar_kind_known(*y) => return false,
                // Showing the same (`#:show`, §359), as `poly_sub`'s binders.
                Some((_, x)) if self.arena.show_of(*x) != self.arena.show_of(*y) => return false,
                Some((_, x)) => {
                    let k = st.labels.len() as u32;
                    let l = *st.labels.entry((a, b, i)).or_insert(DVar(u32::MAX - k));
                    inner.a.insert(*x, l);
                    inner.b.insert(*y, l);
                }
                // Hidden here: it may hide no loop (`docs/research/hidden-loops.md`).
                None if self.hides_in(da, *n) => return false,
                None if da.iter().any(|(m, _)| m == n) => {}
                None => return false,
            }
        }
        let (bd, bv) = match st.modules.get(&(a, b)) {
            Some(parts) => parts.clone(),
            None => {
                // `b`'s abstract types that `a` defines: those definitions,
                // `a`'s own abstract types in them named as paired.
                let to_label: HashMap<DVar, D> = inner
                    .a
                    .iter()
                    .map(|(x, l)| {
                        let t = self.arena.ty(Ty::Var(*l));
                        (*x, if matches!(self.arena.dvar_kind_known(*x), Some(Kind::Arrow(_))) { D::Fun(t) } else { D::Type(t) })
                    })
                    .collect();
                let mut by: HashMap<DVar, D> = HashMap::default();
                for (n, y) in ab {
                    if !aa.iter().any(|(m, _)| m == n)
                        && let Some((_, d)) = da.iter().find(|(m, _)| m == n)
                    {
                        let d = self.subst(*d, &to_label);
                        let d = if matches!(self.arena.dvar_kind_known(*y), Some(Kind::Arrow(_))) { D::Fun(d) } else { D::Type(d) };
                        by.insert(*y, d);
                    }
                }
                let parts: ModuleParts = (
                    db.iter().map(|(n, t)| (*n, self.subst(*t, &by))).collect(),
                    vb.iter().map(|(n, t)| (*n, self.subst(*t, &by))).collect(),
                );
                st.modules.insert((a, b), parts.clone());
                parts
            }
        };
        let flip = inner.flip();
        bd.iter().all(|(n, y)| da.iter().find(|(m, _)| m == n).is_some_and(|(_, x)| self.sub(*x, *y, &inner, st) && self.sub(*y, *x, &flip, st)))
            && va.iter().zip(&bv).all(|((_, x), (_, y))| self.sub(*x, *y, &inner, st))
    }

    // ---------------------------------------------------------- substitution
    /// `t` with each binder in `map` replaced — what `proj` does. Recursive
    /// types are copied as cycles: each node is given its slot before its
    /// children are built.
    /// Whether `t` is data that mentions no variable: built of base types,
    /// `nil`, `false`, unions, sums, products, pairs, references and arrays,
    /// at regions that are constants, as far as it goes (`seen`, a cycle
    /// met again). What substitution can change, it is not; anything else,
    /// a procedure say, counted not closed. As `k-closed-in?`.
    pub(crate) fn closed_data(&self, t: TyId, seen: &mut crate::ast::TySet) -> bool {
        let t = self.arena.resolve(t);
        if !seen.insert(t) {
            return true;
        }
        let region = |r: &Region| !matches!(r, Region::Var(_) | Region::Frozen(Some(_), _));
        match self.arena.get(t).clone() {
            Ty::Base(_) | Ty::Void | Ty::Nil | Ty::False => true,
            Ty::Union(ms) | Ty::AllOf(ms) => ms.iter().all(|m| self.closed_data(*m, seen)),
            Ty::Sum(ps, r) | Ty::Product(ps, r) => region(&r) && ps.iter().all(|(_, p)| self.closed_data(*p, seen)),
            Ty::Pair(a, b, r, _) => region(&r) && self.closed_data(a, seen) && self.closed_data(b, seen),
            Ty::Ref(a, r) | Ty::Array(a, _, r) => region(&r) && self.closed_data(a, seen),
            _ => false,
        }
    }

    pub fn subst(&mut self, t: TyId, map: &HashMap<DVar, D>) -> TyId {
        // A substitution of its own (a `dlambda` reduced inside another)
        // keeps nothing of another's.
        let keep = self.subst_keep.take();
        let r = self.subst_memo(t, map, &mut Default::default());
        self.subst_keep = keep;
        r
    }

    /// A description substituted into, sharing `memo` with the type it is
    /// part of.
    pub(crate) fn subst_d_memo(&mut self, d: &D, map: &HashMap<DVar, D>, memo: &mut crate::ast::TyMap<TyId>) -> D {
        match d {
            D::Type(t) => D::Type(self.subst_memo(*t, map, memo)),
            D::Fun(f) => D::Fun(self.subst_memo(*f, map, memo)),
            D::Region(r) => D::Region(subst_region(*r, map)),
            D::Effect(e) => D::Effect(subst_effect(e, map, &self.arena)),
            D::Size(z) => D::Size(crate::sizes::subst_size(z, map)),
            D::Conv(c) => D::Conv(match c {
                Conv::Var(v) => match map.get(v) {
                    Some(D::Conv(by)) => *by,
                    _ => *c,
                },
                c => *c,
            }),
        }
    }

    pub(crate) fn subst_memo(&mut self, t: TyId, map: &HashMap<DVar, D>, memo: &mut crate::ast::TyMap<TyId>) -> TyId {
        let t = self.arena.resolve(t);
        if self.subst_keep.as_ref().is_some_and(|k| k.contains(&t)) {
            return t;
        }
        if let Some(&n) = memo.get(&t) {
            return n;
        }
        if self.closed_named.contains(&t) {
            return t;
        }
        // What it leaves, itself (`subst_leaves`).
        if self.subst_leaves(t, map) {
            return t;
        }
        let ty = self.arena.get(t).clone();
        match ty {
            Ty::Base(_) | Ty::Void | Ty::Link(None) => return t,
            Ty::Select(m, n) => return self.select_map.get(&(m, n)).copied().unwrap_or(t),
            Ty::ParamSel(k, p, n) => return self.param_map.get(&(k, p, n)).copied().unwrap_or(t),
            Ty::MemberSel(k, _, n) => return self.member_map.get(&(k, n)).copied().unwrap_or(t),
            Ty::Var(v) => {
                return match map.get(&v) {
                    Some(D::Type(x) | D::Fun(x)) => *x,
                    _ => t,
                };
            }
            _ => {}
        }
        let slot = self.arena.ty(Ty::Link(None));
        // A function applied, given what it is substituted by: reduced, if
        // it is a `dlambda` now.
        if let Ty::App { fun, args } = &ty {
            memo.insert(t, slot);
            let f = self.subst_memo(*fun, map, memo);
            let args: Vec<D> = args.iter().map(|d| self.subst_d_memo(d, map, memo)).collect();
            let to = match self.apply_fun(f, args) {
                D::Type(x) => x,
                // A function to another kind, in a type: left as it was.
                _ => t,
            };
            self.arena.set_link(slot, to);
            return slot;
        }
        memo.insert(t, slot);
        let region = |r: Region| subst_region(r, map);
        let new = match ty {
            Ty::Subr { conv, effect, params, result, spec } => {
                let conv = match conv {
                    Conv::Var(v) => match map.get(&v) {
                        Some(D::Conv(c)) => *c,
                        _ => conv,
                    },
                    c => c,
                };
                let effect = subst_effect(&effect, map, &self.arena);
                let params = params.iter().map(|p| self.subst_memo(*p, map, memo)).collect();
                let result = self.subst_memo(result, map, memo);
                Ty::Subr { conv, effect, params, result, spec }
            }
            // Its binders shadow the map's: a `poly` in an equi-recursive
            // type, met again within itself, binds the same variables, and
            // its body is not the instance's (Heist's, `TODO.md` §211, 4).
            Ty::Poly { binders, body } if binders.iter().any(|(b, _)| map.contains_key(b)) => {
                let inner: HashMap<DVar, D> = map.iter().filter(|(v, _)| !binders.iter().any(|(b, _)| b == *v)).map(|(v, d)| (*v, d.clone())).collect();
                if inner.is_empty() {
                    self.arena.set_link(slot, t);
                    return slot;
                }
                Ty::Poly { binders, body: self.subst_memo(body, &inner, &mut Default::default()) }
            }
            Ty::Poly { binders, body } => Ty::Poly { binders, body: self.subst_memo(body, map, memo) },
            Ty::Ref(a, r) => Ty::Ref(self.subst_memo(a, map, memo), region(r)),
            Ty::Array(a, n, r) => Ty::Array(self.subst_memo(a, map, memo), crate::sizes::subst_size(&n, map), region(r)),
            Ty::ICell(a, r) => Ty::ICell(self.subst_memo(a, map, memo), region(r)),
            Ty::Place(r) => Ty::Place(region(r)),
            Ty::Pair(a, b, r, n) => Ty::Pair(self.subst_memo(a, map, memo), self.subst_memo(b, map, memo), region(r), n),
            Ty::PromptTag { answer, payload, effect, region: r } => Ty::PromptTag {
                answer: self.subst_memo(answer, map, memo),
                payload: self.subst_memo(payload, map, memo),
                effect: subst_effect(&effect, map, &self.arena),
                region: region(r),
            },
            Ty::Composable { arg, answer, effect, region: r, once } => Ty::Composable {
                arg: self.subst_memo(arg, map, memo),
                answer: self.subst_memo(answer, map, memo),
                effect: subst_effect(&effect, map, &self.arena),
                region: region(r),
                once,
            },
            Ty::MarkKey(t, r) => Ty::MarkKey(self.subst_memo(t, map, memo), region(r)),
            Ty::Product(parts, r) => Ty::Product(parts.iter().map(|(l, t)| (*l, self.subst_memo(*t, map, memo))).collect(), region(r)),
            Ty::Sum(parts, r) => Ty::Sum(parts.iter().map(|(l, t)| (*l, self.subst_memo(*t, map, memo))).collect(), region(r)),
            Ty::Union(ms) => Ty::Union(ms.iter().map(|t| self.subst_memo(*t, map, memo)).collect()),
            Ty::AllOf(ms) => Ty::AllOf(ms.iter().map(|t| self.subst_memo(*t, map, memo)).collect()),
            Ty::Module { abs, descs, vals } => Ty::Module {
                abs,
                descs: descs.iter().map(|(l, t)| (*l, self.subst_memo(*t, map, memo))).collect(),
                vals: vals.iter().map(|(l, t)| (*l, self.subst_memo(*t, map, memo))).collect(),
            },
            Ty::Bloblet { fields, region: r } => Ty::Bloblet {
                fields: fields.iter().map(|f| self.subst_memo(*f, map, memo)).collect(),
                region: region(r),
            },
            Ty::NList { elem, size, region: r } => {
                Ty::NList { elem: self.subst_memo(elem, map, memo), size: crate::sizes::subst_size(&size, map), region: region(r) }
            }
            Ty::Nat(size) => Ty::Nat(crate::sizes::subst_size(&size, map)),
            Ty::Named { which, args } => Ty::Named { which, args: args.iter().map(|d| self.subst_d_memo(d, map, memo)).collect() },
            Ty::Lam { params, body } => Ty::Lam { params, body: self.subst_d_memo(&body, map, memo) },
            other => other,
        };
        let id = self.arena.ty(new);
        self.arena.set_link(slot, id);
        slot
    }
}

/// What a type holds that a substitution acts on other than by its map
/// (`Checker::fv_walk`): a `select` (by the selects given), a parameter's
/// `select` (by the parameters given), an application (which may reduce),
/// an unbound link (which may come to hold anything).
const FV_SELECT: u8 = 1;
const FV_PARAM: u8 = 2;
const FV_APP: u8 = 4;
const FV_UNBOUND: u8 = 8;
const FV_MEMBER: u8 = 16;

impl Checker {
    /// Whether substituting `map` (and the selects and parameters given now)
    /// leaves `t` as it is: none of the variables in it is `map`'s, and it
    /// holds nothing else a substitution acts on now. Then it is itself,
    /// unwalked, cycle or not; it was copied whole (a module's type at each
    /// use of the file that makes it: Heist's request, `TODO.md` §178). As
    /// the checker written in FX-26's `k-subst-leaves?`.
    fn subst_leaves(&mut self, t: TyId, map: &HashMap<DVar, D>) -> bool {
        let (vars, flags, _) = self.fv_walk(t, 1, &mut HashMap::default());
        flags & FV_APP == 0
            && (flags & FV_SELECT == 0 || self.select_map.is_empty())
            && (flags & FV_PARAM == 0 || self.param_map.is_empty())
            && (flags & FV_MEMBER == 0 || self.member_map.is_empty())
            && vars.iter().all(|v| !map.contains_key(v))
    }

    /// Type `t`'s free substitutables, walked at depth `d` (from 1): the
    /// description variables in it, bound in it or not (a substitution acts
    /// on those too: binders are not renamed), as substitution meets them;
    /// what else in it a substitution acts on ([`FV_SELECT`] and the
    /// others); and the depth of the shallowest type still being walked
    /// (`on`) it met again. Kept by type when complete (it met none above
    /// it) and of nothing flagged: a `select`, a parameter's or an
    /// application is made a link to what it resolves to, which may hold
    /// variables (`modules.rs`), and an unbound link may be filled; any other
    /// type is only made a link to one of the same parts.
    fn fv_walk(&mut self, t0: TyId, d: u32, on: &mut HashMap<TyId, u32>) -> (std::collections::BTreeSet<DVar>, u8, u32) {
        use std::collections::BTreeSet;
        let t = self.arena.resolve(t0);
        if let Some(Some(vs)) = self.fv_memo.get(t.0 as usize) {
            return (vs.iter().copied().collect(), 0, u32::MAX);
        }
        if let Some(&at) = on.get(&t) {
            return (BTreeSet::new(), 0, at);
        }
        on.insert(t, d);
        let (mut vs, mut flags, mut low) = (BTreeSet::new(), 0u8, u32::MAX);
        let mut tys: Vec<TyId> = Vec::new();
        let mut ds: Vec<D> = Vec::new();
        let region = |r: &Region, vs: &mut BTreeSet<DVar>| match *r {
            Region::Var(v) | Region::Frozen(Some(v), _) => {
                vs.insert(v);
            }
            _ => {}
        };
        let conv = |c: &Conv, vs: &mut BTreeSet<DVar>| {
            if let Conv::Var(v) = c {
                vs.insert(*v);
            }
        };
        let size = |z: &Size, vs: &mut BTreeSet<DVar>| {
            if let Size::Lin { terms, .. } = z {
                vs.extend(terms.iter().map(|(v, _)| *v));
            }
        };
        match self.arena.get(t).clone() {
            Ty::Var(v) => {
                vs.insert(v);
            }
            Ty::Link(_) => flags |= FV_UNBOUND,
            Ty::Select(..) => flags |= FV_SELECT,
            Ty::ParamSel(..) => flags |= FV_PARAM,
            Ty::MemberSel(..) => flags |= FV_MEMBER,
            Ty::App { fun, args } => {
                flags |= FV_APP;
                tys.push(fun);
                ds = args;
            }
            Ty::Subr { conv: c, effect, params, result, .. } => {
                conv(&c, &mut vs);
                self.effect_vars(&effect, &mut vs);
                tys.extend(params);
                tys.push(result);
            }
            Ty::Poly { body, .. } => tys.push(body),
            Ty::Ref(a, r) | Ty::ICell(a, r) | Ty::MarkKey(a, r) => {
                tys.push(a);
                region(&r, &mut vs);
            }
            Ty::Array(a, n, r) => {
                tys.push(a);
                size(&n, &mut vs);
                region(&r, &mut vs);
            }
            Ty::Place(r) => region(&r, &mut vs),
            Ty::Pair(a, b, r, _) => {
                tys.extend([a, b]);
                region(&r, &mut vs);
            }
            Ty::PromptTag { answer, payload, effect, region: r } => {
                tys.extend([answer, payload]);
                self.effect_vars(&effect, &mut vs);
                region(&r, &mut vs);
            }
            Ty::Composable { arg, answer, effect, region: r, .. } => {
                tys.extend([arg, answer]);
                self.effect_vars(&effect, &mut vs);
                region(&r, &mut vs);
            }
            Ty::Product(ps, r) | Ty::Sum(ps, r) => {
                tys.extend(ps.iter().map(|(_, t)| *t));
                region(&r, &mut vs);
            }
            Ty::Union(ms) | Ty::AllOf(ms) => tys.extend(ms),
            Ty::Module { descs, vals, .. } => tys.extend(descs.iter().chain(&vals).map(|(_, t)| *t)),
            Ty::Bloblet { fields, region: r, .. } => {
                tys.extend(fields);
                region(&r, &mut vs);
            }
            Ty::NList { elem, size: z, region: r } => {
                tys.push(elem);
                size(&z, &mut vs);
                region(&r, &mut vs);
            }
            Ty::Nat(z) => size(&z, &mut vs),
            Ty::Named { args, .. } => ds = args,
            Ty::Lam { body, .. } => ds = vec![body],
            Ty::Base(_) | Ty::Void | Ty::Nil | Ty::False => {}
        }
        for d0 in &ds {
            match d0 {
                D::Type(x) | D::Fun(x) => tys.push(*x),
                D::Region(r) => region(r, &mut vs),
                D::Effect(e) => self.effect_vars(e, &mut vs),
                D::Size(z) => size(z, &mut vs),
                D::Conv(c) => conv(c, &mut vs),
            }
        }
        for x in tys {
            let (v, f, l) = self.fv_walk(x, d + 1, on);
            vs.extend(v);
            flags |= f;
            low = low.min(l);
        }
        on.remove(&t);
        if low >= d && flags == 0 {
            let i = t.0 as usize;
            if self.fv_memo.len() <= i {
                self.fv_memo.resize(i + 1, None);
            }
            self.fv_memo[i] = Some(vs.iter().copied().collect());
        }
        (vs, flags, low)
    }

    /// The description variables of effect `e`, as `subst_effect` meets
    /// them: an application's head, and what it is given but types.
    fn effect_vars(&self, e: &Effect, vs: &mut std::collections::BTreeSet<DVar>) {
        for a in &e.0 {
            match *a {
                Atom::Var(v) => {
                    vs.insert(v);
                }
                Atom::App(n) => {
                    let (head, args) = self.arena.effect_apps.parts(n);
                    vs.insert(head);
                    for x in &args {
                        match x {
                            EArg::Region(Region::Var(v) | Region::Frozen(Some(v), _)) => {
                                vs.insert(*v);
                            }
                            EArg::Effect(e) => self.effect_vars(e, vs),
                            EArg::Size(Size::Lin { terms, .. }) => vs.extend(terms.iter().map(|(v, _)| *v)),
                            EArg::Conv(Conv::Var(v)) => {
                                vs.insert(*v);
                            }
                            _ => {}
                        }
                    }
                }
                Atom::Read(r) | Atom::Write(r) | Atom::Alloc(r) | Atom::Goto(r) | Atom::Comefrom(r) | Atom::Await(r) | Atom::Init(r) | Atom::Send(r) | Atom::Receive(r) => {
                    if let Region::Var(v) | Region::Frozen(Some(v), _) = r {
                        vs.insert(v);
                    }
                }
                Atom::Spin | Atom::Io(_) | Atom::Nondet | Atom::Stage | Atom::Gensym | Atom::Flush => {}
            }
        }
    }
}

/// `r` with `map`'s regions for its variables: frozen data's place too.
pub(crate) fn subst_region(r: Region, map: &HashMap<DVar, D>) -> Region {
    match r {
        Region::Var(v) => match map.get(&v) {
            Some(D::Region(x)) => *x,
            _ => r,
        },
        Region::Frozen(Some(p), f) => match map.get(&p) {
            Some(D::Region(Region::Var(q))) => Region::Frozen(Some(*q), f),
            // A constant's place is the heap's (`(place-of @c)`).
            Some(D::Region(Region::Heap | Region::Const(_))) => Region::Frozen(None, f),
            _ => r,
        },
        c => c,
    }
}

/// What an effect function is given, substituted into.
fn subst_earg(a: &EArg, map: &HashMap<DVar, D>, arena: &crate::ast::Arena) -> EArg {
    match a {
        EArg::Region(r) => EArg::Region(subst_region(*r, map)),
        EArg::Effect(e) => EArg::Effect(subst_effect(e, map, arena)),
        EArg::Size(z) => EArg::Size(crate::sizes::subst_size(z, map)),
        EArg::Conv(c) => EArg::Conv(match c {
            Conv::Var(v) => match map.get(v) {
                Some(D::Conv(by)) => *by,
                _ => *c,
            },
            c => *c,
        }),
    }
}

/// What an effect function is given, as a description.
pub(crate) fn earg_d(a: EArg) -> D {
    match a {
        EArg::Region(r) => D::Region(r),
        EArg::Effect(e) => D::Effect(e),
        EArg::Size(z) => D::Size(z),
        EArg::Conv(c) => D::Conv(c),
    }
}

/// An effect substituted into. A read, allocation or await at data frozen
/// into the heap is pure (`Checker::frozen`), and so is dropped: a region
/// variable instantiated at `acyclic` or `const` leaves none behind.
pub(crate) fn subst_effect(e: &Effect, map: &HashMap<DVar, D>, arena: &crate::ast::Arena) -> Effect {
    let mut out = Effect::pure();
    for a in &e.0 {
        let sub_r = |r: Region| subst_region(r, map);
        if let Atom::Read(r) | Atom::Alloc(r) | Atom::Await(r) = *a
            && matches!(sub_r(r), Region::Frozen(None, _))
        {
            // A wait dropped leaves `spin` (`Effect::waits_dropped`).
            if matches!(a, Atom::Await(_)) {
                out.0.insert(Atom::Spin);
            }
            continue;
        }
        let piece = match *a {
            Atom::Var(v) => match map.get(&v) {
                Some(D::Effect(x)) => x.clone(),
                _ => Effect::atom(*a),
            },
            Atom::Read(r) => Effect::atom(Atom::Read(sub_r(r))),
            Atom::Write(r) => Effect::atom(Atom::Write(sub_r(r))),
            Atom::Alloc(r) => Effect::atom(Atom::Alloc(sub_r(r))),
            Atom::Goto(r) => Effect::atom(Atom::Goto(sub_r(r))),
            Atom::Comefrom(r) => Effect::atom(Atom::Comefrom(sub_r(r))),
            Atom::Await(r) => Effect::atom(Atom::Await(sub_r(r))),
            Atom::Init(r) => Effect::atom(Atom::Init(sub_r(r))),
            Atom::Send(r) => Effect::atom(Atom::Send(sub_r(r))),
            Atom::Receive(r) => Effect::atom(Atom::Receive(sub_r(r))),
            Atom::Spin => Effect::atom(Atom::Spin),
            Atom::Io(k) => Effect::atom(Atom::Io(k)),
            Atom::Nondet => Effect::atom(Atom::Nondet),
            Atom::Stage => Effect::atom(Atom::Stage),
            Atom::Gensym => Effect::atom(Atom::Gensym),
            Atom::Flush => Effect::atom(Atom::Flush),
            // An effect function applied: given what it is substituted by,
            // reduced if that is a `dlambda`.
            Atom::App(n) => {
                let (head, args) = arena.effect_apps.parts(n);
                let args: Vec<EArg> = args.iter().map(|x| subst_earg(x, map, arena)).collect();
                match map.get(&head) {
                    Some(D::Fun(f)) => match arena.get(*f) {
                        Ty::Var(w) => Effect::atom(arena.effect_apps.atom(*w, args)),
                        Ty::Lam { params, body: D::Effect(body) } if params.len() == args.len() => {
                            let given: HashMap<DVar, D> = params.iter().map(|(v, _)| *v).zip(args.into_iter().map(earg_d)).collect();
                            subst_effect(body, &given, arena)
                        }
                        _ => Effect::atom(*a),
                    },
                    _ => Effect::atom(arena.effect_apps.atom(head, args)),
                }
            }
        };
        out = out.union(&piece);
    }
    out
}

// ---------------------------------------------------------------- prompts
impl Checker {
    /// `(prompt tag body handler)`.
    ///
    /// The tag's type fixes what crosses the prompt: the body must produce
    /// the answer type `A`, the handler must take the payload `H` to an `A`,
    /// and the body's effect must be within the tag's bound `D` apart from
    /// control on the tag's region `R` — the bound is what a continuation
    /// captured up to this prompt is said to do when it is called.
    ///
    /// Then the prompt delimits: `(goto R)` and `(comefrom R)` are removed
    /// from the body's effect, but only if the body can reach no tag in `R`
    /// other than this one. A region can hold many tags, and an abort to
    /// another of them passes straight through this prompt. So the condition
    /// is on the body's free variables: none may have a type mentioning `R`,
    /// except the tag itself when `tag` is a variable. A tag the body makes
    /// for itself is fine: an abort to it with no prompt of its own inside
    /// the body is an error, not a jump past this one.
    // ------------------------------------------------------------- tagcase
    /// `tagcase`. `expected`, when checking, is what every arm is checked
    /// against; otherwise the result is the arms' types' least upper bound
    /// among themselves.
    /// Whether a product's labels are 1, 2, … in order, a `tupleof`'s: only
    /// such a product's fields are bound by position (`TODO.md` §191).
    pub(crate) fn positional(&self, fs: &[(Sym, TyId)]) -> bool {
        fs.iter().enumerate().all(|(i, (l, _))| self.interner.name(*l) == (i + 1).to_string())
    }

    pub(crate) fn synth_tagcase(
        &mut self,
        e: ExpId,
        scrutinee: ExpId,
        arms: &[Arm],
        els: &Option<(Sym, ExpId)>,
        expected: Option<TyId>,
    ) -> R<(TyId, Effect)> {
        let span = self.arena.span_of(e);
        let (st, mut eff) = self.synth(scrutinee)?;
        // A union of sums: its head form, the one sum they are together.
        let st = self.sum_head(st).unwrap_or(st);
        // A generative datatype: its variants, an `else` given the datatype.
        let whole = st;
        let datatype = self.datatype_view(st);
        let st = datatype.unwrap_or(st);
        // A blobref to a flat sum (`TODO.md` §77): each arm given a blobref
        // to its variant, the `else` the blobref as it is; the tag read from
        // the owner's region, by the layout's code told the compilers.
        let flat = self.blobref_parts(st).and_then(|(b, f)| Some((b, self.flat_sum_layout(f)?)));
        let variants = match &flat {
            Some((b, (code, _, _, vs))) => {
                let region = self.owner_region(st, *b).map_err(|(_, why)| FxError::at(span, why))?;
                eff.0.insert(Atom::Read(region));
                self.facts.datum.insert(e, Datum::Layout(*code as usize));
                vs.iter().map(|(l, g)| (*l, self.blobref_of(*b, *g))).collect()
            }
            None => {
                let Ty::Sum(variants, region) = self.arena.get(st).clone() else {
                    return Err(FxError::at(self.arena.span_of(scrutinee), format!("a sum is expected here, and this is a {}", self.show_ty(st))));
                };
                Self::read_data_at(&mut eff, region);
                variants
            }
        };
        let st_region = match self.arena.get(st) {
            Ty::Sum(_, r) if flat.is_none() => *r,
            _ => Region::DATA,
        };
        // A flat sum's shown as the sum of blobrefs its arms see.
        let shown = if flat.is_some() { self.arena.ty(Ty::Sum(variants.clone(), Region::DATA)) } else { whole };
        let mut types = Vec::new();
        for (i, arm) in arms.iter().enumerate() {
            let Some((_, t)) = variants.iter().find(|(l, _)| *l == arm.tag) else {
                let err = FxError::at(self.arena.span_of(arm.body), format!("a {} has no tag `{}`", self.show_ty(shown), self.interner.name(arm.tag)));
                // Checked against one member of an `allof`, an arm its type
                // rules out cannot run: skipped.
                if let Some(dead) = self.dead_arms.last_mut() {
                    let at = dead.counts.entry((e, i)).or_insert((0, err.clone()));
                    at.0 += 1;
                    at.1 = err;
                    dead.now.push(arm.body);
                    continue;
                }
                return Err(err);
            };
            let bound: Vec<(Sym, TyId)> = match &arm.bind {
                ArmBind::Value(x) => vec![(*x, *t)],
                ArmBind::Fields(xs) => match self.arena.get(*t).clone() {
                    Ty::Product(fs, _) if fs.len() == xs.len() && self.positional(&fs) => xs.iter().zip(&fs).map(|(x, (_, t))| (*x, *t)).collect(),
                    ty => {
                        // A product with names of its own is not taken apart
                        // by position (`TODO.md` §191).
                        let named = match ty {
                            Ty::Product(fs, _) if !self.positional(&fs) => NOT_POSITIONAL,
                            _ => "",
                        };
                        return Err(FxError::at(self.arena.span_of(arm.body), format!("`{}` carries a {}, which cannot be taken apart into {} name(s){named}", self.interner.name(arm.tag), self.show_ty(*t), xs.len())));
                    }
                },
            };
            let (t, be) = self.in_scope(&bound, |c| match expected {
                Some(x) => Ok((x, c.check(arm.body, x)?)),
                None => c.synth(arm.body),
            })?;
            eff = eff.union(&be);
            types.push(t);
        }
        let rest: Vec<(Sym, TyId)> = variants.iter().filter(|(l, _)| !arms.iter().any(|a| a.tag == *l)).cloned().collect();
        match els {
            Some((y, body)) => {
                let rest_ty = if flat.is_some() || datatype.is_some() { whole } else { self.arena.ty(Ty::Sum(rest, st_region)) };
                let (t, be) = self.in_scope(&[(*y, rest_ty)], |c| match expected {
                    Some(x) => Ok((x, c.check(*body, x)?)),
                    None => c.synth(*body),
                })?;
                eff = eff.union(&be);
                types.push(t);
            }
            None if !rest.is_empty() => {
                let names: Vec<&str> = rest.iter().map(|(l, _)| self.interner.name(*l)).collect();
                return Err(FxError::at(span, format!("this `tagcase` has no arm for {}", names.join(", "))));
            }
            None => {}
        }
        let t = match expected {
            Some(x) => x,
            None => {
                // `nil` is what the other arms are, as in an `if`.
                let types = self.join_with_nil(&types);
                // One the others are within; else, of sums, their join.
                let found = types.iter().copied().find(|t| types.clone().iter().all(|u| self.subtype(*u, *t)));
                let found = found.or_else(|| types[1..].iter().try_fold(types[0], |t, u| self.branch_join(t, *u, 0)));
                let Some(t) = found else {
                    let shown: Vec<String> = types.iter().map(|t| self.show_ty(*t)).collect();
                    return Err(FxError::at(span, format!("the arms are {}", shown.join(", "))));
                };
                t
            }
        };
        let eff = self.mask(e, &eff, t);
        Ok((t, eff))
    }

    /// The least type above two branches' `a` and `b`, if there is one: the
    /// wider, if one is within the other; a `nat`, of two naturals; or, of
    /// two sums, the sum of each's variants, a tag both have carrying its
    /// payloads' join: `a`'s variants in order, then `b`'s that `a` has not
    /// (as `check-synth.fx`'s `k-branch-join`). `depth` bounds the descent
    /// through recursive sums.
    pub(crate) fn branch_join(&mut self, a: TyId, b: TyId, depth: usize) -> Option<TyId> {
        if self.subtype(a, b) {
            return Some(b);
        }
        if self.subtype(b, a) {
            return Some(a);
        }
        if let Some(t) = self.nat_join(a, b) {
            return Some(t);
        }
        if depth > 32 {
            return None;
        }
        let (Ty::Sum(xs, r), Ty::Sum(ys, q)) = (self.arena.get(self.arena.resolve(a)).clone(), self.arena.get(self.arena.resolve(b)).clone()) else {
            return None;
        };
        let region = self.frozen_join(r, q)?;
        let mut parts = xs;
        for (l, u) in ys {
            match parts.iter().position(|(m, _)| *m == l) {
                Some(i) => parts[i].1 = self.branch_join(parts[i].1, u, depth + 1)?,
                None => parts.push((l, u)),
            }
        }
        Some(self.arena.ty(Ty::Sum(parts, region)))
    }

    /// `env` cut back to `n` bindings, and the known procedures among those
    /// cut forgotten.
    pub(crate) fn truncate_env(&mut self, n: usize) {
        self.env.truncate(n);
        self.known.retain(|(_, i)| *i < n);
        self.global_slots.retain(|i| *i < n);
        self.fixed_slots.retain(|i| *i < n);
    }

    /// Run `f` with `bound` in scope.
    pub(crate) fn in_scope<T>(&mut self, bound: &[(Sym, TyId)], f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let depth = self.env.len();
        self.env.extend_from_slice(bound);
        let r = f(self);
        self.truncate_env(depth);
        r
    }

    // --------------------------------------------------------------- bloblets
    /// A sum or product `e` made in place `p` (`BlobletOp::Placed`, which
    /// `placing-in` makes), at `(acyclic p)` (the heap's frozen data, for the
    /// heap), allocating in `p`. Checked against a sum or product, `e` is
    /// checked against it, and is made of its parts.
    ///
    /// A field so made (`field`, `BlobletOp::PlacedField`) checked against a
    /// sum or product of the heap's, `acyclic`, is made in the heap instead,
    /// as its type says (`Datum::InHeap`).
    fn synth_placed(&mut self, e: ExpId, args: &[ExpId], expected: Option<TyId>, field: bool) -> R<(TyId, Effect)> {
        let [p, x] = args else { unreachable!("parsed") };
        let (pt, mut eff) = self.synth(*p)?;
        if let Exp::App { fun, .. } = self.arena.exp_at(*x).clone() {
            return self.synth_placed_pair(e, *p, pt, eff, *x, fun, expected);
        }
        let in_heap = expected.map(|t| self.arena.resolve(t)).filter(|t| {
            field && matches!(self.arena.get(*t), Ty::Sum(_, r) | Ty::Product(_, r) if *r == Region::DATA)
        });
        if let Some(t) = in_heap {
            self.facts.datum.insert(e, Datum::InHeap);
            eff = eff.union(&self.check(*x, t)?);
            let eff = self.mask(e, &eff, t);
            return Ok((t, eff));
        }
        let Ty::Place(g) = self.arena.get(pt).clone() else {
            return Err(FxError::at(self.arena.span_of(*p), format!("a place is expected here, and this is a {}", self.show_ty(pt))));
        };
        let at = match g {
            Region::Var(v) => Region::Frozen(Some(v), true),
            _ => Region::DATA,
        };
        let want = expected.map(|t| self.arena.resolve(t)).filter(|t| matches!(self.arena.get(*t), Ty::Sum(..) | Ty::Product(..)));
        let xt = match want {
            Some(t) => {
                eff = eff.union(&self.check(*x, t)?);
                t
            }
            None => {
                let (t, xe) = self.synth(*x)?;
                eff = eff.union(&xe);
                let t = self.arena.resolve(t);
                self.sum_head(t).unwrap_or(t)
            }
        };
        let t = match self.arena.get(xt).clone() {
            Ty::Sum(ps, _) => Ty::Sum(ps, at),
            Ty::Product(ps, _) => Ty::Product(ps, at),
            _ => {
                return Err(FxError::at(
                    self.arena.span_of(*x),
                    format!("a sum or a product is expected here, and this is a {}", self.show_ty(xt)),
                ))
            }
        };
        eff.0.insert(Atom::Alloc(g));
        let t = self.arena.ty(t);
        let eff = self.mask(e, &eff, t);
        Ok((t, eff))
    }

    /// A pair `x`, `(cons a d)`, that `placing-in` would make in place `p`
    /// (`BlobletOp::Placed`, `PlacedField`): typed as `cons` is, and made
    /// in `p` where its region is `p`'s, `p` or `(acyclic p)`, as `(rcons p
    /// a d)` would be; or, where nothing said (synthesised, at the heap's
    /// `acyclic`, as `cons` defaults), at `(acyclic p)`, as a sum `placing-in`
    /// makes is. Else in the heap, as its type says (`Datum::InHeap`), as is
    /// a call of anything but the standard `cons`: the heap outlives every
    /// place, so either is sound.
    #[allow(clippy::too_many_arguments)]
    fn synth_placed_pair(&mut self, e: ExpId, p: ExpId, pt: TyId, mut eff: Effect, x: ExpId, fun: ExpId, expected: Option<TyId>) -> R<(TyId, Effect)> {
        let Ty::Place(g) = self.arena.get(pt).clone() else {
            return Err(FxError::at(self.arena.span_of(p), format!("a place is expected here, and this is a {}", self.show_ty(pt))));
        };
        let cons = self.standard_ref(fun).is_some_and(|s| self.interner.name(s) == "cons");
        let t = match expected {
            Some(w) => {
                self.checked_call = None;
                eff = eff.union(&self.check(x, w)?);
                self.checked_call.filter(|(c, _)| *c == x).map(|(_, t)| t)
            }
            None => {
                let (t, xe) = self.synth(x)?;
                eff = eff.union(&xe);
                Some(t)
            }
        };
        let at = |r: Region| matches!((g, r), (Region::Var(v), Region::Var(w) | Region::Frozen(Some(w), _)) if v == w);
        let made = match (cons, g, t.map(|t| (t, self.arena.get(self.arena.resolve(t)).clone()))) {
            (true, _, Some((t, Ty::Pair(_, _, r, _) | Ty::NList { region: r, .. }))) if at(r) => Some((t, r)),
            (true, Region::Var(v), Some((_, Ty::Pair(a, d, Region::Frozen(None, f), n)))) if expected.is_none() => {
                let r = Region::Frozen(Some(v), f);
                Some((self.arena.ty(Ty::Pair(a, d, r, n)), r))
            }
            _ => None,
        };
        let Some((t, r)) = made else {
            self.facts.datum.insert(e, Datum::InHeap);
            let t = t.or(expected).expect("checked against it");
            let eff = self.mask(e, &eff, t);
            return Ok((t, eff));
        };
        // As `rcons` instantiated: the place, then `cons`'s region and types.
        if self.record_types
            && let Some([_, a, d]) = self.facts.insts.get(&x).map(|ds| &ds[..])
        {
            let inst = vec![D::Region(g), D::Region(r), a.clone(), d.clone()];
            self.facts.insts.insert(e, inst);
        }
        eff.0.insert(Atom::Alloc(g));
        let eff = self.mask(e, &eff, t);
        Ok((t, eff))
    }

    /// The bloblet forms. `expected`, when checking, supplies a new
    /// bloblet's region and field types.
    pub(crate) fn synth_bloblet(
        &mut self,
        e: ExpId,
        op: BlobletOp,
        args: &[ExpId],
        expected: Option<TyId>,
    ) -> R<(TyId, Effect)> {
        let span = self.arena.span_of(e);
        let int = self.int;
        if matches!(op, BlobletOp::Make | BlobletOp::RMake) {
            // `rmake-bloblet`'s region is its first operand's; `make-bloblet`'s
            // the type it is checked against, or a fresh one.
            let (given, mut eff, args) = if op == BlobletOp::RMake {
                let (r, rest) = args.split_first().expect("parsed");
                let (rt, re) = self.synth(*r)?;
                let Ty::Place(g) = self.arena.get(rt).clone() else {
                    return Err(FxError::at(span, format!("a region is expected here, and this is a {}", self.show_ty(rt))));
                };
                (Some(g), re, rest)
            } else {
                (None, Effect::pure(), args)
            };
            let (bytes, fields) = args.split_first().expect("parsed");
            eff = eff.union(&self.check(*bytes, int)?);
            let want = expected.and_then(|t| match self.arena.get(t).clone() {
                Ty::Bloblet { fields: fs, region }
                    if !region.is_frozen() && fs.len() == fields.len() && given.is_none_or(|g| g == region) =>
                {
                    Some((fs, region))
                }
                _ => None,
            });
            let (tys, region) = match want {
                Some((fs, region)) => {
                    for (f, t) in fields.iter().zip(&fs) {
                        eff = eff.union(&self.check(*f, *t)?);
                    }
                    (fs, region)
                }
                None => {
                    let mut tys = Vec::new();
                    for f in fields {
                        let (t, fe) = self.synth(*f)?;
                        eff = eff.union(&fe);
                        tys.push(t);
                    }
                    (tys, given.unwrap_or_else(|| self.fresh_region_named("bloblet")))
                }
            };
            eff.0.insert(Atom::Alloc(region));
            let t = self.arena.ty(Ty::Bloblet { fields: tys, region });
            self.no_knot(t, span)?;
            let eff = self.mask(e, &eff, t);
            return Ok((t, eff));
        }
        if matches!(op, BlobletOp::Placed | BlobletOp::PlacedField) {
            return self.synth_placed(e, args, expected, op == BlobletOp::PlacedField);
        }
        if matches!(
            op,
            BlobletOp::RefAt
                | BlobletOp::RefAdd
                | BlobletOp::RefOwner
                | BlobletOp::RefOffset
                | BlobletOp::RefGet
                | BlobletOp::RefSet
                | BlobletOp::RefIndex
                | BlobletOp::RefLength
                | BlobletOp::RefVariant
        ) {
            return self.synth_blobref(e, op, args, expected);
        }
        let (b, rest) = args.split_first().expect("parsed");
        let (bt, mut eff) = self.synth(*b)?;
        let Ty::Bloblet { fields, region } = self.arena.get(bt).clone() else {
            return Err(FxError::at(self.arena.span_of(*b), format!("a bloblet is expected here, and this is a {}", self.show_ty(bt))));
        };
        // Frozen where its region is `(const r)`, the part of `r` that is
        // (TODO.md §367): reading it is `(read (const r))`, pure in the heap.
        let frozen = region.is_frozen();
        let field = |c: &Self, i: usize| -> R<TyId> {
            fields.get(i).copied().ok_or_else(|| {
                FxError::at(span, format!("a {} has no field {i}: its fields are 0 to {}", c.show_ty(bt), fields.len() as i64 - 1))
            })
        };
        let t = match op {
            BlobletOp::Make | BlobletOp::RMake | BlobletOp::Placed | BlobletOp::PlacedField => unreachable!(),
            BlobletOp::RefAt
            | BlobletOp::RefAdd
            | BlobletOp::RefOwner
            | BlobletOp::RefOffset
            | BlobletOp::RefGet
            | BlobletOp::RefSet
            | BlobletOp::RefIndex
                | BlobletOp::RefLength
            | BlobletOp::RefVariant => unreachable!("synth_blobref"),
            BlobletOp::Ref(i) => {
                let t = field(self, i)?;
                eff.0.insert(Atom::Read(region));
                t
            }
            BlobletOp::Set(i) => {
                let t = field(self, i)?;
                if frozen {
                    return Err(FxError::at(span, format!("a {} cannot be changed: its fields are frozen", self.show_ty(bt))));
                }
                eff = eff.union(&self.check(rest[0], t)?);
                eff.0.insert(Atom::Write(region));
                self.unit
            }
            // Into the part of its region that is frozen; a frozen one is as
            // it was.
            BlobletOp::Freeze => match region {
                Region::Frozen(..) => bt,
                Region::Var(v) => {
                    eff.0.insert(Atom::Write(region));
                    self.arena.ty(Ty::Bloblet { fields: fields.clone(), region: Region::Frozen(Some(v), false) })
                }
                _ => {
                    eff.0.insert(Atom::Write(region));
                    self.arena.ty(Ty::Bloblet { fields: fields.clone(), region: Region::Frozen(None, false) })
                }
            },
            // A frozen bloblet is frozen whole, its bytes with its fields.
            BlobletOp::Byte => {
                eff = eff.union(&self.check(rest[0], int)?);
                eff.0.insert(Atom::Read(region));
                int
            }
            BlobletOp::SetByte => {
                if frozen {
                    return Err(FxError::at(span, format!("a {} cannot be changed: its bytes are frozen", self.show_ty(bt))));
                }
                eff = eff.union(&self.check(rest[0], int)?);
                eff = eff.union(&self.check(rest[1], int)?);
                eff.0.insert(Atom::Write(region));
                self.unit
            }
            // The suffix's length never changes.
            BlobletOp::Bytes => int,
        };
        let eff = self.mask(e, &eff, t);
        Ok((t, eff))
    }

    /// The `blobref` forms (`TODO.md` §77). A new one's flat is the type it
    /// is checked against's; reading or writing one is of its owner's
    /// region, and gives or takes a value of its scalar's type, whose
    /// layout the compilers are told (`Facts::datum`).
    fn synth_blobref(&mut self, e: ExpId, op: BlobletOp, args: &[ExpId], expected: Option<TyId>) -> R<(TyId, Effect)> {
        let span = self.arena.span_of(e);
        let (x, rest) = args.split_first().expect("parsed");
        let (xt, mut eff) = self.synth(*x)?;
        // The flat the type checked against says.
        let wanted = expected.and_then(|t| self.blobref_parts(t)).map(|(_, f)| f);
        // A variant named by a literal.
        let label = match (op, rest.first().map(|r| self.arena.exp_at(*r))) {
            (BlobletOp::RefVariant, Some(Exp::Symbol(l))) => Some((*l, false)),
            (BlobletOp::RefVariant, Some(Exp::Int(n))) => Some((self.interner.intern(&n.to_string()), true)),
            _ => None,
        };
        let rule = self.blobref_rule(op, xt, wanted, label).map_err(|(blame, why)| {
            let at = match blame {
                Blame::Op => span,
                Blame::First => self.arena.span_of(*x),
                Blame::Second => self.arena.span_of(rest[0]),
            };
            FxError::at(at, why)
        })?;
        for (r, t) in rest.iter().zip(&rule.rest) {
            eff = eff.union(&self.check(*r, *t)?);
        }
        eff.0.extend(rule.effect);
        if let Some(d) = rule.datum {
            self.facts.datum.insert(e, d);
        }
        // An index shown within the length by the facts in scope: a
        // natural `i` with `n - (i + 1) >= 0`, `n` a literal or a named
        // length, never `finite`, which is no one array's.
        if op == BlobletOp::RefIndex
            && let Some((_, f)) = self.blobref_parts(xt)
            && let Some((_, n)) = self.flat_array_parts(f)
            && let Some(i) = self.nat_size(rest[0])
            && !matches!(n, Size::Finite)
            && self.size_nonneg(&n.add_scaled(&i.plus(1), -1))
        {
            self.facts.in_bounds.insert(e);
        }
        let eff = self.mask(e, &eff, rule.result);
        Ok((rule.result, eff))
    }

    /// The `blobref` forms' typing rule (`TODO.md` §77), of types alone, as
    /// the checker and the typed cells' verifier (`typed_cells`) both use
    /// it: operation `op` on a first operand of type `xt`, a new blobref's
    /// flat `wanted` (said by the type it is checked against), a variant's
    /// `label` (and whether it is a number). A new one's flat must leave
    /// no length to be named; reading or writing one is of its owner's
    /// region, and gives or takes a value of its scalar's type, whose
    /// layout the compilers are told (`Datum`); an array's length and
    /// element's size are told them likewise, the index checked at run
    /// time. A length not a literal runs to the end of the suffix
    /// (`FLAT_TO_THE_END`).
    pub(crate) fn blobref_rule(&mut self, op: BlobletOp, xt: TyId, wanted: Option<TyId>, label: Option<(Sym, bool)>) -> Result<BlobrefRule, (Blame, String)> {
        let int = self.int;
        let wanted = || -> Result<TyId, (Blame, String)> {
            wanted.ok_or_else(|| (Blame::Op, "which flat a new `blobref` points to is said by the type it is checked against: `(the (blobref B F) …)`".to_string()))
        };
        let rule = |rest: Vec<TyId>, result: TyId, effect: Vec<Atom>, datum: Option<Datum>| Ok(BlobrefRule { rest, result, effect, datum });
        // A new one: the bytes its flat takes, told the compilers, lie in
        // the suffix from where it points, checked at run time
        // (`%fx26-suffix-fits`), so that what its type says of the flat, an
        // array's length above all, holds of the suffix.
        let fresh = |c: &mut Self, b: TyId| -> Result<BlobrefRule, (Blame, String)> {
            let f = wanted()?;
            c.unsized_new(f).map_err(|why| (Blame::Op, why))?;
            let Some(size) = c.flat_least_size(f) else {
                return Err((Blame::Op, format!("the layout of a {} is not known", c.show_ty(f))));
            };
            let t = c.blobref_of(b, f);
            rule(vec![int], t, Vec::new(), Some(Datum::Fits(size)))
        };
        if op == BlobletOp::RefAt {
            if !matches!(self.arena.get(self.arena.resolve(xt)), Ty::Bloblet { .. }) {
                return Err((Blame::First, format!("a bloblet is expected here, and this is a {}", self.show_ty(xt))));
            }
            return fresh(self, xt);
        }
        let Some((b, f)) = self.blobref_parts(xt) else {
            return Err((Blame::First, format!("a blobref is expected here, and this is a {}", self.show_ty(xt))));
        };
        let array = |c: &Self| -> Result<(TyId, Size, usize, i64), (Blame, String)> {
            let Some((g, n)) = c.flat_array_parts(f) else {
                return Err((Blame::First, format!("a blobref to a flat array is expected here, and this is a {}", c.show_ty(xt))));
            };
            let Some((size, _)) = c.flat_layout(g) else {
                return Err((Blame::Op, format!("the layout of a {} is not known", c.show_ty(g))));
            };
            let k = match n {
                Size::Lin { k, ref terms } if terms.is_empty() => k,
                _ => fixpt_heap::layout::FLAT_TO_THE_END,
            };
            Ok((g, n, size, k))
        };
        match op {
            BlobletOp::RefAdd => fresh(self, b),
            BlobletOp::RefOwner => rule(Vec::new(), b, Vec::new(), None),
            BlobletOp::RefOffset => rule(Vec::new(), int, Vec::new(), None),
            BlobletOp::RefIndex => {
                let (g, _, size, n) = array(self)?;
                let t = self.blobref_of(b, g);
                rule(vec![int], t, Vec::new(), Some(Datum::Array { n, size }))
            }
            // A flat array's length, a `(nat n)` of its length `n`.
            BlobletOp::RefLength => {
                let (_, n, size, k) = array(self)?;
                let t = self.arena.ty(Ty::Nat(n));
                rule(Vec::new(), t, Vec::new(), Some(Datum::Array { n: k, size }))
            }
            // A flat sum made a variant, named by a literal: its layout's
            // code told the compilers (`Checker::flat_sum_layout`).
            BlobletOp::RefVariant => {
                let Some((code, _, _, variants)) = self.flat_sum_layout(f) else {
                    return Err((Blame::First, format!("a blobref to a flat sum is expected here, and this is a {}", self.show_ty(xt))));
                };
                let Some(label) = label.filter(|(_, numeric)| *numeric == (code & 8 != 0)).map(|(l, _)| l) else {
                    return Err((Blame::Second, "a variant is named by a literal: `'label`, or a number where the sum has a key".to_string()));
                };
                let Some(&(_, g)) = variants.iter().find(|(l, _)| *l == label) else {
                    return Err((Blame::Second, format!("a {} has no variant `{}`", self.show_ty(f), self.interner.name(label))));
                };
                let region = self.owner_region(xt, b)?;
                let t = self.blobref_of(b, g);
                rule(Vec::new(), t, vec![Atom::Read(region), Atom::Write(region)], Some(Datum::Layout(code as usize)))
            }
            BlobletOp::RefGet | BlobletOp::RefSet => {
                // A scalar, whose bytes are read as the type of its name, of
                // the owner's region.
                let code = match self.arena.get(self.arena.resolve(f)) {
                    Ty::Base(s) => flat_code(self.interner.name(*s)),
                    _ => None,
                };
                let Some(code) = code else {
                    return Err((Blame::Op, format!("only a scalar's bytes are read or written, and this points to a {}", self.show_ty(f))));
                };
                let region = self.owner_region(xt, b)?;
                let datum = Some(Datum::Layout(code as usize));
                match op {
                    BlobletOp::RefGet => rule(Vec::new(), f, vec![Atom::Read(region)], datum),
                    _ => rule(vec![f], self.unit, vec![Atom::Write(region)], datum),
                }
            }
            _ => unreachable!("a blobref form"),
        }
    }

    /// The region of blobref type `xt`'s owner, `b`.
    fn owner_region(&self, xt: TyId, b: TyId) -> Result<Region, (Blame, String)> {
        let Ty::Bloblet { region, .. } = self.arena.get(self.arena.resolve(b)).clone() else {
            return Err((Blame::Op, format!("the region of a {}'s owner is not known", self.show_ty(xt))));
        };
        Ok(region)
    }

    /// `Ok` unless flat `f`, a new blobref's, runs to the end of the suffix
    /// with a length other than `finite` (`TODO.md` §77): a length is named
    /// where the blobref is bound, one for each, so that what is learned of
    /// it is of that blobref's array; a new one could claim another's.
    pub(crate) fn unsized_new(&self, f: TyId) -> Result<(), String> {
        match self.unsized_length(f) {
            Some(Size::Finite) | None => Ok(()),
            Some(_) => Err(format!(
                "a new blobref's array of a length not literal is of length `finite`, not a {}: the length is named where the blobref is bound",
                self.show_ty(f)
            )),
        }
    }

    /// `(blobref b f)`'s owner and flat, if `t` is one.
    pub(crate) fn blobref_parts(&self, t: TyId) -> Option<(TyId, TyId)> {
        match self.arena.get(self.arena.resolve(t)) {
            Ty::Named { which: BLOBREF_INDEX, args } => match &args[..] {
                [D::Type(b), D::Type(f)] => Some((*b, *f)),
                _ => None,
            },
            _ => None,
        }
    }

    pub(crate) fn blobref_of(&mut self, b: TyId, f: TyId) -> TyId {
        self.arena.ty(Ty::Named { which: BLOBREF_INDEX, args: vec![D::Type(b), D::Type(f)] })
    }

    fn synth_prompt(&mut self, e: ExpId, tag: ExpId, body: ExpId, handler: ExpId) -> R<(TyId, Effect)> {
        let (tt, te) = self.synth(tag)?;
        // A `prompt-tag`'s bound on what the body does; an escape-only
        // tag's, none (`ESCAPE_TAG`).
        let (answer, payload, bound, region) = match self.arena.get(tt).clone() {
            Ty::PromptTag { answer, payload, effect, region } => (answer, payload, Some(effect), region),
            Ty::Named { which: ESCAPE_TAG_INDEX, args } => match &args[..] {
                [D::Type(a), D::Type(h), D::Region(r)] => (*a, *h, None, *r),
                _ => unreachable!("an escape tag's three descriptions"),
            },
            _ => {
                return Err(FxError::at(
                    self.arena.span_of(tag),
                    format!("a prompt needs a prompt tag, not a {}", self.show_ty(tt)),
                ));
            }
        };
        // Checked against the answer type, so that what the body needs to
        // know — an operator's binders, a `nil` — it is told.
        let be = self.check(body, answer).map_err(|err| match expected_and_found(&err.message) {
            Some((want, got, delta)) if err.span == self.arena.span_of(body) => {
                err.reworded(err.span, format!("the tag's prompts deliver a {want}, and this body is a {got}{delta}"))
            }
            _ => err,
        })?;
        let own = Effect([Atom::Goto(region), Atom::Comefrom(region)].into_iter().collect());
        let beyond = match &bound {
            Some(bound) => Effect(be.0.iter().copied().filter(|a| !self.effect_le(&Effect::atom(*a), bound) && !own.contains(*a)).collect()),
            None => Effect::pure(),
        };
        if let (Some(bound), false) = (&bound, beyond.is_pure()) {
            return Err(FxError::at(
                self.arena.span_of(body),
                format!(
                    "the tag allows its delimited computations {}, and this body also has {}",
                    self.show_effect(bound),
                    self.show_effect(&beyond)
                ),
            ));
        }
        // A handler written as a `lambda` is told what it takes and gives.
        let (ht, he) = if matches!(self.arena.exp_at(handler), Exp::Lambda { params, .. } if params.len() == 1) {
            let Exp::Lambda { body: hbody, .. } = self.arena.exp_at(handler).clone() else { unreachable!() };
            self.synth_lambda_as(handler, Some(&[payload]), Some(answer), None).map_err(|err| match expected_and_found(&err.message) {
                Some((_, got, delta)) if err.span == self.arena.span_of(hbody) => err.reworded(
                    err.span,
                    format!("the handler must take a {} to a {}, and this gives a {got}{delta}", self.show_ty(payload), self.show_ty(answer)),
                ),
                _ => err,
            })?
        } else {
            self.synth(handler)?
        };
        let Some((latent, params, result)) = self.arena.get(ht).as_subr() else {
            return Err(FxError::at(self.arena.span_of(handler), format!("a handler is a subroutine, not a {}", self.show_ty(ht))));
        };
        if params.len() != 1 || !self.subtype(payload, params[0]) || !self.subtype(result, answer) {
            return Err(FxError::at(
                self.arena.span_of(handler),
                format!("the handler must take a {} to a {}; it is a {}", self.show_ty(payload), self.show_ty(answer), self.show_ty(ht)),
            ));
        }
        let delimited = if self.reaches_only(body, tag, region) {
            Effect(be.0.iter().copied().filter(|a| !own.contains(*a)).collect())
        } else {
            be
        };
        let eff = te.union(&he).union(&latent).union(&delimited);
        Ok((answer, self.mask(e, &eff, answer)))
    }

    /// Whether the only way `body` can name anything in region `r` is the
    /// variable `tag` (if `tag` is one).
    fn reaches_only(&self, body: ExpId, tag: ExpId, r: Region) -> bool {
        let tag_var = match self.arena.exp_at(tag) {
            Exp::Var(s) => Some(*s),
            _ => None,
        };
        self.free_vars(body).into_iter().filter(|v| Some(*v) != tag_var).all(|v| {
            let Some(t) = self.lookup(v) else { return true };
            let mut rs = HashSet::default();
            self.regions_in(t, &mut rs);
            !rs.contains(&r)
        })
    }
}

/// What a recursive binding that is not a lambda is told.
pub fn letrec_not_lambda(name: &str) -> String {
    format!("`{name}` is bound recursively, so it must be a lambda: nothing may run before every binding exists")
}

/// A message "a W is expected here, and this is a G", its second line (an
/// effect's delta, [`Checker::effect_delta`]) apart: W, G, and that line
/// with its newline, or "".
pub(crate) fn expected_and_found(message: &str) -> Option<(&str, &str, &str)> {
    let (first, delta) = match message.find('\n') {
        Some(i) => (&message[..i], &message[i..]),
        None => (message, ""),
    };
    let (want, got) = first.strip_prefix("a ")?.split_once(" is expected here, and this is a ")?;
    Some((want, got, delta))
}

/// What a `letrena` or `letreap` whose value would outlive its region is
/// told.
pub fn region_escapes(form: &str, r: &str, t: &str) -> String {
    format!("the value of `{form} {r}` would outlive its region: its type is {t}")
}

/// Whether error `m` is about `spin`: its effect beyond what is expected, if
/// it says one, names it; else the message does. (Types that say `spin` are
/// not what it is about.)
fn about_spin(m: &str) -> bool {
    match m.find(BEYOND) {
        Some(i) => m[i..].lines().next().unwrap_or("").contains("spin"),
        None => m.contains("spin"),
    }
}

/// How an error says what effect is beyond what is expected.
const BEYOND: &str = "beyond what is expected, it has ";

/// What a message adds where control is beyond what is expected (Heist's,
/// `TODO.md` §211): why a `prompt` may not have taken it away.
/// What a refusal to take a product with names apart by position adds.
pub const NOT_POSITIONAL: &str = ": only a product labelled 1, 2, …, a `tupleof`, is taken apart by position; bind it to one name and `extract` its fields";

pub const UNDELIMITED: &str = "a `prompt` masks the control on its tag's region only where no free variable of its body names that region but the tag (a continuation resumed under it does); a `letregion` that makes the region masks it";

/// What one whose body may capture a continuation is told.
pub fn region_captured(form: &str, r: &str, eff: &str) -> String {
    format!("a continuation captured in `{form} {r}` could outlive its region: its effect is {eff}")
}

/// What one subtype question remembers: the pairs assumed (FX-87's trail),
/// each with the binder environment it was asked under, and the names given
/// to pairs of `poly` binders.
/// How many times one subtype question may split a type at a field
/// (`Checker::split_below`; `logical-types.md` §8.8, question 17).
const SPLIT_BUDGET: usize = 64;

#[derive(Clone, Default)]
struct SubState {
    trail: crate::ast::IdSet<(TyId, TyId, BinderEnv)>,
    labels: HashMap<(TyId, TyId, usize), DVar>,
    /// For a pair of module types met before, the wanted one's
    /// descriptions and values with its abstract types the given one's
    /// transparent ones: made once, so that a recursive type meets the same
    /// pair again, which the trail catches.
    modules: HashMap<(TyId, TyId), ModuleParts>,
    /// What a place that can be written holds compared covariantly, as a
    /// frozen pair's is (`Checker::loosened`), and the first such place
    /// whose contents only that lets fit. Put back with the rest where a
    /// comparison that failed is, so that it is of the derivation found.
    covariant: bool,
    loosened: Option<Loosened>,
}

/// A place that can be written whose contents fit only covariantly: a
/// pair's head or tail, a reference's, an i-cell's or an array's contents,
/// at its region; what it holds and what is expected there.
#[derive(Clone, Copy)]
pub(crate) struct Loosened {
    kind: &'static str,
    part: &'static str,
    region: Region,
    got: TyId,
    want: TyId,
}

type ModuleParts = (Vec<(Sym, TyId)>, Vec<(Sym, TyId)>);
/// A dependent procedure's parameter's type, `(select (with $k m …) t)`
/// (`Ty::ParamSel`): the parameter, the path of its members, and the type.
pub(crate) type ParamKey = (usize, Vec<Sym>, Sym);
type ModuleView<'a> = (&'a [(Sym, DVar)], &'a [(Sym, TyId)], &'a [(Sym, TyId)]);

/// For each side of a subtype question, the `poly` binders in scope, each
/// mapped to the name its pair of binders was given.
#[derive(Clone, Default, PartialEq, Eq, Hash)]
struct BinderEnv {
    a: std::collections::BTreeMap<DVar, DVar>,
    b: std::collections::BTreeMap<DVar, DVar>,
    /// Each pair of effect binders' bound, by the name the pair was given:
    /// the expected side's, assumed while comparing their bodies.
    bounds: std::collections::BTreeMap<DVar, Effect>,
}

impl BinderEnv {
    fn is_empty(&self) -> bool {
        self.a.is_empty() && self.b.is_empty()
    }
    /// The same environment, for the question asked the other way round.
    fn flip(&self) -> BinderEnv {
        BinderEnv { a: self.b.clone(), b: self.a.clone(), bounds: self.bounds.clone() }
    }
    fn var(&self, side: &std::collections::BTreeMap<DVar, DVar>, v: DVar) -> DVar {
        side.get(&v).copied().unwrap_or(v)
    }
    fn region(&self, side: &std::collections::BTreeMap<DVar, DVar>, r: Region) -> Region {
        match r {
            Region::Var(v) => Region::Var(self.var(side, v)),
            Region::Frozen(Some(p), f) => Region::Frozen(Some(self.var(side, p)), f),
            c => c,
        }
    }
    fn effect(&self, side: &std::collections::BTreeMap<DVar, DVar>, e: &Effect, apps: &crate::ast::EffectApps) -> Effect {
        if side.is_empty() {
            return e.clone();
        }
        let r = |x: Region| self.region(side, x);
        Effect(
            e.0.iter()
                .map(|a| match *a {
                    Atom::Var(v) => Atom::Var(self.var(side, v)),
                    Atom::Read(x) => Atom::Read(r(x)),
                    Atom::Write(x) => Atom::Write(r(x)),
                    Atom::Alloc(x) => Atom::Alloc(r(x)),
                    Atom::Goto(x) => Atom::Goto(r(x)),
                    Atom::Comefrom(x) => Atom::Comefrom(r(x)),
                    Atom::Await(x) => Atom::Await(r(x)),
                    Atom::Init(x) => Atom::Init(r(x)),
                    Atom::Send(x) => Atom::Send(r(x)),
                    Atom::Receive(x) => Atom::Receive(r(x)),
                    Atom::Nondet => Atom::Nondet,
                    Atom::Stage => Atom::Stage,
                    Atom::Gensym => Atom::Gensym,
                    Atom::Flush => Atom::Flush,
                    Atom::Spin => Atom::Spin,
                    Atom::Io(k) => Atom::Io(k),
                    // Its variable, and what it was given, as named here.
                    Atom::App(n) => {
                        let (head, args) = apps.parts(n);
                        let args = args
                            .into_iter()
                            .map(|x| match x {
                                EArg::Region(x) => EArg::Region(r(x)),
                                EArg::Effect(e) => EArg::Effect(self.effect(side, &e, apps)),
                                EArg::Conv(Conv::Var(v)) => EArg::Conv(Conv::Var(self.var(side, v))),
                                x => x,
                            })
                            .collect();
                        apps.atom(self.var(side, head), args)
                    }
                })
                .collect(),
        )
    }
}

/// What a `stage`'s code is checked against (`Facts::staged`), as the
/// checker that runs then reads it: the names, as printed, of the
/// variables whose evidence it is given, in order (`docs/research/eval.md`,
/// "Evidence"), and its rep. A `reify-…`'s is of what it makes evidence of,
/// `fresh` for a region a variable names, of no evidence: one of its own.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Staged {
    pub fresh: bool,
    pub evidence: Vec<String>,
    /// And what the code is checked as, or what a `reify-…` makes evidence
    /// of, as a rep in its binary form (`docs/research/heap-types.md`,
    /// step 3), if a rep takes it.
    pub rep: Option<Vec<u8>>,
}

/// Value variables in scope, innermost last: read as a slice, each name's
/// positions kept beside it, so that a name's innermost binding is found
/// without a scan of them all (`TODO.md` §43; every lookup of a global
/// walked every binding). Changed only by these methods, which keep both.
#[derive(Clone, Debug, Default)]
pub struct Bindings {
    list: Vec<(Sym, TyId)>,
    at: HashMap<Sym, Vec<usize>>,
}

impl Bindings {
    pub fn push(&mut self, b: (Sym, TyId)) {
        self.at.entry(b.0).or_default().push(self.list.len());
        self.list.push(b);
    }
    pub fn extend(&mut self, bs: impl IntoIterator<Item = (Sym, TyId)>) {
        for b in bs {
            self.push(b);
        }
    }
    pub fn extend_from_slice(&mut self, bs: &[(Sym, TyId)]) {
        self.extend(bs.iter().copied());
    }
    pub fn truncate(&mut self, n: usize) {
        while self.list.len() > n {
            let (s, _) = self.list.pop().expect("longer than n");
            if let std::collections::hash_map::Entry::Occupied(mut e) = self.at.entry(s) {
                e.get_mut().pop();
                if e.get().is_empty() {
                    e.remove();
                }
            }
        }
    }
    /// Binding `i`'s type now `t`.
    pub fn set_ty(&mut self, i: usize, t: TyId) {
        self.list[i].1 = t;
    }
    /// Where `s` is bound, innermost first.
    pub fn positions(&self, s: Sym) -> impl Iterator<Item = usize> + '_ {
        self.at.get(&s).into_iter().flat_map(|v| v.iter().rev().copied())
    }
    /// Where `s`'s innermost binding is.
    pub fn rpos(&self, s: Sym) -> Option<usize> {
        self.at.get(&s).and_then(|v| v.last().copied())
    }
    /// Each name bound, once, by where its innermost binding is,
    /// innermost first.
    pub fn names(&self) -> Vec<Sym> {
        let mut at: Vec<(usize, Sym)> = self.at.iter().filter_map(|(s, v)| Some((*v.last()?, *s))).collect();
        at.sort_unstable_by(|a, b| b.0.cmp(&a.0));
        at.into_iter().map(|(_, s)| s).collect()
    }
}

impl std::ops::Deref for Bindings {
    type Target = [(Sym, TyId)];
    fn deref(&self) -> &[(Sym, TyId)] {
        &self.list
    }
}

/// The strongly connected components of the graph `refs` (each node's
/// successors), each sorted, callees first: Tarjan's, from each node in
/// order, its successors in order. As the checker written in FX-26's
/// `k-components`.
pub(crate) fn components(refs: &[Vec<usize>]) -> Vec<Vec<usize>> {
    struct Walk<'a> {
        refs: &'a [Vec<usize>],
        index: Vec<Option<usize>>,
        low: Vec<usize>,
        on: Vec<bool>,
        stack: Vec<usize>,
        next: usize,
        out: Vec<Vec<usize>>,
    }
    fn go(w: &mut Walk, v: usize) {
        w.index[v] = Some(w.next);
        w.low[v] = w.next;
        w.next += 1;
        w.stack.push(v);
        w.on[v] = true;
        for k in 0..w.refs[v].len() {
            let u = w.refs[v][k];
            match w.index[u] {
                None => {
                    go(w, u);
                    w.low[v] = w.low[v].min(w.low[u]);
                }
                Some(iu) if w.on[u] => w.low[v] = w.low[v].min(iu),
                Some(_) => {}
            }
        }
        if w.index[v] == Some(w.low[v]) {
            let mut comp = Vec::new();
            while let Some(u) = w.stack.pop() {
                w.on[u] = false;
                comp.push(u);
                if u == v {
                    break;
                }
            }
            comp.sort_unstable();
            w.out.push(comp);
        }
    }
    let n = refs.len();
    let mut w = Walk { refs, index: vec![None; n], low: vec![0; n], on: vec![false; n], stack: Vec::new(), next: 0, out: Vec::new() };
    for v in 0..n {
        if w.index[v].is_none() {
            go(&mut w, v);
        }
    }
    w.out
}

/// Whether generative types `g` and `h` are a whole buffer's and its
/// view's, either way round (`VIEWS`).
pub(crate) fn views_related(g: u32, h: u32) -> bool {
    VIEWS.contains(&(g, h)) || VIEWS.contains(&(h, g))
}
