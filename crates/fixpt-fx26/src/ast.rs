//! Descriptions and expressions.
//!
//! **Descriptions** are FX's word for what an expression is *described by* —
//! regions, effects and types, one kind each (`K ::= region | effect | type`).
//! They live in an arena so that a recursive type from `dletrec` can be a
//! cycle of ids, as FX-87's circular types were cycles of conses.
//!
//! **Effects** are kept in normal form: a set of atoms. `pure` is the empty
//! set and `maxeff` is union, so `(maxeff e (maxeff e pure))` and `e` are the
//! same value — the normalisation PLDI '89 relies on when it says the latent
//! effect of `twice`'s inner lambda is `e` (p. 3).

use fixpt_read::{Span, Sym};
use std::collections::BTreeSet;

#[derive(Copy, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Kind {
    Region,
    /// A place, where data is allocated; every place is also a region
    /// (`docs/research/places-and-regions.md`).
    Place,
    Effect,
    Type,
    /// A type whose values are data: structural, immutable, not generative,
    /// holding no procedure; what may be read, printed, checked for cycles
    /// and sent (`docs/research/generative-types.md`, §3). Every data type
    /// is a type.
    Data,
    /// A type whose values may be sent to another process: transmissible
    /// (`docs/fx26.md`, "What a process may hold"), so that a server may be
    /// polymorphic in its messages. Every sendable type is a type; data in
    /// the heap is sendable.
    Sendable,
    /// A layout of raw bytes in a bloblet's suffix (`TODO.md` §77): `f64`,
    /// `f32`, `i32`, `u32`, `i64`, `u64`, or a variable of this kind. Not a
    /// type: a flat thing is no value, and is reached through a `blobref`;
    /// only a scalar's bytes are read out, as the type of its name.
    Flat,
    /// A list's length (`docs/research/sizes.md`): a natural, or `finite`.
    Size,
    /// How a procedure is called (`docs/research/native-conventions.md`).
    Conv,
    /// `(=> (k1 … kn) k)`: a description function, from descriptions of the
    /// kinds `k1 … kn` to one of kind `k` (`docs/research/higher-kinds.md`;
    /// FX-91's `(->> k1 … kn)`, whose result is always `type`). The number
    /// is its place in the arena's table of arrow kinds, interned, so that
    /// two arrow kinds are equal exactly when their numbers are.
    Arrow(u32),
}

/// How a procedure is called: a cellular closure, run by an inner
/// interpreter; native code, run by being called; either of FX-26's own,
/// which a call finds out from the value (`fx`); native code of another
/// state, its heap's next word and limit in registers (`Held`, a name
/// `define-convention` binds to `native-x86_64-held.conv`: `TODO.md` §352,
/// `docs/research/convention-states.md`); or a variable of kind `conv`
/// (`docs/research/native-conventions.md`), which ranges over the
/// program's own state only.
#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
pub enum Conv {
    Cellular,
    Native,
    Fx,
    Held,
    Var(DVar),
}

impl Conv {
    /// Whether a procedure called in `self` may be used as one called in
    /// `want`: the same convention, or any of FX-26's own as `fx`. Not
    /// one of another state: nothing at run time says a closure's state,
    /// so it meets `fx` only through an adapter (`convention-states.md`,
    /// Q8).
    pub fn fits(self, want: Conv) -> bool {
        self == want || (want == Conv::Fx && !matches!(self, Conv::Var(_) | Conv::Held))
    }
}

impl Kind {
    /// Whether a description of kind `self` may stand where one of kind
    /// `want` is expected: the same kind, or a place for a region.
    pub fn fits(self, want: Kind) -> bool {
        self == want
            || (self == Kind::Place && want == Kind::Region)
            || (matches!(self, Kind::Data | Kind::Sendable) && want == Kind::Type)
    }
}

/// A description variable, bound by `poly`, `plambda` or a projection's
/// substitution. Identity is the number; the name is for printing.
#[derive(Copy, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct DVar(pub u32);

#[derive(Copy, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Region {
    /// `@name`.
    Const(Sym),
    Var(DVar),
    /// `(const p)`: the region of data frozen into place `p` (`const`,
    /// `None`, for the heap), which nothing may write; what a `letfreeze`
    /// gives its region's data as it ends. Reading it, and making data at
    /// it, are pure; it won't outlive `p` (`docs/research/places-and-regions.md`).
    /// `(finite p)`, when the flag is set: frozen data that was never
    /// written, only built, and so is finite: no cycle runs through it.
    Frozen(Option<DVar>, bool),
    /// `heap`: the collected heap, a place that never ends.
    Heap,
    /// `(globals g)`: the binding of the global `g`, which reading `g` reads
    /// and defining it writes. Only in effects: `(read (globals f g))` is
    /// `(maxeff (read (globals f)) (read (globals g)))`.
    Global(Sym),
    /// `@globals`: every global's binding, past and future; each
    /// `(globals g)` is within it.
    Globals,
}

impl Region {
    /// The region of a sum or product nothing placed: frozen data in the
    /// heap, finite (`acyclic`), which is what `(product …)` and `(sum …)`
    /// make.
    pub const DATA: Region = Region::Frozen(None, true);

    /// `a ≤ b` for frozen data: the same, or finite data seen as possibly
    /// cyclic, in one place.
    pub fn frozen_le(a: Region, b: Region) -> bool {
        a == b || matches!((a, b), (Region::Frozen(p, true), Region::Frozen(q, false)) if p == q)
    }

    /// Whether this is frozen data's region, in whatever place.
    pub fn is_frozen(self) -> bool {
        matches!(self, Region::Frozen(..))
    }

    /// Whether this is globals' bindings: `(globals g)` or `@globals`.
    pub fn is_globals(self) -> bool {
        matches!(self, Region::Global(_) | Region::Globals)
    }
}

/// The fixed family of I/O effects (`TODO.md` §84): what of the world an
/// `(io k)` touches. Their order is the one effects are kept in, in both
/// checkers (`k-atom-ord`'s codes).
#[derive(Copy, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum IoKind {
    Stdin,
    Stdout,
    Stderr,
    FsRead,
    FsWrite,
    Clock,
    Args,
    Exit,
    Terminal,
    Native,
    /// A capability the runtime provides by name (`define-syscall`,
    /// `docs/research/syscalls.md`).
    Sys,
    /// Heist's (`FIXPT-CHANGES.md` F4): programs run beside this one.
    Process,
    /// Reading the clock, never sleeping: within `(io clock)` (`TODO.md`
    /// §225). Each of these three is the part of a kind that never waits,
    /// so that a procedure may say it does that part alone.
    ClockRead,
    /// Asking whether a read of the standard input would wait: within
    /// `(io stdin)`.
    StdinPoll,
    /// Managing programs run beside this one without waiting on them:
    /// starting, signalling, closing their input, taking their output so
    /// far, their status, news of any. Within `(io process)`, which waits
    /// for one to end, or to take what is written to it.
    ProcessControl,
    /// Reading the process's environment, its variables (`get-environment-variable`).
    EnvRead,
    /// Sockets (`TODO.md` §337, 7): listening, connecting, accepting,
    /// reading and writing them.
    Socket,
}

impl IoKind {
    pub const ALL: [IoKind; 17] = [
        IoKind::Stdin,
        IoKind::Stdout,
        IoKind::Stderr,
        IoKind::FsRead,
        IoKind::FsWrite,
        IoKind::Clock,
        IoKind::Args,
        IoKind::Exit,
        IoKind::Terminal,
        IoKind::Native,
        IoKind::Sys,
        IoKind::Process,
        IoKind::ClockRead,
        IoKind::StdinPoll,
        IoKind::ProcessControl,
        IoKind::EnvRead,
        IoKind::Socket,
    ];
    /// Its name, as `(io k)` writes it.
    pub fn name(self) -> &'static str {
        match self {
            IoKind::Stdin => "stdin",
            IoKind::Stdout => "stdout",
            IoKind::Stderr => "stderr",
            IoKind::FsRead => "fs-read",
            IoKind::FsWrite => "fs-write",
            IoKind::Clock => "clock",
            IoKind::Args => "args",
            IoKind::Exit => "exit",
            IoKind::Terminal => "terminal",
            IoKind::Native => "native",
            IoKind::Sys => "sys",
            IoKind::Process => "process",
            IoKind::ClockRead => "clock-read",
            IoKind::StdinPoll => "stdin-poll",
            IoKind::ProcessControl => "process-control",
            IoKind::EnvRead => "env-read",
            IoKind::Socket => "socket",
        }
    }
    /// The kind this one is part of, if it is part of one: the part that
    /// never waits, within the whole (`TODO.md` §225).
    pub fn wider(self) -> Option<IoKind> {
        match self {
            IoKind::ClockRead => Some(IoKind::Clock),
            IoKind::StdinPoll => Some(IoKind::Stdin),
            IoKind::ProcessControl => Some(IoKind::Process),
            _ => None,
        }
    }
    pub fn named(n: &str) -> Option<IoKind> {
        IoKind::ALL.into_iter().find(|k| k.name() == n)
    }
}

/// One indivisible piece of an effect.
#[derive(Copy, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Atom {
    Read(Region),
    Write(Region),
    Alloc(Region),
    /// May not return to its continuation: control may go to a continuation
    /// captured in this region.
    Goto(Region),
    /// May keep its continuation for later use.
    Comefrom(Region),
    /// Reads an I-cell in this region, which waits for its one write: it
    /// must stay after writes to the region, but commutes with other reads.
    Await(Region),
    /// Fills an I-cell in this region, its one write (FX's `init`): a write
    /// to every analysis but `par`'s, against which it commutes with reads
    /// and awaits (`docs/fx26.md`, "Processes"). Within `(write r)`.
    Init(Region),
    /// Sends a message to a process whose address is in this region.
    Send(Region),
    /// Takes a message from the mailbox of the process whose own place
    /// this is: only a process's body can.
    Receive(Region),
    /// May run for an unbounded time: a recursive call, a call of a closure
    /// that may have been fetched from the store, or through a recursive
    /// type. It has no region, so nothing masks it
    /// (`docs/research/type-and-effect-directions.md`, R6).
    Spin,
    /// `(io k)`: touches the world outside the program, in way `k`
    /// (`TODO.md` §84). No region, so nothing masks it; and no two commute,
    /// whatever their kinds: to the compilers each is "anything else".
    Io(IoKind),
    /// May give a different answer from run to run, as messages arrive in
    /// one order or another (Clinger's arrival order), or as processes'
    /// I/O interleaves. No region, so nothing masks it, as `spin`.
    Nondet,
    /// Makes code the program can run (`stage`, `docs/research/eval.md`):
    /// what it may run is not what it was. No region, so nothing masks it,
    /// as `spin`; to the compilers, "anything else", as I/O.
    Stage,
    /// Makes a symbol equal to itself alone, a gensym (`TODO.md` §292):
    /// as `alloc` to the compilers (no call of it duplicated or merged,
    /// an unused one dropped, reordered freely), but of no region, so
    /// nothing masks it, as `spin`.
    Gensym,
    /// Makes every I-cell write of its task seen by every task (`(flush)`,
    /// `docs/fx26.md`, "When a write is seen"; kayak's request,
    /// `TODO.md` §327). No region, so nothing masks it, as `spin`;
    /// against `par` it interferes with nothing.
    Flush,
    /// An effect variable.
    Var(DVar),
    /// `(e d …)`: a description function to an effect, a variable, applied
    /// (`crate::kinds`): the `n`th application interned (`Arena::effect_apps`).
    /// An unknown effect, as a variable is, until the variable is
    /// substituted.
    App(u32),
}

/// What a description function to an effect is given: no types, so that
/// an effect is substituted into without the checker.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum EArg {
    Region(Region),
    Effect(Effect),
    Size(Size),
    Conv(Conv),
}

/// The effect applications made so far, each once, so that equal
/// applications are one atom: an arena's, shared (`Rc`) so that what
/// renames binders while comparing can make more.
#[derive(Clone, Default, Debug)]
pub struct EffectApps(std::rc::Rc<std::cell::RefCell<Vec<(DVar, Vec<EArg>)>>>);

impl EffectApps {
    /// The atom for `head` applied to `args`.
    pub fn atom(&self, head: DVar, args: Vec<EArg>) -> Atom {
        let mut t = self.0.borrow_mut();
        let n = match t.iter().position(|(h, a)| *h == head && *a == args) {
            Some(n) => n,
            None => {
                t.push((head, args));
                t.len() - 1
            }
        };
        Atom::App(n as u32)
    }

    /// An effect application's variable and what it was given.
    pub fn parts(&self, n: u32) -> (DVar, Vec<EArg>) {
        self.0.borrow()[n as usize].clone()
    }

    /// Whether `hit` holds of a variable an effect application names: its
    /// own, or one in what it was given.
    pub fn mentions(&self, n: u32, hit: &dyn Fn(DVar) -> bool) -> bool {
        let (head, args) = self.parts(n);
        hit(head)
            || args.iter().any(|a| match a {
                EArg::Region(Region::Var(v) | Region::Frozen(Some(v), _)) => hit(*v),
                EArg::Effect(e) => e.0.iter().any(|x| match *x {
                    Atom::Var(v) => hit(v),
                    Atom::App(m) => self.mentions(m, hit),
                    x => matches!(x.region(), Some(Region::Var(v) | Region::Frozen(Some(v), _)) if hit(v)),
                }),
                EArg::Size(Size::Lin { terms, .. }) => terms.iter().any(|(v, _)| hit(*v)),
                EArg::Conv(Conv::Var(v)) => hit(*v),
                _ => false,
            })
    }
}


impl Atom {
    pub fn region(self) -> Option<Region> {
        match self {
            Atom::Read(r)
            | Atom::Write(r)
            | Atom::Alloc(r)
            | Atom::Goto(r)
            | Atom::Comefrom(r)
            | Atom::Await(r)
            | Atom::Init(r)
            | Atom::Send(r)
            | Atom::Receive(r) => Some(r),
            Atom::Var(_) | Atom::Spin | Atom::Io(_) | Atom::Nondet | Atom::Stage | Atom::Gensym | Atom::Flush | Atom::App(_) => None,
        }
    }
}

/// An effect in normal form.
#[derive(Clone, PartialEq, Eq, Hash, Default, Debug)]
pub struct Effect(pub BTreeSet<Atom>);

impl Effect {
    pub fn pure() -> Effect {
        Effect::default()
    }
    pub fn atom(a: Atom) -> Effect {
        Effect([a].into_iter().collect())
    }
    pub fn is_pure(&self) -> bool {
        self.0.is_empty()
    }
    pub fn union(&self, other: &Effect) -> Effect {
        Effect(self.0.union(&other.0).copied().collect()).absorbed()
    }
    /// `kept`, what is left of this effect once masking (or freezing)
    /// dropped some of it, with `spin` where a wait was dropped: a wait on
    /// what nothing outside sees is, to anything outside, work of unbounded
    /// length, and never ends if nothing fills what it waits on (the
    /// user's, 2026-11-09; `TODO.md` §224).
    pub fn waits_dropped(&self, mut kept: Effect) -> Effect {
        if self.0.iter().any(|a| matches!(a, Atom::Await(_) | Atom::Receive(_)) && !kept.0.contains(a)) {
            kept.0.insert(Atom::Spin);
        }
        kept
    }
    /// Whether this reads `@globals`, and writes it: what makes its reads
    /// and writes of single globals nothing more ([`absorbed`](Self::absorbed)).
    pub fn absorbs(&self) -> (bool, bool) {
        (self.0.contains(&Atom::Read(Region::Globals)), self.0.contains(&Atom::Write(Region::Globals)))
    }
    /// This effect, its reads (writes) of single globals left out if it
    /// reads (writes) `@globals` (the user's, 2026-10-31): within `@globals`
    /// they say nothing more of what it does, and nothing of whether it
    /// reaches itself through a global, since reading `@globals` may
    /// (`arrow_star_spins`, `no_reaching_itself`). A program's types so stay
    /// as long as their source says, not as long as the globals before them
    /// (`TODO.md` §200). Both checkers (`k-absorbed`).
    pub fn absorbed(mut self) -> Effect {
        let (r, w) = self.absorbs();
        if r || w {
            self.0.retain(|a| !matches!((a, r, w), (Atom::Read(Region::Global(_)), true, _) | (Atom::Write(Region::Global(_)), _, true)));
        }
        // An I/O kind's part that never waits, said with the whole, is the
        // whole's (`IoKind::wider`).
        let wide: Vec<Atom> = self.0.iter().filter_map(|a| match a {
            Atom::Io(k) => k.wider().map(Atom::Io).filter(|w| self.0.contains(w)).map(|_| *a),
            _ => None,
        }).collect();
        for a in wide {
            self.0.remove(&a);
        }
        self
    }
    /// Subeffecting: every atom of `self` is in `other`, or, if it reads or
    /// writes one global, `other` does so to `@globals`; an I-cell's fill,
    /// `(init r)`, is within `(write r)`; making data at `(acyclic p)` or
    /// `(const p)` is within `(alloc p)`.
    pub fn within(&self, other: &Effect) -> bool {
        self.0.iter().all(|a| {
            other.0.contains(a)
                || match a {
                    Atom::Read(Region::Global(_)) => other.0.contains(&Atom::Read(Region::Globals)),
                    Atom::Write(Region::Global(_)) => other.0.contains(&Atom::Write(Region::Globals)),
                    Atom::Init(r) => other.0.contains(&Atom::Write(*r)),
                    // Data frozen into a place as it is made is the
                    // place's allocation (Kayak's, 2026-10-28).
                    Atom::Alloc(Region::Frozen(Some(p), _)) => other.0.contains(&Atom::Alloc(Region::Var(*p))),
                    // The part of an I/O kind that never waits is within
                    // the whole (`TODO.md` §225).
                    Atom::Io(k) => k.wider().is_some_and(|w| other.0.contains(&Atom::Io(w))),
                    _ => false,
                }
        })
    }
    pub fn contains(&self, a: Atom) -> bool {
        self.0.contains(&a)
    }
}

#[derive(Copy, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct TyId(pub u32);

/// A hasher for the arena's ids, which it numbers densely: one multiply
/// (Fibonacci hashing), as the heap's maps of values are hashed
/// (`fixpt_heap`'s `WordHasher`). The standard hasher's SipHash, made to
/// resist chosen keys, was some 6% of checking Heist's makers, in the sets
/// of the nodes a walk has met.
#[derive(Default, Clone, Copy)]
pub struct IdHasher(u64);

impl std::hash::Hasher for IdHasher {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        for b in bytes {
            self.write_u64(u64::from(*b));
        }
    }
    fn write_u32(&mut self, n: u32) {
        self.write_u64(u64::from(n));
    }
    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }
    fn write_usize(&mut self, n: usize) {
        self.write_u64(n as u64);
    }
}

/// A set of nodes, hashed by [`IdHasher`].
pub type TySet = std::collections::HashSet<TyId, std::hash::BuildHasherDefault<IdHasher>>;
/// A map by node, hashed by [`IdHasher`].
pub type TyMap<V> = std::collections::HashMap<TyId, V, std::hash::BuildHasherDefault<IdHasher>>;
/// A map by any key of ids, hashed by [`IdHasher`]: one asked of very often
/// (an expression's parent, as the cellular compiler climbs to its body).
pub type IdMap<K, V> = std::collections::HashMap<K, V, std::hash::BuildHasherDefault<IdHasher>>;
/// A set of any key of ids, hashed by [`IdHasher`] (a walk's or a subtype
/// question's pairs met).
pub type IdSet<K> = std::collections::HashSet<K, std::hash::BuildHasherDefault<IdHasher>>;

/// A step of a path from a variable (`check::PathFact`): `car`, `cdr`, or
/// a product's field.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    Car,
    Cdr,
    Field(Sym),
}

/// A proposition about a procedure's arguments, each named by its
/// parameter's number from 0: what a test proves of them, where true or
/// where false (`(bool (then P …) (else Q …))`, Typed Racket's latent
/// propositions, `docs/research/logical-types.md`, L1), an `ensures` of
/// its result (`crate::specs::latent`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Prop {
    /// `(shape i S)`: argument `i` is of shape `S` (`check::SHAPES`'s
    /// number), or, `negated`, `(not (shape i S))`, is not.
    Shape { param: usize, shape: usize, negated: bool },
    /// `(acyclic i)`: argument `i`, a variable, is acyclic, which
    /// `certify-acyclic` of it may then say.
    Acyclic(usize),
    /// `(nat i)`: argument `i`, a variable, is a natural (`certify-nat`).
    Nat(usize),
    /// `(length i j)`: argument `i`, a variable, is a list of argument `j`'s
    /// length (`certify-length`).
    Length(usize, usize),
    /// `(< a b)`, `(<= a b)`, `(= a b)`, `(not (= a b))`: of sizes, the
    /// facts the checkers solve with (`crate::sizes`).
    Rel { op: Rel, a: Term, b: Term },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rel {
    Lt,
    Le,
    Eq,
    Ne,
}

/// A size in a proposition: `i`, argument `i` as a natural; `(length i)`,
/// the length of argument `i`, a `nlist`; `(lit k)`, the natural `k`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Term {
    Param(usize),
    Length(usize),
    Lit(i64),
}

#[derive(Clone, Debug)]
pub enum Ty {
    /// A type named in the initial environment: `int`, `bool`, `char`,
    /// `string`, `unit`.
    Base(Sym),
    /// The bottom type: the type of a call that never returns — to a
    /// continuation, here — and a subtype of every type.
    Void,
    /// `nil`'s own type: the empty list alone, a member of unions
    /// (`(oneof nil int)`), and below every pair that may be `nil`
    /// (`docs/research/logical-types.md`, L1).
    Nil,
    /// `false`: `#f` alone, below `bool`, of `bool`'s shape (a member of
    /// unions, `(oneof false int)`; `docs/research/logical-types.md`, L1's
    /// stage 3). `#f` is a `bool`, and checks as a `false` where one is
    /// expected.
    False,
    /// `(oneof T …)` or `(anyof T …)`: a value of one of the members. Of a
    /// `oneof` their shapes at run time (`Checker::shape`) are disjoint, so
    /// that the shape says which; of an `anyof` they may overlap, one type
    /// for both, printed `oneof` where disjoint (`logical-types.md` §8.5).
    /// Kept normalized: no member a union, and `nil` with a pair that is not
    /// `nil` made the pair that may be (`Checker::union_of`).
    Union(Vec<TyId>),
    /// `(allof (subr …) …)`: one procedure with each member's type, its body
    /// checked against each; a call takes every member it fits, its result
    /// their meet (`docs/research/logical-types.md`, §8.5, U1). Members
    /// are monomorphic `subr` types of one convention, two or more.
    AllOf(Vec<TyId>),
    Var(DVar),
    /// `(subr E (P …) Q (requires p) (ensures r q))`: with a specification
    /// (`spec`), Hoare logic's for procedures, which the cells' verifier
    /// proves of the body and of each call (`docs/research/typed-cellular-code.md`,
    /// §8).
    Subr { conv: Conv, effect: Effect, params: Vec<TyId>, result: TyId, spec: Option<std::rc::Rc<Spec>> },
    Poly { binders: Vec<(DVar, Kind)>, body: TyId },
    Ref(TyId, Region),
    /// `(pairof A B R)`, a pair, when the last is false; when it is true,
    /// a pair or `nil` (`(oneof nil (pairof A B R))`), as `listof`'s pairs
    /// are (`docs/research/logical-types.md`, L0).
    Pair(TyId, TyId, Region, bool),
    /// `(prompt-tag A H D R)`: a tag in region `R` whose prompts deliver an
    /// `A`, whose aborts carry an `H`, and whose delimited computations have
    /// effect at most `D`, besides their control effects on `R`.
    PromptTag { answer: TyId, payload: TyId, effect: Effect, region: Region },
    /// `(composable T A D R)`: a composable continuation captured up to a
    /// prompt for a tag of type `(prompt-tag A H D R)`, waiting for a `T`.
    /// It is a subroutine — see [`Ty::as_subr`] — and also a value whose marks
    /// can be read. `once`: `(oneshot T A D R)`, one that may be resumed at
    /// most once, a second resume failing (`call-with-oneshot-continuation`,
    /// `TODO.md` §98); neither is the other's subtype.
    Composable { arg: TyId, answer: TyId, effect: Effect, region: Region, once: bool },
    /// `(mark-key T R)`: a continuation-mark key in region `R` for marks of
    /// type `T`.
    MarkKey(TyId, Region),
    /// FX-91's `(productof (label T) … #:at R)`: an immutable record, at
    /// run time a frozen bloblet with a field per label, in order. Immutable,
    /// so its region is frozen data's: `acyclic`, the heap's, unless placed
    /// (`(product …)` makes one there, and making it is pure), or `(acyclic
    /// p)` for one `rproduct` made in place `p`, whose reading is an effect
    /// on `p` (`docs/fx26.md`, "Sums and products in a place").
    Product(Vec<(Sym, TyId)>, Region),
    /// FX-91's `(sumof (tag T) … #:at R)`: an immutable tagged union; at
    /// run time a frozen bloblet of the tag, as a symbol, and the value.
    /// Its region as a product's.
    Sum(Vec<(Sym, TyId)>, Region),
    /// `(narrayof T N R)`: a bloblet in region `R` with `N` fields, all of
    /// type `T`, read and written by index; `(arrayof T R)` is one of
    /// length `finite`, any (`TODO.md` §77, N5c).
    Array(TyId, Size, Region),
    /// `(icell T R)`: an I-cell in region `R` (Arvind's I-structures): empty
    /// until its one write of a `T`, and never changed after.
    ICell(TyId, Region),
    /// `(place R)`: the memory that region `R` is allocated in, as a value:
    /// what `letrena` and `letreap` bind their region's name to, and what
    /// `rcons` allocates in (`docs/research/places-and-regions.md`).
    Place(Region),
    /// `(nat s)`: a natural, exactly the size `s`; `nat` is `(nat finite)`,
    /// some natural. Every `nat` is an `int` (`docs/research/sizes.md`, N5d).
    Nat(Size),
    /// `(bloblet (fields T…) R)`: a bloblet in region `R` whose fields have
    /// the types `T…`, with a suffix of bytes (`docs/object-model.md`).
    /// `(bloblet (frozen T…) R)` is one whose fields have been frozen: they
    /// cannot change, so reading one is pure.
    Bloblet { fields: Vec<TyId>, region: Region },
    /// A forwarding slot, for building recursive types: `dletrec` allocates
    /// one per name, parses the bodies against them, then fills them in.
    Link(Option<TyId>),
    /// A generative type applied to its descriptions: `(name d …)`, where
    /// `name` is the `which`th `define-generative`. Equal only to itself, by
    /// its variance, and never unfolded to be compared; looked through by
    /// every analysis of what a value holds (`docs/research/generative-types.md`).
    Named { which: u32, args: Vec<D> },
    /// `(nlist T size)`: a list frozen at `region` (always `acyclic`) with
    /// `size` elements, or some number if `size` is `finite`
    /// (`docs/research/sizes.md`).
    NList { elem: TyId, size: Size, region: Region },
    /// `(moduleof (abs t type) … (desc d T) … (val x T) …)`: the type of a
    /// module (`docs/research/first-class-modules.md`). The abstract types
    /// are binders, in scope in the descriptions and the values' types;
    /// a variable of this type has them renamed for itself as it is bound,
    /// each named `m..t`, which is what `(select m t)` is.
    Module { abs: Vec<(Sym, DVar)>, descs: Vec<(Sym, TyId)>, vals: Vec<(Sym, TyId)> },
    /// `(select m t)` as written: what component `t` of the module `m` is
    /// is found where the type is checked, `m` being bound then
    /// (`Checker::resolve_selects`). Never compared unresolved.
    Select(Sym, Sym),
    /// `(select $k t)`: in a procedure's type, the type `t` of its `k`th
    /// parameter (from 0), a module: a dependent procedure, a functor
    /// (`first-class-modules.md`, M5). A call puts the argument's for it.
    /// Or, with a path of its members, `(select (with $k m …) t)`, the
    /// type `t` of the module that member is: what a parameter of a
    /// dependent module type gives, whose abstract types are its members'
    /// (`docs/research/dependent-moduleof.md`); a call puts the argument's
    /// member's, by its path.
    ParamSel(usize, Vec<Sym>, Sym),
    /// `(select x t)` in a `moduleof`, `x` its `k`th value, an earlier one
    /// (from 0): the type `t` of the module that member is, a dependent
    /// module type (`docs/research/dependent-moduleof.md`; TODO §304, Heist's
    /// should-work note, entry 11). A binding of a module of the type puts
    /// its path's for it (`Checker::name_module`); a comparison the left
    /// side's member's (`Checker::members_closed`). `x` kept to be shown.
    MemberSel(usize, Sym, Sym),
    /// `(dlambda ((x k) …) d)`: a description function, of kind `(=> (k …)
    /// k′)` where `d` is of kind `k′`. Not a type: it stands only where a
    /// description of an arrow kind is wanted, as a [`D::Fun`], and is
    /// applied by substituting what it is given for its parameters
    /// (`Checker::apply_fun`). Transparent: equal to whatever it reduces to.
    Lam { params: Vec<(DVar, Kind)>, body: D },
    /// `(f d …)`, a description function applied, where `f` cannot be
    /// reduced: a variable of an arrow kind (a `poly`'s binder, a module's
    /// abstract type constructor), or a `select` not yet resolved. Equal
    /// only to an application of the same `f` to equal descriptions.
    App { fun: TyId, args: Vec<D> },
}

/// What a specification's propositions name: a parameter, by number from
/// 0, or the result; and, of a latent proposition (`(bool (then …) (else
/// …))`, `crate::specs::latent`), the length of a parameter's `nlist`, an
/// integer, and what a test certifies of its parameters, each a boolean
/// the prover knows nothing of but itself: of a shape (`check::SHAPES`'s
/// number), acyclic, a natural, a list of another's length (`Prop`'s).
/// And a call of a *logic function* (`docs/research/specs-and-counterexamples.md`,
/// §5): a global, `pure`, of an `int`, `nat` or `bool` result, applied to
/// arguments named or integers, its value at them (`specs::spec_call`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Named {
    Param(usize),
    Result,
    Length(usize),
    Shape(usize, usize),
    Acyclic(usize),
    Nat(usize),
    LengthIs(usize, usize),
    Call(Sym, std::rc::Rc<Vec<crate::logic::Expr<Named>>>),
    /// `(get c)`: what cell `c` holds, when the procedure returns (in a
    /// `requires`, is called); or, `old`, when it was called.
    Get(SpecCell, bool),
}

/// The cell a specification reads: a parameter, by number from 0, or a
/// global.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpecCell {
    Param(usize),
    Global(Sym),
}

impl Named {
    /// Each parameter's number as `f` renumbers it.
    pub fn renumbered(&self, f: &impl Fn(usize) -> usize) -> Named {
        match self {
            Named::Param(i) => Named::Param(f(*i)),
            Named::Result => Named::Result,
            Named::Length(i) => Named::Length(f(*i)),
            Named::Shape(i, k) => Named::Shape(f(*i), *k),
            Named::Acyclic(i) => Named::Acyclic(f(*i)),
            Named::Nat(i) => Named::Nat(f(*i)),
            Named::LengthIs(i, j) => Named::LengthIs(f(*i), f(*j)),
            Named::Get(SpecCell::Param(i), old) => Named::Get(SpecCell::Param(f(*i)), *old),
            Named::Get(c, old) => Named::Get(*c, *old),
            Named::Call(g, args) => Named::Call(*g, std::rc::Rc::new(args.iter().map(|a| a.subst(&|n: &Named| crate::logic::Expr::Atom(n.renumbered(f)))).collect())),
        }
    }
}

/// A procedure's specification: what it requires of its arguments, and
/// what it ensures of them and its result, each `true` if not said. The
/// names are for printing it; a type's identity is its propositions'.
#[derive(Clone, Debug, PartialEq)]
pub struct Spec {
    pub params: Vec<Option<Sym>>,
    pub result: Option<Sym>,
    pub requires: crate::logic::Formula<Named>,
    pub ensures: crate::logic::Formula<Named>,
}

/// A list's length, as far as it is known: some number (`finite`), or a
/// linear expression in size variables, `k + Σ cᵢ·vᵢ`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Size {
    Finite,
    Lin { k: i64, terms: Vec<(DVar, i64)> },
}

impl Size {
    pub fn lit(k: i64) -> Size {
        Size::Lin { k, terms: Vec::new() }
    }

    /// The literal this is, if it is one.
    pub fn as_lit(&self) -> Option<i64> {
        match self {
            Size::Lin { k, terms } if terms.is_empty() => Some(*k),
            _ => None,
        }
    }

    /// `self + d`; `finite` stays `finite`.
    pub fn plus(&self, d: i64) -> Size {
        match self {
            Size::Finite => Size::Finite,
            Size::Lin { k, terms } => Size::Lin { k: k + d, terms: terms.clone() },
        }
    }
}

/// How a generative type's parameter may vary: `(name d …) ≤ (name d′ …)`
/// when each `d` is related to `d′` so.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum Variance {
    Co,
    Contra,
    Inv,
}

impl Ty {
    /// What calling a value of this type does, if it can be called: its
    /// latent effect, parameters and result. A composable continuation runs
    /// the rest of its prompt's body, so its latent effect is the tag's bound
    /// together with the control effects on the tag's region.
    pub fn as_subr(&self) -> Option<(Effect, Vec<TyId>, TyId)> {
        match self {
            Ty::Subr { effect, params, result, .. } => Some((effect.clone(), params.clone(), *result)),
            Ty::Composable { arg, answer, effect, region, .. } => {
                let mut e = effect.clone();
                e.0.insert(Atom::Goto(*region));
                e.0.insert(Atom::Comefrom(*region));
                Some((e, vec![*arg], *answer))
            }
            _ => None,
        }
    }
}

/// What a region form makes besides the region (`docs/research/places-and-regions.md`).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum RegionForm {
    /// `letregion`: nothing; a name for analysis only.
    Region,
    /// `letfreeze`: nothing either; its region's data is frozen as it
    /// ends, into the place given (`None`, the heap).
    Freeze(Option<DVar>),
    /// `letrena`: an arena, reclaimed only when the body ends.
    Arena,
    /// `letreap`: a heap of its own, which the collector collects too.
    Reap,
}

impl RegionForm {
    /// The form's keyword.
    pub fn keyword(self) -> &'static str {
        match self {
            RegionForm::Region => "letregion",
            RegionForm::Freeze(_) => "letfreeze",
            RegionForm::Arena => "letrena",
            RegionForm::Reap => "letreap",
        }
    }
    /// The primitive that makes its place, if it makes one.
    pub fn enter(self) -> Option<&'static str> {
        match self {
            RegionForm::Region | RegionForm::Freeze(_) => None,
            RegionForm::Arena => Some("%region-enter"),
            RegionForm::Reap => Some("%reap-enter"),
        }
    }
}

/// A description in argument position — what `proj` supplies.
#[derive(Clone, Debug)]
pub enum D {
    Region(Region),
    Effect(Effect),
    Type(TyId),
    Size(Size),
    Conv(Conv),
    /// A description function: a [`Ty::Lam`], a variable of an arrow kind,
    /// or a `select` of a module's type constructor.
    Fun(TyId),
}

/// What `with`s and the forms that open a module read and are held to.
#[derive(Clone, Debug, Default)]
pub struct WithTables {
    /// Each `select` node a type name in a `with` body was read as
    /// (`(with m …)`'s, shadowing): what the name meant outside, if
    /// anything, should `m` not give it.
    pub with_fallback: crate::ast::TyMap<Option<TyId>>,
    /// Of those, each that is applied, `(f d …)`: the application, which
    /// is what falls back.
    pub with_applied: crate::ast::TyMap<TyId>,
    /// The shapes the expander wrote (`#:relied`, `binding-shapes.md`):
    /// of each `with`'s module, by the `with`; of each module expression an
    /// `extend` or `include` opens, by the expression. Each held to the
    /// module's type where it is checked (`Checker::shape_held`).
    /// `None` where the expander did not know the shape (`#:relied #f`).
    pub opened: fixpt_hash::HashMap<ExpId, Option<Relied>>,
    pub shaped: fixpt_hash::HashMap<ExpId, Option<Relied>>,
    /// Of each `extend`, by the `(with §extend-0 …)` it makes, what the
    /// expander relied on of its first module (that module's, `shaped`):
    /// as the FX-26 parser keeps it, on the `with`, for writing the tree.
    pub extended: fixpt_hash::HashMap<ExpId, Option<Relied>>,
    /// By each `with`, the descriptions its body reads that the module
    /// was not taken to give (read past it, to what is outside): which its
    /// type must not give (`Checker::shape_held`).
    pub read_past: fixpt_hash::HashMap<ExpId, Vec<Sym>>,
    /// By each `with`, the macros used in its body by names written in the
    /// source, each with the use's place (`Macros::with_uses`, moved here
    /// as the `with` is parsed); and, by each a template or a path wrote,
    /// the name it takes and where, and whether a path's
    /// (`Macros::projections`). Read by `Checker::with_as`.
    pub macro_uses: fixpt_hash::HashMap<ExpId, Vec<(Sym, fixpt_read::Span)>>,
    pub projected: fixpt_hash::HashMap<ExpId, (Sym, fixpt_read::Span, bool)>,
    /// The `with`s being parsed whose records the expander wrote, innermost
    /// last: each record, and what is read past it so far
    /// (`Parser::withs_reading`).
    pub frames: Vec<(Relied, Vec<Sym>)>,
    /// Each `(the (modnames …) e)`'s type, a slot linked where it is checked
    /// to the type of `e` sealed to the names (`Checker::sealed`), and the
    /// names.
    pub sealed: fixpt_hash::HashMap<TyId, Vec<ShapeMember>>,
    /// Of each module with `include`s being parsed, innermost last, the
    /// frame of what they give, if each has its record (`None` if not):
    /// one for each such module, so that one's is never an outer one's.
    pub include_frames: Vec<Option<usize>>,
    /// Each module path a `select` or `with` names (`(with m x)`, `m` a
    /// variable or a path), by the name the parser gives it,
    /// `§path:(with m x)`: its module and the value of it taken
    /// (`Checker::path_module`).
    pub paths: fixpt_hash::HashMap<Sym, (Sym, Sym)>,
}

/// What the expander relied on of a module, before its type was known
/// (`binding-shapes.md`): the names references it found reached the module
/// by and found it gives, values' and descriptions' (types, effects,
/// functions of descriptions). Written into a form (`#:relied`): `((x)
/// (t))`. The module's type must give each; and each name it gives that a
/// reference in the scope it opens names, the checkers see, must be one of
/// them (what the expander took to be bound outside it, it may not give).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Relied {
    pub vals: Vec<Sym>,
    pub descs: Vec<Sym>,
}

/// A member a `(modnames …)` names (`binding-shapes.md`): a value, its
/// own members named if it is a module (`(modnames m …)`); an abstract
/// type, a transparent one, an effect. Each where it is written.
#[derive(Clone, Debug)]
pub enum ShapeMember {
    Val(Sym, Span, Option<Vec<ShapeMember>>),
    Abs(Sym, Span),
    Desc(Sym, Span),
    Eff(Sym, Span),
}

#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
pub struct ExpId(pub u32);

/// What a `Materialize` makes (`TODO.md` §360): how keys of its type
/// compare, an `(identity T)`; how values of it print, a `(rep T E)`; how
/// data of it is written as bytes, a `(datarep T)`.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum MatKind {
    Identity,
    Rep,
    Data,
}

#[derive(Clone, Debug)]
pub enum Exp {
    Var(Sym),
    Int(i64),
    Bool(bool),
    Str(String),
    Char(char),
    /// An `f64` literal: `2.`, `1.5`, `1e10`.
    Float(f64),
    /// `'name`: a symbol.
    Symbol(Sym),
    /// A quoted list or vector (`§datum`, which the quote rewrites make):
    /// a constant, made once and interned, of type `ty`, `(listof datum
    /// acyclic)` for a proper list and `datum` else (TODO §229). Its atoms
    /// are literals, symbols and keywords, its integers fixnums.
    Quote { datum: crate::heap_syn::Form, ty: TyId },
    Unit,
    /// A parameter's type may be left out when the `lambda` is checked
    /// against a type that supplies it.
    Lambda { params: Vec<(Sym, Option<TyId>)>, body: ExpId },
    App { fun: ExpId, args: Vec<ExpId> },
    PLambda { binders: Vec<(DVar, Kind)>, body: ExpId },
    Proj { body: ExpId, args: Vec<D> },
    If { test: ExpId, then: ExpId, els: ExpId },
    Letrec { bindings: Vec<(Sym, TyId, ExpId)>, body: ExpId },
    /// Derived: `(let ((x e)) b)` is `((lambda ((x T)) b) e)` with `T`
    /// synthesised from `e`.
    Let { bindings: Vec<(Sym, ExpId)>, body: ExpId },
    /// Derived: a sequence, each value but the last discarded.
    Begin(Vec<ExpId>),
    /// `(prompt tag body handler)`: evaluate `body` delimited by a prompt for
    /// `tag`; an abort to `tag` inside it calls `handler` with the value.
    Prompt { tag: ExpId, body: ExpId, handler: ExpId },
    /// `(letregion r body …)`, `(letrena r body …)` or `(letreap r body
    /// …)`: a region that lives while `body` runs. `r` is a region
    /// variable, in scope in the body's types; nothing that outlives the
    /// body may mention it. A `letregion`'s is for analysis only, its data
    /// in the heap; the other two also make a place for it, whose value `r`
    /// names in the body (`form`).
    LetRegion { form: RegionForm, region: DVar, body: ExpId },
    /// `(rlambda r (param …) body …)`: the `lambda`, its closure made in
    /// the region `r` names (`region`, an expression of type `(place R)`).
    /// Calling it reads the closure, so its latent effect has `(read R)`.
    RLambda { region: ExpId, lambda: ExpId },
    /// `(the type expression)`: check the expression against the type.
    The { ty: TyId, exp: ExpId },
    /// `(convention C expression)`: the procedure converted to `C`.
    Convention { conv: Conv, exp: ExpId },
    /// A value made from a type where it is checked, which no program
    /// writes (`TODO.md` §360): `(identity-of T)` and `(rep-of T)`, read
    /// as this node of kind `identity` and `rep`. What it is made of, a
    /// constant, is noted at the node (`NodeFacts::shown`), and every
    /// machine runs it as that, `(%identity-of 'd)`; its type, which
    /// nothing else makes, says what it describes. `ty` none where the
    /// parsers make the node of a form, `(display e)` read as
    /// `(display/type (%materialize rep _) e)`: its type the one its call
    /// tells it, as its parameter is instantiated.
    /// `form` the one written, as refusals name it and the FX-26 parser
    /// keeps it (its kind follows from it: `materialize::FORMS`).
    Materialize { kind: MatKind, ty: Option<TyId>, form: &'static str },
    /// The bloblet forms, which are syntax because a field's index must be
    /// known to know its type.
    Bloblet { op: BlobletOp, args: Vec<ExpId> },
    /// `(product (label e) …)`.
    Product(Vec<(Sym, ExpId)>),
    /// `(extract e label)`.
    Extract(ExpId, Sym),
    /// `(sum tag e)`.
    Sum(Sym, ExpId),
    /// `(tagcase e (tag x body) … [(else y body)])`: each arm sees the
    /// value its tag carries; `else` sees the sum of the tags not named.
    TagCase { scrutinee: ExpId, arms: Vec<Arm>, els: Option<(Sym, ExpId)> },
    /// `(module item …)`: a module, its items in order, each seeing those
    /// before it (`docs/research/first-class-modules.md`).
    Module(Vec<ModItem>),
    /// `(with m body …)`: the body, with the values of module `m`, a
    /// variable, in scope by their names.
    With { module: Sym, body: ExpId },
}

/// One item of a `module`.
#[derive(Clone, Debug)]
pub enum ModItem {
    /// `(define-generative t rep)`: an abstract type, `var` in the module
    /// and a binder of its type; `up-t` and `down-t`, the module's own,
    /// each made by `(lambda (x) x)` (`up_fn`, `down_fn`, spanning the
    /// form), checked as the identity on `rep` and bound at `t`.
    /// With `#:identity-via-rep`, `via_rep` (`TODO.md` §324): its values
    /// compare as its representation's do, a component of the module's type
    /// saying how (`keys.rs`'s `KEYS_PREFIX`). A `datatype`'s variants, its
    /// representation, a `tagcase` in the module takes apart.
    Abs { name: Sym, var: DVar, rep: TyId, up: Sym, down: Sym, up_fn: ExpId, down_fn: ExpId, via_rep: bool, datatype: bool },
    /// `(define-type d T)`: a transparent description.
    Desc { name: Sym, ty: TyId },
    /// `(define x e)` or `(define x T e)`: a value; with `infer`, `(define*
    /// f T lambda)`, the globals it reads found and put in its type.
    Val { name: Sym, ty: Option<TyId>, init: ExpId, infer: bool },
    /// `(define-rec (f T e) …)`: values that call each other.
    Rec(Vec<(Sym, TyId, ExpId)>),
}

/// One arm of a `tagcase`.
#[derive(Clone, Debug)]
pub struct Arm {
    pub tag: Sym,
    pub bind: ArmBind,
    pub body: ExpId,
}

/// What an arm binds: the value, or, when the value is a product, its
/// fields in order, `(tag (a b) body)`.
#[derive(Clone, Debug)]
pub enum ArmBind {
    Value(Sym),
    Fields(Vec<Sym>),
}

impl Arm {
    pub fn names(&self) -> Vec<Sym> {
        match &self.bind {
            ArmBind::Value(x) => vec![*x],
            ArmBind::Fields(xs) => xs.clone(),
        }
    }
}

/// A bloblet form. Field `i` is the program's `i`th field, counted from 0;
/// the object model calls it field `i + 2`, after the trailer.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum BlobletOp {
    /// `(make-bloblet bytes e …)`: a new bloblet with these fields and a
    /// suffix of `bytes` zero bytes.
    Make,
    /// `(rmake-bloblet r bytes e …)`: the same, in the region `r` names.
    RMake,
    /// A sum or product, `args[1]`, made in the place `args[0]` names, at
    /// its frozen data's region, `(acyclic p)`: what `(placing-in p e)`
    /// makes of each construction it places (`Parser::placed`;
    /// `docs/fx26.md`, "Sums and products in a place"). No form of the
    /// program's: it is written `placed` where an expression is printed.
    Placed,
    /// The same, made as a field of one so made (`placed-field`): in the
    /// heap if the type it is checked against is the heap's (`acyclic`, a
    /// type with no `#:at`), as `Datum::InHeap` says; else in the place.
    PlacedField,
    /// `(bloblet-ref b i)`.
    Ref(usize),
    /// `(bloblet-set! b i e)`.
    Set(usize),
    /// `(bloblet-freeze b)`: the same bloblet, its fields frozen.
    Freeze,
    /// `(bloblet-byte b i)`.
    Byte,
    /// `(bloblet-set-byte! b i n)`.
    SetByte,
    /// `(bloblet-bytes b)`: how many bytes the suffix has.
    Bytes,
    /// `(blobref-at b off)`: a `blobref` to byte `off` of bloblet `b`'s
    /// suffix, of the flat the type it is checked against says (`TODO.md`
    /// §77).
    RefAt,
    /// `(blobref+ r d)`: `d` bytes along, of the flat the type it is checked
    /// against says.
    RefAdd,
    /// `(blobref-owner r)`: the bloblet it points into.
    RefOwner,
    /// `(blobref-offset r)`: the byte it points at.
    RefOffset,
    /// `(blobref-get r)`: the scalar it points at, as a value.
    RefGet,
    /// `(blobref-set! r v)`.
    RefSet,
    /// `(blobref-index r i)`: element `i` of the flat array it points at.
    RefIndex,
    /// `(blobref-length r)`: the length of the flat array it points at, a
    /// `(nat n)` of its length `n` (`TODO.md` §77).
    RefLength,
    /// `(blobref-variant! r 'l)`: the flat sum it points at made variant
    /// `l`, a literal; a blobref to its variant.
    RefVariant,
}

impl BlobletOp {
    pub const NAMES: &[&str] =
        &["make-bloblet", "rmake-bloblet", "bloblet-ref", "bloblet-set!", "bloblet-freeze", "bloblet-byte", "bloblet-set-byte!", "bloblet-bytes",
          "blobref-at", "blobref+", "blobref-get", "blobref-set!", "blobref-index", "blobref-length", "blobref-variant!"];
}

#[derive(Default)]
pub struct Arena {
    tys: Vec<Ty>,
    exps: Vec<(Span, Exp)>,
    /// Names of description variables, for printing.
    dvar_names: Vec<Sym>,
    /// Whether each description variable is a place.
    dvar_places: Vec<bool>,
    /// Which description variables are of kind `data`.
    dvar_data: Vec<bool>,
    /// Each region binder's bound, if it has one: `(r region p)`, a region
    /// that won't outlive `p` (`docs/research/places-and-regions.md`).
    dvar_bounds: Vec<Option<Region>>,
    /// Each effect binder's bound, if it has one: `(e effect (within E))`,
    /// an effect `e` is within wherever it is bound (`TODO.md` §226).
    dvar_effect_bounds: Vec<Option<Effect>>,
    /// Region binders that alias no other region in their scope: a
    /// `(r region distinct)` binder, or a `letregion`'s fresh region
    /// (`docs/research/region-anti-aliasing.md`, variant (C)).
    dvar_distinct: Vec<bool>,
    /// Each type binder's or abstract type's `#:show "…"` (`TODO.md` §359):
    /// how a value of it prints, `#<…>`, where the type is known only as it.
    /// Part of the type: compared wherever binders are paired.
    dvar_shows: Vec<Option<String>>,
    /// The region and place variables bound around each one's binder, which
    /// it won't outlive: the order of lifetimes, by nesting.
    dvar_outer: Vec<Vec<DVar>>,
    /// Each description variable's kind, as `dvar_of` was told it.
    dvar_kinds: Vec<Kind>,
    /// The arrow kinds, interned: `Kind::Arrow(n)` is the `n`th, its
    /// parameters' kinds and its result's.
    arrows: Vec<(Vec<Kind>, Kind)>,
    /// The effect applications, interned.
    pub effect_apps: EffectApps,
    /// What `with`s and the forms that open a module read and are held to
    /// (`WithTables`), out of line: the arena is moved whole.
    pub withs: Box<WithTables>,
    /// The generative types a frozen one of which is a base type, by
    /// number, and that type's name, once known: `(stringof const)` (or
    /// `acyclic`, its finite subregion) is made as `string` itself, the one
    /// type (`check::STRINGOF`), and `(bytevectorof const)` as `bytevector`
    /// (`check::BYTEVECTOROF`, `TODO.md` §310).
    pub frozen_bases: Vec<(u32, Sym)>,
}

/// The id of the last of `len` entries of a table of `what`: ids are 32
/// bits, and a checker's tables only grow while it lives (`TODO.md` §39),
/// so past 2^32 entries this fails, saying so, rather than wrapping round to
/// name an old entry.
pub(crate) fn last_id(len: usize, what: &str) -> u32 {
    u32::try_from(len - 1).unwrap_or_else(|_| panic!("more than 2^32 {what}: a checker's ids are 32 bits (TODO.md §39)"))
}

impl Arena {
    pub fn ty(&mut self, t: Ty) -> TyId {
        let t = match &t {
            Ty::Named { which, args } if matches!(args[..], [D::Region(Region::Frozen(None, _))]) => match self.frozen_base(*which) {
                Some(s) => Ty::Base(s),
                None => t,
            },
            _ => t,
        };
        self.tys.push(t);
        TyId(last_id(self.tys.len(), "types"))
    }

    /// The base type a frozen generative type `which` is made as, if any
    /// (`frozen_bases`).
    pub fn frozen_base(&self, which: u32) -> Option<Sym> {
        self.frozen_bases.iter().find(|(w, _)| *w == which).map(|(_, s)| *s)
    }

    /// The generative type base type `s` is the frozen one of, if any.
    pub fn base_frozen(&self, s: Sym) -> Option<u32> {
        self.frozen_bases.iter().find(|(_, b)| *b == s).map(|(w, _)| *w)
    }

    /// Follow forwarding links to the type itself.
    pub fn resolve(&self, mut id: TyId) -> TyId {
        while let Ty::Link(Some(next)) = self.tys[id.0 as usize] {
            id = next;
        }
        id
    }

    pub fn get(&self, id: TyId) -> &Ty {
        &self.tys[self.resolve(id).0 as usize]
    }

    /// The node at `id` itself, without following links.
    pub fn get_raw(&self, id: TyId) -> &Ty {
        &self.tys[id.0 as usize]
    }

    pub fn set_link(&mut self, slot: TyId, to: TyId) {
        self.tys[slot.0 as usize] = Ty::Link(Some(to));
    }

    pub fn exp(&mut self, span: Span, e: Exp) -> ExpId {
        self.exps.push((span, e));
        ExpId(last_id(self.exps.len(), "expressions"))
    }

    /// Every expression made, in order.
    pub fn exp_ids(&self) -> impl Iterator<Item = ExpId> + use<> {
        (0..self.exps.len()).map(|i| ExpId(i as u32))
    }

    /// Node `id` made `e`, its span kept: a parser rewriting what it made.
    pub fn replace_exp(&mut self, id: ExpId, e: Exp) {
        self.exps[id.0 as usize].1 = e;
    }

    /// How many expressions have been made: each `ExpId` below it is one.
    pub fn exp_count(&self) -> usize {
        self.exps.len()
    }

    pub fn exp_at(&self, id: ExpId) -> &Exp {
        &self.exps[id.0 as usize].1
    }

    pub fn span_of(&self, id: ExpId) -> Span {
        self.exps[id.0 as usize].0
    }

    pub fn dvar(&mut self, name: Sym) -> DVar {
        self.dvar_names.push(name);
        self.dvar_places.push(false);
        self.dvar_data.push(false);
        self.dvar_bounds.push(None);
        self.dvar_effect_bounds.push(None);
        self.dvar_distinct.push(false);
        self.dvar_shows.push(None);
        self.dvar_outer.push(Vec::new());
        self.dvar_kinds.push(Kind::Type);
        DVar(last_id(self.dvar_names.len(), "description variables"))
    }

    /// The arrow kind `(=> (params …) result)`, interned.
    pub fn arrow(&mut self, params: Vec<Kind>, result: Kind) -> Kind {
        let at = match self.arrows.iter().position(|(p, r)| *p == params && *r == result) {
            Some(i) => i,
            None => {
                self.arrows.push((params, result));
                self.arrows.len() - 1
            }
        };
        Kind::Arrow(at as u32)
    }

    /// An arrow kind's parameters' kinds and result's; `None` for another.
    pub fn arrow_parts(&self, k: Kind) -> Option<(&[Kind], Kind)> {
        match k {
            Kind::Arrow(n) => self.arrows.get(n as usize).map(|(p, r)| (&p[..], *r)),
            _ => None,
        }
    }

    /// The most parameters an arrow kind made here has.
    pub fn arrow_arity(&self) -> usize {
        self.arrows.iter().map(|(p, _)| p.len()).max().unwrap_or(0)
    }

    /// Description variable `v`'s kind.
    pub fn dvar_kind(&self, v: DVar) -> Kind {
        self.dvar_kinds[v.0 as usize]
    }

    /// The same, or `None` for a variable the arena did not make: a label
    /// subtyping names a pair of binders by.
    pub fn dvar_kind_known(&self, v: DVar) -> Option<Kind> {
        self.dvar_kinds.get(v.0 as usize).copied()
    }

    /// A description variable of kind `kind`.
    pub fn dvar_of(&mut self, name: Sym, kind: Kind) -> DVar {
        let v = self.dvar(name);
        self.dvar_places[v.0 as usize] = kind == Kind::Place;
        self.dvar_data[v.0 as usize] = kind == Kind::Data;
        self.dvar_kinds[v.0 as usize] = kind;
        v
    }

    /// Mark region `v` distinct: it aliases no other region in its scope.
    pub fn set_distinct(&mut self, v: DVar) {
        self.dvar_distinct[v.0 as usize] = true;
    }
    /// Whether region `v` is distinct (`set_distinct`).
    pub fn is_distinct(&self, v: DVar) -> bool {
        self.dvar_distinct.get(v.0 as usize).copied().unwrap_or(false)
    }

    /// Give type variable `v` the text it shows (`#:show`, `TODO.md` §359).
    pub fn set_show(&mut self, v: DVar, s: String) {
        self.dvar_shows[v.0 as usize] = Some(s);
    }
    /// `w` made of `v` (a module's path variable of its type's abstract
    /// type, a functor call's own): what `v` shows, `w` shows.
    pub fn copy_show(&mut self, v: DVar, w: DVar) {
        if let Some(s) = self.show_of(v).map(str::to_string) {
            self.set_show(w, s);
        }
    }
    /// The text type variable `v` shows, if it was given one; none for a
    /// label a comparison made (`BinderEnv`).
    pub fn show_of(&self, v: DVar) -> Option<&str> {
        self.dvar_shows.get(v.0 as usize).and_then(|s| s.as_deref())
    }

    /// Give region binder `v` a bound: a region it won't outlive.
    pub fn set_bound(&mut self, v: DVar, b: Region) {
        self.dvar_bounds[v.0 as usize] = Some(b);
    }
    /// The bound of region binder `v`, if it has one.
    pub fn bound(&self, v: DVar) -> Option<Region> {
        self.dvar_bounds[v.0 as usize]
    }
    /// Give effect binder `v` a bound: an effect it is within.
    pub fn set_effect_bound(&mut self, v: DVar, b: Effect) {
        self.dvar_effect_bounds[v.0 as usize] = Some(b);
    }
    /// The bound of effect binder `v`, if it has one; none for a label a
    /// comparison made (`BinderEnv`).
    pub fn effect_bound(&self, v: DVar) -> Option<&Effect> {
        self.dvar_effect_bounds.get(v.0 as usize).and_then(|b| b.as_ref())
    }
    /// Record the region and place variables bound around `v`'s binder.
    pub fn set_outer(&mut self, v: DVar, outer: Vec<DVar>) {
        self.dvar_outer[v.0 as usize] = outer;
    }

    /// `a ≤ b`: region `a` won't outlive region `b`. The same; `b` a
    /// constant (which never ends: `@name`, a fresh region, `const`); `b`
    /// bound around `a`'s binder; or `a`'s bound won't outlive `b`.
    pub fn outlived(&self, a: Region, b: Region) -> bool {
        if a == b || !matches!(b, Region::Var(_)) {
            return true;
        }
        if let Region::Frozen(Some(p), _) = a {
            return self.outlived(Region::Var(p), b);
        }
        let (Region::Var(v), Region::Var(w)) = (a, b) else { return false };
        self.dvar_outer[v.0 as usize].contains(&w) || self.bound(v).is_some_and(|c| c != a && self.outlived(c, b))
    }

    /// Whether `v` is a type variable of kind `data`.
    pub fn is_data_var(&self, v: DVar) -> bool {
        self.dvar_data[v.0 as usize]
    }

    /// Whether region `r` is a place: a variable bound as one, the heap, or
    /// a constant (`@name`), whose place is the heap's (`(place-of @c)`).
    pub fn is_place(&self, r: Region) -> bool {
        matches!(r, Region::Heap | Region::Const(_)) || matches!(r, Region::Var(v) if self.dvar_places[v.0 as usize])
    }

    /// The region and place variables bound around `v`'s binder.
    pub fn outer(&self, v: DVar) -> &[DVar] {
        &self.dvar_outer[v.0 as usize]
    }

    pub fn dvar_name(&self, v: DVar) -> Sym {
        self.dvar_names[v.0 as usize]
    }

    /// How much has been allocated, to [`reset`](Self::reset) to later.
    pub fn mark(&self) -> ArenaMark {
        ArenaMark { tys: self.tys.len(), exps: self.exps.len(), dvars: self.dvar_names.len() }
    }

    /// Forget everything allocated since `mark`. Sound only if nothing older
    /// was changed to point at it since, which holds for a check that is
    /// being thrown away: links are only ever set on slots made in the same
    /// parse.
    pub fn reset(&mut self, mark: ArenaMark) {
        self.tys.truncate(mark.tys);
        self.withs.with_fallback.retain(|t, _| (t.0 as usize) < mark.tys);
        self.withs.with_applied.retain(|t, _| (t.0 as usize) < mark.tys);
        self.withs.opened.retain(|e, _| (e.0 as usize) < mark.exps);
        self.withs.shaped.retain(|e, _| (e.0 as usize) < mark.exps);
        self.withs.extended.retain(|e, _| (e.0 as usize) < mark.exps);
        self.withs.sealed.retain(|t, _| (t.0 as usize) < mark.tys);
        self.withs.read_past.retain(|e, _| (e.0 as usize) < mark.exps);
        self.exps.truncate(mark.exps);
        self.dvar_names.truncate(mark.dvars);
        self.dvar_places.truncate(mark.dvars);
        self.dvar_data.truncate(mark.dvars);
        self.dvar_bounds.truncate(mark.dvars);
        self.dvar_effect_bounds.truncate(mark.dvars);
        self.dvar_distinct.truncate(mark.dvars);
        self.dvar_shows.truncate(mark.dvars);
        self.dvar_outer.truncate(mark.dvars);
        self.dvar_kinds.truncate(mark.dvars);
    }
}

#[derive(Copy, Clone, Debug)]
pub struct ArenaMark {
    tys: usize,
    exps: usize,
    dvars: usize,
}

impl ArenaMark {
    /// The first expression id allocated after the mark.
    pub fn exps(&self) -> u32 {
        self.exps as u32
    }
    /// Whether type `t` was made before the mark, and so outlives a reset
    /// to it.
    pub fn has_ty(&self, t: TyId) -> bool {
        (t.0 as usize) < self.tys
    }
    /// Whether variable `v` was made before the mark.
    pub fn has_dvar(&self, v: DVar) -> bool {
        (v.0 as usize) < self.dvars
    }
    /// Whether expression `e` was made before the mark.
    pub fn has_exp(&self, e: ExpId) -> bool {
        (e.0 as usize) < self.exps
    }
}
