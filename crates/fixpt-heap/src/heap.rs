//! The heap: a flat word array, a Cheney semispace collector, and the
//! allocation and accessor surface everything else in `fixpt` is built on.
//!
//! # The one invariant that matters
//!
//! **A `Value` stays valid across allocation, and only across allocation.**
//!
//! Allocation never moves an existing object. When the active semispace runs
//! out, the heap *grows*, in place: each semispace has address space of its
//! own, reserved when the heap is made (`fixpt_memmgmt::Words`), so every
//! live `Value` keeps its meaning. Nothing is traced, so no root set is needed.
//!
//! Objects move only in [`Heap::collect`], which the execution engine calls at
//! its own safepoints and hands its complete root set. So the classic embedding
//! hazard — a `Value` sitting in a Rust local going stale because some
//! unrelated allocation triggered a collection — cannot arise: allocation is
//! not a safepoint.
//!
//! `--features gc-stress` makes every `collect` call actually collect (rather
//! than checking a threshold first), so the moving path is exercised on every
//! safepoint in the test suite rather than only when a heap happens to fill up.

use crate::layout;
use crate::value::{
    ObjType, TAG_BLOBLET, TAG_FORWARD, TAG_HEADER, TAG_MASK, TAG_TRAILER, Value, header_bytes, header_is_large,
    header_kind, is_extension, is_header, make_header, make_large_header,
};
use crate::{HashMap, HashSet};

mod code;
mod gensym;
mod intern;
mod regions;
mod splice;
mod symref;
pub use symref::SymbolRef;
mod tables;
mod utf8;
mod views;
mod young;

use tables::{Place, Which};
pub use code::CodePart;
pub use regions::REGION_SLOTS;

/// What a main header says, with a large header's extension read too.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Head {
    pub kind: u8,
    /// `F`, the number of tagged fields.
    pub fields: usize,
    /// `B`, the suffix length in bytes.
    pub bytes: usize,
    /// Words before the main header that belong to the object: 1 for a large
    /// header's extension, else 0.
    pub pre: usize,
    pub fields_frozen: bool,
    pub suffix_frozen: bool,
}

impl Head {
    /// Words after the main header: fields, then the suffix padded to a word.
    #[inline]
    pub fn payload_words(&self) -> usize {
        self.fields + self.bytes.div_ceil(8)
    }
    /// The whole object, extension and header included.
    #[inline]
    pub fn size(&self) -> usize {
        self.pre + 1 + self.payload_words()
    }
}

/// Read the head of the object whose main header is at `at` in `mem`.
#[inline(always)]
fn read_head(mem: &[u64], at: usize) -> Head {
    let h = mem[at];
    debug_assert!(is_header(h) && !is_extension(h), "no main header at {at}");
    let large = header_is_large(h);
    let fields = if large {
        layout::X_FIELDS.get(mem[at - 1]) as usize
    } else {
        layout::H_FIELDS.get(h) as usize
    };
    Head {
        kind: header_kind(h),
        fields,
        bytes: header_bytes(h),
        pre: large as usize,
        fields_frozen: layout::H_FIELDS_FROZEN.get(h) != 0,
        suffix_frozen: layout::H_SUFFIX_FROZEN.get(h) != 0,
    }
}

/// From a bloblet's suffix start `p` in `mem`, the index of its main header:
/// by its trailer if it has one, else by the backward scan the invariants
/// make sound (`docs/object-model.md`). A forwarding pointer at `p - 1`
/// means the collector has been here already, and is returned as `Err` with
/// its target: where the main header went, relative to to-space.
/// The next heap's [`serial`](Heap::serial).
static NEXT_SERIAL: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
/// The serials of the heaps not yet dropped: for what is kept outside a
/// heap for it (a native machine's code for its words) to be let go when
/// it is gone ([`Heap::serial_live`]).
static LIVE_SERIALS: std::sync::Mutex<Vec<u64>> = std::sync::Mutex::new(Vec::new());

/// What a weak reference to an object that died becomes.
pub const WEAK_DEAD: Value = Value::fixnum_wrapping(-1);

/// After a collection has copied everything live out of `from` (the
/// nursery, if `minor`): each of `weak` that pointed there moved on to its
/// object's new place, or, if the object was not copied, [`WEAK_DEAD`].
/// Before `from` is reused, while its forwarding pointers are there.
fn update_weak(mem: &[u64], base: usize, weak: &mut [Value], from: usize, minor: bool, large: Option<LargeMarks>) {
    for w in weak.iter_mut() {
        *w = weak_moved(mem, base, *w, from, minor, large);
    }
}

/// A full collection's large objects, a reap's or pinned: each chunk of
/// one with where its run starts (`Regions::large_of`), and the runs it
/// reached. A run it did not reach is given back after it, so a weak
/// reference into one is dead.
type LargeMarks<'a> = (&'a HashMap<usize, usize>, &'a HashSet<usize>);

/// What weak reference `w` is after the collection: where its object went,
/// [`WEAK_DEAD`] if it was not copied, or `w` itself if it is not a
/// reference or its object did not move.
fn weak_moved(mem: &[u64], base: usize, w: Value, from: usize, minor: bool, large: Option<LargeMarks>) -> Value {
    if !w.is_ref() {
        return w;
    }
    // A suffix ref: as its owner, with its offset kept.
    if w.is_suffix_ref() {
        let o = weak_moved(mem, base, Value::bloblet(w.owner() + base), from, minor, large);
        return if o == WEAK_DEAD { o } else { rebuilt(base, w, o) };
    }
    let i = w.index() - base;
    let moving = young::is_young(i) || (!minor && (from..from + MAX_SEMI_WORDS).contains(&i));
    if !moving {
        // A large object's run not reached: given back after this.
        if let Some((large_of, marks)) = large
            && (REAP_BASE..REAP_BASE + REAP_WORDS).contains(&i)
        {
            let within = if w.is_pair() { i } else { i - 1 };
            if large_of.get(&(within & !(regions::CHUNK_WORDS - 1))).is_some_and(|start| !marks.contains(start)) {
                return WEAK_DEAD;
            }
        }
        return w;
    }
    if w.is_pair() {
        let first = Value(mem[i]);
        if first.is_forward() { Value::pair(first.index() + base) } else { WEAK_DEAD }
    } else {
        match find_main(mem, i) {
            Err(new_main) => Value::bloblet(new_main + 1 + read_head(mem, new_main).fields + base),
            Ok(_) => WEAK_DEAD,
        }
    }
}

/// Suffix ref `r`, its owner now bloblet `owner`: the same offset into it.
#[inline]
fn rebuilt(base: usize, r: Value, owner: Value) -> Value {
    Value::suffix_ref(owner.index() - base, r.offset()).expect("an owner stays within the heap")
}

/// After a collection: each weak pair's car (`weak_pairs`, by main header,
/// found by the scan) moved on with its referent, or cleared to
/// [`WEAK_DEAD`].
fn update_weak_pairs(mem: &mut [u64], base: usize, weak_pairs: &[usize], from: usize, minor: bool, large: Option<LargeMarks>) {
    for &main in weak_pairs {
        mem[main + 1] = weak_moved(mem, base, Value(mem[main + 1]), from, minor, large).raw();
    }
}

#[inline(always)]
fn find_main(mem: &[u64], p: usize) -> Result<usize, usize> {
    let w = mem[p - 1];
    match w & TAG_MASK {
        TAG_FORWARD => Err(Value(w).index()),
        TAG_TRAILER => Ok(p - 1 - layout::T_DISTANCE.get(w) as usize),
        TAG_HEADER => Ok(p - 1),
        _ => {
            let mut k = p - 1;
            while mem[k] & TAG_MASK != TAG_HEADER {
                k -= 1;
            }
            Ok(k)
        }
    }
}

/// Why a bloblet operation was refused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BlobletError {
    NoSuchField(usize),
    /// Field −1 of a bloblet with a trailer is the trailer, which only the
    /// runtime writes.
    Trailer,
    FieldsFrozen,
    SuffixFrozen,
    NoSuchByte(usize),
    /// Only a value may be stored in a field: never a trailer, header or
    /// forwarding word.
    NotAValue,
    /// A suffix ref is made only into a suffix shorter than 2^27 bytes
    /// (`value::SUFFIX_OFFSET_LIMIT`).
    SuffixTooLarge(usize),
}

impl std::fmt::Display for BlobletError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            BlobletError::NoSuchField(k) => write!(f, "the bloblet has no field -{k}"),
            BlobletError::Trailer => f.write_str("field -1 is the bloblet's trailer, which only the runtime writes"),
            BlobletError::FieldsFrozen => f.write_str("the bloblet's fields are frozen"),
            BlobletError::SuffixFrozen => f.write_str("the bloblet's suffix is frozen"),
            BlobletError::NoSuchByte(i) => write!(f, "the bloblet's suffix has no byte {i}"),
            BlobletError::NotAValue => f.write_str("only a value can be stored in a field"),
            BlobletError::SuffixTooLarge(b) => {
                write!(f, "a suffix of {b} bytes is too large to point into (a suffix ref's offset is below 2^27)")
            }
        }
    }
}

/// The address the first heap a process makes is put at, if the system
/// lets it be (`TODO.md` §160): an image made of a heap here, loaded into
/// another here, has its references right as they are. 16 TiB, past
/// where the system puts what it is not told where to put, on the 47- and
/// 48-bit address spaces of x86_64 and arm64. One heap at a time has it.
#[cfg(target_pointer_width = "64")]
const FIXED_BASE: usize = 1 << 44;
#[cfg(target_pointer_width = "64")]
static FIXED_TAKEN: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Words in each semispace at startup: enough that the old space holds the
/// first major collection's budget ([`MIN_MAJOR_BUDGET`]) and a nursery's
/// promotion short of `COLLECT_THRESHOLD`, so that the threshold, a backstop,
/// does not come first. Only what is written is committed. Grows on demand;
/// never shrinks.
#[cfg(target_pointer_width = "64")]
const DEFAULT_SEMI_WORDS: usize = 1 << 23;
/// The most words a semispace may grow to: each has this much address space
/// of its own, reserved when the heap is made, so it grows in place.
#[cfg(target_pointer_width = "64")]
const MAX_SEMI_WORDS: usize = 1 << 31;
/// Past the two semispaces, the arenas' area (`regions`), as large; and
/// past that, the reaps', as large again.
#[cfg(target_pointer_width = "64")]
const ARENA_BASE: usize = 2 * MAX_SEMI_WORDS;
#[cfg(target_pointer_width = "64")]
const ARENA_WORDS: usize = 1 << 31;
#[cfg(target_pointer_width = "64")]
const REAP_BASE: usize = ARENA_BASE + ARENA_WORDS;
#[cfg(target_pointer_width = "64")]
const REAP_WORDS: usize = 1 << 31;
/// Past the reaps' area, the nursery (`young`): where a generational heap
/// allocates everything first.
#[cfg(target_pointer_width = "64")]
const NURSERY_BASE: usize = REAP_BASE + REAP_WORDS;
#[cfg(target_pointer_width = "64")]
const NURSERY_MAX: usize = 1 << 30;
/// Past the nursery, the static area (`TODO.md` §161): what an image put
/// there never moves, nor is copied, and lives as long as the heap. Two
/// halves: the immutable, whose objects refer only to what never moves (the
/// static area and the code area), which no collection scans; then the
/// mutable, whose objects are roots, scanned by their dirty cards: of the
/// card table by a minor collection, and of it and the half's own second
/// table by a major one, a card that still refers to what moves or may be
/// freed left marked in the second, its remembered set
/// (`young::scan_dirty_cards`). Before the code area, not past
/// it: a closure whose code field is at or past the code area's native part
/// is taken for native code.
#[cfg(target_pointer_width = "64")]
const STATIC_BASE: usize = NURSERY_BASE + NURSERY_MAX;
#[cfg(target_pointer_width = "64")]
const STATIC_WORDS: usize = 1 << 30;
#[cfg(target_pointer_width = "64")]
const STATIC_MUTABLE_BASE: usize = STATIC_BASE + STATIC_WORDS / 2;
/// Past the static area, the tables area (`tables`, `TODO.md` §264): the
/// globals' cells and the interned symbols an image brought, chunks that
/// never move nor are freed, a generation of their own.
#[cfg(target_pointer_width = "64")]
const TABLES_BASE: usize = STATIC_BASE + STATIC_WORDS;
#[cfg(target_pointer_width = "64")]
const TABLES_WORDS: usize = 1 << 27;
/// Last, the code area (`code`): bloblets that never move, collected by
/// marking and sweeping. Last, since native code takes a callee whose code
/// is at or past the code area's start to be native code.
#[cfg(target_pointer_width = "64")]
const CODE_BASE: usize = TABLES_BASE + TABLES_WORDS;
/// The nursery's range ends with the native convention's stack
/// (`fixpt-native`'s stack cache, `docs/research/deep-recursion.md`), which
/// the nursery never allocates into: so that frames flushed where they are
/// become objects of the nursery, which a collection moves out.
#[cfg(target_pointer_width = "64")]
const NATIVE_STACK_WORDS: usize = 1 << 26;
#[cfg(target_pointer_width = "64")]
const NATIVE_STACK_BASE: usize = NURSERY_BASE + NURSERY_MAX - NATIVE_STACK_WORDS;
#[cfg(target_pointer_width = "64")]
const CODE_WORDS: usize = 1 << 27;
/// On a 32-bit machine (WebAssembly's, `docs/web.md`), the same areas in
/// the same order, each smaller: a linear memory has at most 4 GiB, and
/// several heaps live at once (three, checking the front end). About 820 MB
/// of the memory for each heap, of which a page touches only what is
/// written: semispaces of 256 MB, as checking the front end written in
/// FX-26 keeps some 13 M words live, with a smaller budget
/// (`Heap::budget_from`). No fixed base: an image's
/// references are made for an address no heap here is at, and moved.
#[cfg(target_pointer_width = "32")]
const FIXED_BASE: usize = 1 << 30;
#[cfg(target_pointer_width = "32")]
static FIXED_TAKEN: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
#[cfg(target_pointer_width = "32")]
const DEFAULT_SEMI_WORDS: usize = 1 << 21;
#[cfg(target_pointer_width = "32")]
const MAX_SEMI_WORDS: usize = 1 << 25;
#[cfg(target_pointer_width = "32")]
const ARENA_BASE: usize = 2 * MAX_SEMI_WORDS;
#[cfg(target_pointer_width = "32")]
const ARENA_WORDS: usize = 1 << 21;
#[cfg(target_pointer_width = "32")]
const REAP_BASE: usize = ARENA_BASE + ARENA_WORDS;
#[cfg(target_pointer_width = "32")]
const REAP_WORDS: usize = 1 << 21;
#[cfg(target_pointer_width = "32")]
const NURSERY_BASE: usize = REAP_BASE + REAP_WORDS;
#[cfg(target_pointer_width = "32")]
const NURSERY_MAX: usize = 1 << 22;
#[cfg(target_pointer_width = "32")]
const STATIC_BASE: usize = NURSERY_BASE + NURSERY_MAX;
#[cfg(target_pointer_width = "32")]
const STATIC_WORDS: usize = 1 << 24;
#[cfg(target_pointer_width = "32")]
const STATIC_MUTABLE_BASE: usize = STATIC_BASE + STATIC_WORDS / 2;
#[cfg(target_pointer_width = "32")]
const TABLES_BASE: usize = STATIC_BASE + STATIC_WORDS;
#[cfg(target_pointer_width = "32")]
const TABLES_WORDS: usize = 1 << 21;
#[cfg(target_pointer_width = "32")]
const CODE_BASE: usize = TABLES_BASE + TABLES_WORDS;
#[cfg(target_pointer_width = "32")]
const NATIVE_STACK_WORDS: usize = 1 << 21;
#[cfg(target_pointer_width = "32")]
const NATIVE_STACK_BASE: usize = NURSERY_BASE + NURSERY_MAX - NATIVE_STACK_WORDS;
/// The code area's cellular half 32 MB: no native half is used here, as
/// nothing runs machine code; the front end's words are some 2 M.
#[cfg(target_pointer_width = "32")]
const CODE_WORDS: usize = 1 << 23;
/// The whole of the heap's memory, in words.
const MEM_WORDS: usize = CODE_BASE + CODE_WORDS;

/// Each 2^`GEN_SHIFT` words of the heap's memory, a chunk, are of one
/// generation (`GEN`): what the write barrier compares (Larceny's
/// `gen_no`, by chunk). Every boundary between areas whose generations or
/// flags differ is a chunk's, which the build checks below.
#[cfg(target_pointer_width = "64")]
pub(crate) const GEN_SHIFT: u32 = 27;
/// Chunks of 2 Mi words on a 32-bit machine, whose areas are smaller.
#[cfg(target_pointer_width = "32")]
pub(crate) const GEN_SHIFT: u32 = 21;
const GEN_CHUNKS: usize = MEM_WORDS >> GEN_SHIFT;
/// A chunk's generation, in a byte's low seven bits, by how rarely its
/// objects are collected (static ≫ code ≫ tables ≫ old ≫ nursery): the
/// nursery's, the old space's (the arenas' and reaps' too), the tables
/// area's (whose chunks never move nor are freed, but are scanned whole by
/// a code collection), the code area's (whose objects never move, but a
/// code collection may free), and the static area's (never collected); its
/// top bit, that it is the static area's immutable half, where nothing that
/// may move or be freed may be stored.
pub(crate) const GEN_YOUNG: u8 = 0;
pub(crate) const GEN_OLD: u8 = 1;
pub(crate) const GEN_TABLES: u8 = 2;
pub(crate) const GEN_CODE: u8 = 3;
pub(crate) const GEN_STILL: u8 = 0x7f;
pub(crate) const GEN_MASK: u8 = 0x7f;
pub(crate) const GEN_IMMUTABLE: u8 = 0x80;
/// For machine code that reads a generation (`gen_table_address`): an
/// address's shift to its byte in the biased table, and how many of that
/// byte's low bits are the generation.
pub const GEN_ADDRESS_SHIFT: u32 = GEN_SHIFT + 3;
pub const GEN_WIDTH: u32 = 7;
const _: () = assert!(GEN_MASK as u32 == (1 << GEN_WIDTH) - 1, "the generation's bits the byte's low ones");

const _: () = {
    let chunk = 1 << GEN_SHIFT;
    let bounds = [MAX_SEMI_WORDS, ARENA_BASE, REAP_BASE, NURSERY_BASE, STATIC_BASE, STATIC_MUTABLE_BASE, TABLES_BASE, CODE_BASE, MEM_WORDS];
    let mut i = 0;
    while i < bounds.len() {
        assert!(bounds[i] % chunk == 0, "an area's boundary inside a chunk of the generation table");
        i += 1;
    }
};

/// Each chunk's generation, by its place in the heap's memory: the same for
/// every heap, whose areas are where the layout above says.
static GEN: [u8; GEN_CHUNKS] = {
    let mut t = [GEN_OLD; GEN_CHUNKS];
    let mut c = 0;
    while c < GEN_CHUNKS {
        let at = c << GEN_SHIFT;
        t[c] = if at >= NURSERY_BASE && at < STATIC_BASE {
            GEN_YOUNG
        } else if at >= STATIC_BASE && at < STATIC_MUTABLE_BASE {
            GEN_STILL | GEN_IMMUTABLE
        } else if at >= CODE_BASE {
            GEN_CODE
        } else if at >= TABLES_BASE {
            GEN_TABLES
        } else if at >= STATIC_MUTABLE_BASE {
            GEN_STILL
        } else {
            GEN_OLD
        };
        c += 1;
    }
    t
};

/// The generation of word `i` of the heap's memory (`GEN`).
#[inline(always)]
pub(crate) fn gen_of(i: usize) -> u8 {
    GEN[i >> GEN_SHIFT]
}
// A suffix ref holds its owner's word index in 34 bits (`value.rs`): a
// larger reservation would corrupt them, so it fails to build instead.
const _: () = assert!((MEM_WORDS as u64) < 1u64 << crate::value::SUFFIX_OWNER_BITS);
/// The cards the write barrier may make dirty between two collections, for
/// a nursery of `words` (`Heap::card_budget`): half its words, in cards.
const fn card_budget_of(words: usize) -> i64 {
    ((words / 2) >> young::CARD_SHIFT) as i64
}
/// How many words the nursery takes before a safepoint collects it: 8 MB.
/// Measured on the front end's self-compile (`docs/performance.md`); from
/// 1M words up the times were about the same.
const DEFAULT_NURSERY_WORDS: usize = 1 << 20;

/// Collect when the active semispace is at least this full at a safepoint:
/// three quarters, as a fraction, so that the test needs no float.
const COLLECT_THRESHOLD: (usize, usize) = (3, 4);

/// Whether `words` reach `COLLECT_THRESHOLD` of `semi`: in integers, as
/// every safepoint asks it (a native call-out's among them).
#[inline(always)]
fn past_threshold(words: usize, semi: usize) -> bool {
    COLLECT_THRESHOLD.1 * words >= COLLECT_THRESHOLD.0 * semi
}
/// The heap is kept at least this many times the peak of what is live
/// after a major collection, counting every space a major collection
/// reclaims: the old space, and code a machine keeps outside the heap for
/// it ([`Heap::note_outside_code`]). So a major collection comes after
/// `LIVE_RATIO - 1` times that is allocated across them
/// ([`Heap::major_due`]), and marking and copying cost at most half a word
/// per word allocated. The code area, which a code collection alone
/// reclaims, so too by its own count ([`Heap::code_due`]).
pub const LIVE_RATIO: usize = 3;
/// The least a major collection waits for, in words allocated across those
/// spaces: 32 MB, while little is live (a session's start, loading the
/// front end's code and data, is some 2.4M words).
const MIN_MAJOR_BUDGET: usize = 1 << 22;

/// What [`Heap::map_bytes`] made of a file.
pub enum MapBytes {
    /// Its bytes, mapped: a frozen bytevector.
    Mapped(Value),
    /// Not mapped, nothing changed: the caller reads the file instead.
    Unmappable,
    /// Not mapped, nothing changed: the reaps' area has no run long enough.
    Full,
}

pub struct Heap {
    /// The two semispaces, `MAX_SEMI_WORDS` apart, and the regions' area
    /// after them, at an address that never changes: each semispace grows
    /// in place, up to that (`fixpt_memmgmt::Words`, committed by the
    /// system as it is first written).
    mem: fixpt_memmgmt::Words,
    /// Where `mem` starts, in words: a Value is an address, and names word
    /// `(address / 8) - base` of `mem`. Fixed for the heap's life.
    base: usize,
    /// Whether `mem` is at `FIXED_BASE`: given back when the heap goes.
    at_fixed: bool,
    /// The live regions, and their chunks.
    regions: regions::Regions,
    /// The code area's allocation and free blocks.
    code: code::CodeArea,
    /// The code area's read+execute view, made when the area is first
    /// used; none where the system gives none.
    /// The code area's read+execute view, made when it is first used; or
    /// why it could not be.
    code_exec: Result<fixpt_memmgmt::ExecView, String>,
    /// Base of the active semispace within `mem` — `0` or `MAX_SEMI_WORDS`.
    /// A Value's index is from the start of `mem`, whichever is active, so
    /// that where a Value points does not depend on it.
    active: usize,
    semi: usize,
    /// Next free word, from the start of `mem`: `top - active` is in use.
    top: usize,
    /// Where the static area's immutable objects end (from `STATIC_BASE`),
    /// and its mutable ones (from `STATIC_MUTABLE_BASE`).
    immutable_top: usize,
    static_top: usize,

    /// Explicit roots held by native code across a safepoint.
    roots: Vec<Value>,
    /// The uninterned symbols the Rust side holds (`SymbolRef`), each in an
    /// entry of its own (`gensym`): roots, as `roots` are; an entry no ref
    /// holds let go ([`release_unheld`](Heap::release_unheld)), free then.
    sym_handles: Vec<Option<Value>>,
    handle_free: Vec<symref::HandleIx>,
    /// Their entries, of those whose record is in the static area, which
    /// is not written (`gensym`): keyed by the symbol, which never moves.
    static_sym_handles: HashMap<u64, symref::HandleIx>,
    /// Weak references ([`weak_add`](Heap::weak_add)): each collection
    /// moves an entry on with its object, or, if the object died, clears
    /// it (to [`WEAK_DEAD`]). What a collection does not move (the code
    /// area, regions, the old space in a minor collection) is taken as
    /// alive.
    weak: Vec<Value>,
    /// The entries of `weak` released, for reuse.
    weak_free: Vec<usize>,
    /// Which heap this is, among those this process has made: for a
    /// weak reference held outside, to be read only in its own heap.
    serial: u64,
    /// While positive, [`maybe_collect`](Heap::maybe_collect) does nothing and
    /// the heap grows instead. For native code that holds `Value`s outside any
    /// root set across a call into Scheme — the macro expander, calling a
    /// transformer while its half-built program holds constants. Growing
    /// never moves anything, so those `Value`s stay valid.
    inhibited: u32,
    /// While positive, a collection is of the nursery alone, which moves
    /// nothing older; a major one due waits, and asked for is a minor one
    /// (in a heap with no nursery, none at all, the heap grows). For the
    /// Rust front end's syntax, which is tenured ([`tenure_enter`]) and
    /// held raw while it is lent, across a procedural macro's transformer
    /// (`fixpt_fx26::heap_syn`; `TODO.md` §278).
    ///
    /// [`tenure_enter`]: Heap::tenure_enter
    young_only: u32,
    /// While positive, what is allocated is in the old space, not the
    /// nursery, its cards marked as a spill's are ([`young_only_enter`]).
    ///
    /// [`young_only_enter`]: Heap::young_only_enter
    tenuring: u32,
    /// Words allocated in the old space while tenuring.
    pub words_tenured: u64,
    /// Global variable slots, indexed by a symbol's global-slot field: a
    /// table of chunks (`tables`, `TODO.md` §264).
    globals: tables::Table,
    /// Interned symbols, a table of chunks too. Position is the symbol's
    /// identity.
    symbols: tables::Table,
    /// Where an image's chunks of the two tables are (`tables`).
    tables: tables::Area,
    /// The interned symbols' places by their names, the names' texts'
    /// numbers (`fixpt_memmgmt::texts`): words a collection does not move.
    symbol_index: SymbolIndex,
    /// The names of its interned symbols, and of any other text it holds
    /// (`Value::text_numbered`; `fixpt_memmgmt::names`): its own, freed with
    /// it.
    names: fixpt_memmgmt::names::Owner,
    /// How many `SymbolRef`s pin each symbol's place (`symref`).
    pins: std::rc::Rc<symref::Pins>,
    /// The places of the symbols table freed (`Value::FREE_PLACE` there),
    /// to be given again.
    free_places: Vec<Place>,

    /// A heap string's name, gathered to look it up (`intern_string`):
    /// kept, so that a symbol found costs no allocation.
    name_buf: String,
    /// `intern_static`'s: each name's address, and its symbol's index.
    static_symbols: Vec<(u64, SymbolRef)>,
    /// The global slot holding the native adapters' shared code, once one
    /// is made (`set_adapter_code`).
    adapter_slot: Option<SymbolRef>,
    /// The count of writes a global's cell made next starts at, by its
    /// name (`plan_global_writes`): what a session plans for a definition,
    /// so that its one write leaves its stamp.
    planned_writes: HashMap<String, i64>,

    pub gc_count: u64,
    /// The stress policy, for finding rooting bugs, swept over many values
    /// so that a collection lands in every window: as well as when one is
    /// due, a collection at every `gc_every`th safepoint (a minor one, in a
    /// heap with a nursery), a major one at every `gc_major_every`th, and a
    /// code collection at every `gc_code_every`th; at a safepoint where more
    /// than one is, the one that collects most. Each a count of safepoints,
    /// 0 for none; the `gc-stress` feature starts them at 1, 4 and 16.
    pub gc_every: u64,
    pub gc_major_every: u64,
    pub gc_code_every: u64,
    safepoints: u64,
    pub words_copied: u64,
    /// Time spent collecting, in nanoseconds; and the words allocated
    /// before the last collection, and `top` after it, to count allocation.
    pub gc_nanos: u64,
    pub words_allocated: u64,
    /// Words allocated in the old space because the nursery was full
    /// between two safepoints (`Heap::bump_old`).
    pub words_spilled: u64,
    top_after_gc: usize,
    /// For the major collections' budget (`major_due`): `top` after the
    /// last; the most found live by one, across its spaces; and the code a
    /// machine keeps outside the heap for it, live as last known, and
    /// installed since the last major collection, in words.
    top_after_major: usize,
    peak_live: usize,
    outside_code: usize,
    outside_taken: usize,

    /// The nursery (`young`, `docs/research/generational-gc.md`): whether
    /// there is one; its next free word; and how many words it takes
    /// before a safepoint collects it alone.
    generational: bool,
    nursery_top: usize,
    nursery_words: usize,
    /// The cards the write barrier may yet make dirty before a minor
    /// collection is due (`TODO.md` §276): half a nursery's words of cards
    /// after each collection, one less for each card a store of a young
    /// value into an older area finds clean (`Heap::barrier_card`), so that
    /// a minor collection's scan of the remembered set costs at most about
    /// half its nursery's copy. Machine code counts by the same rule.
    card_budget: i64,
    /// Where the nursery ends, its words' most (`NATIVE_STACK_BASE`; less
    /// in a test): past it an allocation goes to the old space
    /// (`Heap::bump_old`).
    nursery_end: usize,
    /// One byte per card of 64 words of `mem`: 1 where a store may have put
    /// a young reference since the last collection (the remembered set).
    /// Native code marks it at every store, whatever it stores.
    cards: fixpt_memmgmt::Words,
    /// The second card table, of the areas older than the old space (the
    /// static area's mutable half, then the code area), one byte per card
    /// from `STATIC_MUTABLE_BASE`: 1 where a card may refer to the old space
    /// (`young::Remembered`), for a major collection; so that a minor one,
    /// which scans `cards` alone, does not scan the cards that only a major
    /// one needs.
    old_cards: fixpt_memmgmt::Words,
    /// Each field of the static area's mutable half that a store or a scan
    /// found holding code that may be freed (`young::Held::Code`): a code
    /// collection marks what each still holds, and keeps those that do; a
    /// major one keeps them, and its scan of the cards adds to them. In
    /// order, without repeats, up to `static_code_sorted`; what the barrier
    /// and the scans add since, after it, as they come.
    static_code_slots: Vec<usize>,
    static_code_sorted: usize,
    /// Words in the code area found live by the last code collection: what
    /// the next one's budget is from (`code_due`).
    code_live: usize,
    /// Whether the collection a safepoint found due collects the code area
    /// too (`collection_due`).
    due_code: bool,
    /// For each card of the semispaces, where the first object starting in
    /// it starts, plus one; 0 for none.
    crossing: fixpt_memmgmt::Words,
    /// Minor collections made, the words they copied (part of
    /// `words_copied`) and their time (part of `gc_nanos`); whether the
    /// collection due is a major one; and, under the stress policy, how
    /// many policy collections were made.
    pub minor_count: u64,
    /// One more than each image this heap was made of or had spliced in
    /// said of the heap that made it (`move_count`).
    image_moves: u64,
    /// The provenances of the places its register words hold
    /// (`crate::provenance`): a major collection lets go those none of the
    /// words it keeps hold.
    pub provenance: crate::provenance::Provenance,
    pub minor_words_copied: u64,
    pub minor_nanos: u64,
    due_major: bool,
    /// Telemetry (`docs/research/telemetry.md`, stage 1): the longest pause
    /// of each kind, in nanoseconds; the most words in use, sampled as each
    /// collection starts, which is when the heap is fullest; and whether to
    /// write a line for each collection to stderr (`FIXPT_GC_TRACE`).
    pub max_major_nanos: u64,
    pub max_minor_nanos: u64,
    pub peak_words: u64,
    /// A line on stderr for each collection (`traced`): from the start
    /// where `FIXPT_GC_TRACE` is set, for any heap, a test's too.
    pub trace: bool,
    /// Check, before each minor collection, that every young reference in
    /// the old space is on a dirty card: for tests.
    pub verify_barrier: bool,
    /// How many leaf primitives (`PrimKind::Simple`) are running, in a build
    /// with debug assertions: while one is, what runs code and a collection
    /// fail loudly (`assert_not_in_leaf`), since a leaf is called with its
    /// caller's values where they lie (`TODO.md` §261).
    #[cfg(debug_assertions)]
    leaf_primitives: u32,
}

impl Default for Heap {
    fn default() -> Self {
        Heap::new()
    }
}

impl Heap {
    pub fn new() -> Heap {
        Heap::with_semispace(DEFAULT_SEMI_WORDS)
    }

    /// A heap that is never at `FIXED_BASE`: for one that loads no image
    /// and makes none (the Rust checker's syntax, a text read aside), so
    /// that being made first it leaves that address to the heap that loads
    /// the front end's image, spliced in place there, not copied.
    pub fn unfixed() -> Heap {
        Heap::with_semispace_fixed(DEFAULT_SEMI_WORDS, false)
    }

    /// [`unfixed`](Heap::unfixed), its names `names`, made before it: for an
    /// interner of them made first (a checker's, whose syntax heap is made
    /// when first wanted).
    pub fn unfixed_with_names(names: fixpt_memmgmt::names::Owner) -> Heap {
        let mut heap = Heap::unfixed();
        assert_eq!(heap.names.count(), 0, "a heap holds no name when made");
        heap.names = names;
        heap
    }

    pub fn with_semispace(semi: usize) -> Heap {
        Heap::with_semispace_fixed(semi, true)
    }

    /// A heap of semispaces of `semi` words: at `FIXED_BASE`, if `fixed`
    /// and no other heap is.
    fn with_semispace_fixed(semi: usize, fixed: bool) -> Heap {
        let semi = semi.max(1024);
        // The first heap at once at `FIXED_BASE`, if it can be there.
        let fixed = fixed && !FIXED_TAKEN.swap(true, std::sync::atomic::Ordering::SeqCst);
        let mem = fixed.then(|| fixpt_memmgmt::Words::new_at(MEM_WORDS, FIXED_BASE)).flatten();
        let at_fixed = mem.is_some();
        if fixed && !at_fixed {
            FIXED_TAKEN.store(false, std::sync::atomic::Ordering::SeqCst);
        }
        // Elsewhere at a multiple of a chunk of the generation table, as
        // `FIXED_BASE` is: machine code finds a word's generation by its
        // address (`gen_table_address`), which is its index's only so.
        let mut mem = mem.or_else(|| fixpt_memmgmt::Words::new_aligned(MEM_WORDS, 8 << GEN_SHIFT)).expect("address space for the heap");
        assert!((mem.words().as_ptr() as usize).is_multiple_of(8 << GEN_SHIFT), "the heap at a multiple of a generation chunk");
        // Each page of the semispaces is written as a collection first
        // copies there: in 4 KiB pages, a tenth of the front end's loading
        // was the system's faults (`docs/performance.md`).
        mem.prefer_huge_pages();
        let base = mem.words().as_ptr() as usize / 8;
        // A nursery of `DEFAULT_NURSERY_WORDS`, or of `FIXPT_NURSERY` words if
        // that is set; none if it is 0.
        let nursery_words = std::env::var("FIXPT_NURSERY").ok().and_then(|n| n.parse::<usize>().ok()).unwrap_or(DEFAULT_NURSERY_WORDS);
        Heap {
            mem,
            base,
            at_fixed,
            regions: regions::Regions::new(),
            code: code::CodeArea::default(),
            code_exec: Err("the code area is not used yet".into()),
            active: 0,
            semi,
            top: 0,
            immutable_top: STATIC_BASE,
            static_top: STATIC_MUTABLE_BASE,
            roots: Vec::new(),
            sym_handles: Vec::new(),
            handle_free: Vec::new(),
            static_sym_handles: HashMap::default(),
            weak: Vec::new(),
            weak_free: Vec::new(),
            serial: {
                let s = NEXT_SERIAL.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                LIVE_SERIALS.lock().expect("not poisoned").push(s);
                s
            },
            inhibited: 0,
            young_only: 0,
            tenuring: 0,
            words_tenured: 0,
            globals: tables::Table::default(),
            symbols: tables::Table::default(),
            tables: tables::Area::default(),
            symbol_index: SymbolIndex::default(),
            names: fixpt_memmgmt::names::Owner::new(),
            name_buf: String::new(),
            static_symbols: Vec::new(),
            pins: Default::default(),
            free_places: Vec::new(),

            adapter_slot: None,
            planned_writes: HashMap::default(),
            gc_count: 0,
            gc_every: if cfg!(feature = "gc-stress") { 1 } else { 0 },
            gc_major_every: if cfg!(feature = "gc-stress") { 4 } else { 0 },
            gc_code_every: if cfg!(feature = "gc-stress") { 16 } else { 0 },
            safepoints: 0,
            words_copied: 0,
            gc_nanos: 0,
            words_allocated: 0,
            words_spilled: 0,
            top_after_gc: 0,
            top_after_major: 0,
            peak_live: 0,
            outside_code: 0,
            outside_taken: 0,
            generational: nursery_words > 0,
            nursery_top: NURSERY_BASE,
            nursery_words: nursery_words.max(1024),
            nursery_end: NATIVE_STACK_BASE,
            card_budget: card_budget_of(nursery_words.max(1024)),
            cards: fixpt_memmgmt::Words::new(young::CARDS / 8).expect("address space for the card table"),
            old_cards: fixpt_memmgmt::Words::new(young::OLDER_CARDS / 8).expect("address space for the second card table"),
            static_code_slots: Vec::new(),
            static_code_sorted: 0,
            code_live: 0,
            due_code: false,
            crossing: fixpt_memmgmt::Words::new(young::CARDS / 8).expect("address space for the crossing map"),
            minor_count: 0,
            image_moves: 0,
            provenance: crate::provenance::Provenance::default(),
            minor_words_copied: 0,
            minor_nanos: 0,
            max_major_nanos: 0,
            max_minor_nanos: 0,
            peak_words: 0,
            trace: std::env::var_os("FIXPT_GC_TRACE").is_some(),
            due_major: false,
            verify_barrier: std::env::var("FIXPT_VERIFY_BARRIER").is_ok_and(|v| v == "1"),
            #[cfg(debug_assertions)]
            leaf_primitives: 0,
        }
    }

    // ------------------------------------------------------------------ stats
    /// Live words in the active semispace, and in the nursery.
    #[inline]
    pub fn used(&self) -> usize {
        self.top - self.active + (self.nursery_top - NURSERY_BASE)
    }

    /// Whether `v` refers to an object in the static area (`TODO.md` §161),
    /// which never moves.
    pub fn is_static(&self, v: Value) -> bool {
        v.is_ref() && in_static(if v.is_suffix_ref() { v.owner() } else { v.index() - self.base })
    }

    /// Words in the static area: live as long as the heap, and never
    /// copied, so counted apart from [`used`](Heap::used).
    pub fn static_words(&self) -> usize {
        self.immutable_top - STATIC_BASE + self.static_top - STATIC_MUTABLE_BASE
    }

    /// Words in the static area's immutable half.
    pub fn immutable_words(&self) -> usize {
        self.immutable_top - STATIC_BASE
    }

    /// That nothing in the static area's immutable half refers to what may
    /// move or be freed (`TODO.md` §161): what a collection relies on, never
    /// scanning it. For `verify`, and for barrier verification, which a
    /// store of native code's (which marks cards only) could break.
    pub fn verify_immutable(&self) -> Result<(), String> {
        let (mut found, r) = (None, self.remembered());
        each_field(&self.mem.words()[STATIC_BASE..self.immutable_top], STATIC_BASE, |at, v| {
            if found.is_none() && r.holds(self.base, v) {
                found = Some(format!("word {at}, in the static area's immutable half, refers to {v:?}, which may move or be freed"));
            }
        });
        found.map_or(Ok(()), Err)
    }
    #[inline]
    pub fn capacity(&self) -> usize {
        self.semi
    }
    #[inline]
    pub fn symbol_count(&self) -> usize {
        self.symbols.len - self.free_places.len()
    }
    #[inline]
    pub fn global_count(&self) -> usize {
        self.globals.len
    }

    // ------------------------------------------------------------ raw word I/O
    #[inline(always)]
    pub(crate) fn word(&self, rel: usize) -> u64 {
        self.mem.words()[rel]
    }
    #[inline]
    fn set_word(&mut self, rel: usize, w: u64) {
        self.mem.words_mut()[rel] = w;
    }

    /// Whether this heap may hold `v` (`TODO.md` §293): no reference, or a
    /// reference to a word of its memory. A suffix ref's owner is a word
    /// index of whichever heap reads it, so another heap's cannot be told
    /// apart by where it points: only one whose owner is no bloblet of this
    /// heap's whose suffix covers it is caught.
    pub fn may_hold(&self, v: Value) -> bool {
        if !v.is_ref() {
            return true;
        }
        if v.is_suffix_ref() {
            return self.check_ref(v, 0).is_ok();
        }
        v.index().wrapping_sub(self.base) < MEM_WORDS
    }

    /// [`may_hold`](Heap::may_hold), in a debug build: where a value enters
    /// the heap, a store, a constructor's fields, a root.
    #[inline(always)]
    fn debug_held(&self, v: Value) {
        if cfg!(debug_assertions) && !self.may_hold(v) {
            another_heaps_stored(v, self.base);
        }
        // A text is a symbol's name alone, which the heap writes itself: so
        // that the names a collection keeps are its symbols' (`weaken_symbols`).
        debug_assert!(!v.is_text() && v != Value::FREE_PLACE, "{v:?} stored: a text or a free place is a symbol table's alone");
    }
    #[inline(always)]
    pub fn slot(&self, rel: usize) -> Value {
        Value(self.word(rel))
    }
    /// A value stored into word `rel` of an object, with the write barrier
    /// (`TODO.md` §276) in its two parts, as every machine splits it: the
    /// test made in line ([`barrier_needs_heap`](Heap::barrier_needs_heap),
    /// which machine code makes as its own, `fixpt_native::x86_64::stored`),
    /// and, where it says so, the rest, out of line
    /// ([`barrier_slow`](Heap::barrier_slow), where machine code calls in).
    #[inline(always)]
    pub fn set_slot(&mut self, rel: usize, v: Value) {
        self.debug_held(v);
        self.store_barriered(rel, v);
    }

    /// `v` stored at word `rel`, through the write barrier, `v` not checked
    /// (`debug_held`): for what the heap alone writes, a symbol's name (a
    /// text), a free place's mark. Every store over a word of an object's
    /// goes through here, an immediate's too: a barrier may need what it
    /// overwrites (a snapshot at the beginning would record the old value
    /// if it was a reference), not only what it stores.
    #[inline(always)]
    pub(crate) fn store_barriered(&mut self, rel: usize, v: Value) {
        self.set_word(rel, v.raw());
        if self.barrier_needs_heap(rel, v) {
            self.barrier_slow(rel, v);
        }
    }

    /// The write barrier's test, made in line, the same on every machine:
    /// whether a store of `v` at word `rel` needs more than the store. Not
    /// where the place is young (most are: what was just made); nor where
    /// `v` is no reference, or a pair's or a bloblet's no younger than the
    /// place, each generation a byte of the table (`GEN`), its low seven
    /// bits; nor where `v` is young and the place's card is dirty already.
    /// A suffix ref's generation is its owner's, which the heap finds, so it
    /// always needs the rest. (A place in the static area's immutable half,
    /// whose card nothing marks, reaches the rest whenever it would matter.)
    #[inline(always)]
    fn barrier_needs_heap(&self, rel: usize, v: Value) -> bool {
        let to = gen_of(rel) & GEN_MASK;
        if to == GEN_YOUNG || !v.is_ref() {
            return false;
        }
        if v.is_suffix_ref() {
            return true;
        }
        let from = gen_of(self.ix(v)) & GEN_MASK;
        to > from && (from != GEN_YOUNG || !self.card_dirty(rel))
    }

    /// The write barrier's rest, out of line, where every machine's test
    /// sends a store (machine code by `barrier_store`, which stores `v`
    /// first): by the place's generation and the value's, a card marked and
    /// the budget taken from (`barrier_card`), the second table's card, the
    /// static code slots, or an immutable place checked (`older_to_younger`).
    /// Its precondition, that the test said so: in a build with debug
    /// assertions, checked, so that a machine whose test is not the heap's
    /// is caught at its first store.
    #[inline(never)]
    fn barrier_slow(&mut self, rel: usize, v: Value) {
        debug_assert!(self.barrier_needs_heap(rel, v), "the barrier's rest reached where its test says nothing is needed: word {rel}, {v:?}");
        let (to, from) = (gen_of(rel), gen_of(self.ref_ix(v)));
        if to & GEN_MASK > from & GEN_MASK {
            self.older_to_younger(rel, to, from, v);
        }
    }

    /// For machine code whose write barrier's test sent a store to the heap
    /// (`TODO.md` §276; `fixpt_native`'s `barrier_store`): `v` stored at the
    /// word at address `at`, in bytes, and the barrier's rest. Its
    /// precondition, [`barrier_slow`](Heap::barrier_slow)'s: the machine's
    /// test, the heap's, said so.
    pub fn store_at_address(&mut self, at: u64, v: Value) {
        self.debug_held(v);
        let rel = (at / 8) as usize - self.base;
        self.set_word(rel, v.raw());
        self.barrier_slow(rel, v);
    }

    /// For a barrier's check (`TODO.md` §347, `fixpt_native`'s
    /// `barrier_check`): whether `v` stored at the word at address `at`, in
    /// bytes, needs the barrier's rest, by the heap's own test, which every
    /// barrier's test in line must agree with where it says none is needed.
    pub fn needs_barrier_at(&self, at: u64, v: Value) -> bool {
        self.barrier_needs_heap((at / 8) as usize - self.base, v)
    }

    /// For machine code whose barrier calls a routine before the store
    /// (`TODO.md` §347; `fixpt_native`'s `barrier_remember`): the
    /// barrier's rest for `v` about to be stored at the word at address
    /// `at`, in bytes, which marks only by the place and `v`, never by
    /// what the word holds, so that the store may follow. Its precondition
    /// is [`store_at_address`](Heap::store_at_address)'s.
    pub fn remember_at_address(&mut self, at: u64, v: Value) {
        self.debug_held(v);
        let rel = (at / 8) as usize - self.base;
        self.barrier_slow(rel, v);
    }

    /// The barrier's rest of `v`, of generation `from`, at word `rel`, of
    /// the older generation `to`: what it does by them.
    #[inline(always)]
    fn older_to_younger(&mut self, rel: usize, to: u8, from: u8, v: Value) {
        // What is immutable and static refers only to what never moves and
        // is never freed: the static area, and code an image brought.
        if to & GEN_IMMUTABLE != 0 {
            if self.remembered().holds(self.base, v) {
                moving_into_immutable(rel, v);
            }
            return;
        }
        // A young object referred to from older: its card, for a minor
        // collection. Code referred to from the static area's mutable half:
        // the field, among the slots, for a code collection. Anything else
        // (of the old space, from the static area or the code area): its
        // card in the second table, for a major one (`TODO.md` §161 step
        // 5). (No mark for a young object in a heap with no nursery: none
        // is there.)
        match from & GEN_MASK {
            GEN_YOUNG if self.generational => self.barrier_card(rel),
            GEN_YOUNG => {}
            GEN_CODE => self.remember_static_code(rel),
            _ => self.mark_old_card(rel),
        }
    }

    /// For machine code that tests generations itself: the generation
    /// table's address (`GEN`), biased so that the byte for the word at
    /// address `a` is at this plus `a >> 30`, as the card table's is biased
    /// (`card_table_address`). No base to subtract.
    /// How far right a word's byte address shifts to its byte of the
    /// generation table (`gen_table_address`): 30 on a 64-bit machine.
    pub const GEN_TABLE_SHIFT: u32 = GEN_SHIFT + 3;

    pub fn gen_table_address(&self) -> usize {
        (GEN.as_ptr() as usize).wrapping_sub((self.base << 3) >> (GEN_SHIFT + 3))
    }

    /// Whether `v` refers to what a collection may move: none of the static
    /// area's objects, nor the code area's.
    #[inline]
    fn moves(&self, v: Value) -> bool {
        if !v.is_ref() {
            return false;
        }
        gen_of(self.ref_ix(v)) & GEN_MASK <= GEN_OLD
    }

    /// Where the heap's memory starts: word `i` of it, as the heap counts
    /// (its `top`, a region's fill), is at this address plus `8 * i`. For
    /// machine code that allocates without calling in (`fixpt-native`); a
    /// Value is an address already. Fixed for the heap's life.
    pub fn words_address(&self) -> *const u64 {
        self.mem.words().as_ptr()
    }

    /// The word of `mem` a reference names: its address, less where `mem`
    /// starts.
    #[inline(always)]
    pub(crate) fn ix(&self, v: Value) -> usize {
        debug_assert!(v.index() >= self.base, "{v:?} is not a reference into the heap");
        v.index() - self.base
    }
    /// Reference `v`'s word in the heap: a pair's cell, a bloblet's suffix
    /// start, or a suffix ref's owner's.
    #[inline]
    pub(crate) fn ref_ix(&self, v: Value) -> usize {
        if v.is_suffix_ref() { v.owner() } else { self.ix(v) }
    }
    /// A pair, or a bloblet's pointer, at word `i` of `mem`: its address.
    #[inline(always)]
    fn pair_v(&self, i: usize) -> Value {
        Value::pair(i + self.base)
    }
    #[inline(always)]
    fn blob_v(&self, i: usize) -> Value {
        Value::bloblet(i + self.base)
    }

    // ------------------------------------------------------------- allocation
    /// Reserve `n` words. Never moves anything; grows the heap if needed.
    fn bump(&mut self, n: usize) -> usize {
        if let Some(h) = self.regions.target
            && let Some(at) = self.regions.bump(h, n)
        {
            return at;
        }
        if self.generational {
            if self.tenuring > 0 {
                self.words_tenured += n as u64;
                return self.bump_old_words(n);
            }
            let at = self.nursery_top;
            if at + n > self.nursery_end {
                return self.bump_old(n);
            }
            self.nursery_top += n;
            return at;
        }
        if self.top + n > self.active + self.semi {
            self.grow(self.top - self.active + n);
        }
        let at = self.top;
        self.top += n;
        at
    }

    /// The next major collection's budget from here, `old` words live in
    /// the old space: the most found live, across the spaces a major
    /// collection reclaims, with this; and the old space room for the
    /// budget and a nursery's promotion before its threshold, so that the
    /// threshold, a backstop, does not come first.
    fn budget_from(&mut self, old: usize) {
        self.peak_live = self.peak_live.max(old + self.outside_code);
        self.top_after_major = self.top;
        let nursery = if self.generational { self.nursery_words } else { 0 };
        let need = old + self.major_budget() + nursery;
        let semi = need * COLLECT_THRESHOLD.1 / COLLECT_THRESHOLD.0 + 1;
        // On a 32-bit machine (`docs/web.md`) the budget gives way to the
        // linear memory: semispaces no larger than they may be, so long as
        // what is live and the nursery fit, and major collections sooner.
        #[cfg(target_pointer_width = "32")]
        let semi = semi.min(MAX_SEMI_WORDS.max((old + nursery) * COLLECT_THRESHOLD.1 / COLLECT_THRESHOLD.0 + 1));
        if semi > self.semi {
            self.grow(semi);
        }
    }

    /// Grow both semispaces to hold at least `need` words: in place, since
    /// each has its own address space, so nothing moves.
    fn grow(&mut self, need: usize) {
        let mut semi = self.semi;
        while semi < need {
            semi *= 2;
        }
        assert!(semi <= MAX_SEMI_WORDS, "the heap is full: it would need {need} words live, and holds at most {MAX_SEMI_WORDS}");
        self.semi = semi;
    }

    /// Allocate an object with `len` payload words, all initialised to `fill`.
    ///
    /// These are the older, header-pointed objects. Each is laid out as a
    /// bloblet, but its pointer (tag `object`) points at the header rather
    /// than the suffix. A traced type's payload is `len` fields, and a raw
    /// type's is `8 * len` suffix bytes. Either way the payload starts one
    /// word after the main header, which is all the accessors below rely on.
    pub fn alloc(&mut self, ty: ObjType, len: usize, fill: Value) -> Value {
        if ty.payload_is_scanned() {
            self.debug_held(fill);
        }
        let (fields, bytes) = if ty.payload_is_scanned() { (len, 0) } else { (0, len * 8) };
        assert!(bytes as u64 <= layout::H_BYTES.max(), "an object's suffix is limited to 4 GiB");
        if fields == 0 {
            // Raw data — a string, a bytevector, a number's bits — is a bloblet
            // with no fields, all suffix. Pointed at its suffix, its words are
            // at `p + i`, and its header is the word just before.
            let main = self.put_header(ty as u8, 0, bytes);
            for i in 0..len {
                self.set_word(main + 1 + i, fill.raw());
            }
            return self.blob_v(main + 1);
        }
        // An object with fields gets a trailer, so that from its pointer the
        // header is one load away whatever its size; the trailer is not part
        // of what `obj_len` counts.
        let main = self.put_header(ty as u8, fields + 1, 0);
        for i in 0..len {
            self.set_word(main + 1 + i, fill.raw());
        }
        self.set_word(main + 1 + len, Self::trailer_word(len + 1));
        self.blob_v(main + 2 + len)
    }

    /// Reserve an object of `fields` fields and `bytes` suffix bytes and write
    /// its header, with an extension word first if `fields` needs one.
    /// Returns the main header's index. The payload is left as it was.
    fn put_header(&mut self, kind: u8, fields: usize, bytes: usize) -> usize {
        let payload = fields + bytes.div_ceil(8);
        if fields as u64 > layout::H_FIELDS.max() {
            let at = self.bump(payload + 2);
            let (x, h) = make_large_header(kind, fields, bytes);
            self.set_word(at, x);
            self.set_word(at + 1, h);
            at + 1
        } else {
            let at = self.bump(payload + 1);
            self.set_word(at, make_header(kind, fields, bytes));
            at
        }
    }

    pub fn cons(&mut self, car: Value, cdr: Value) -> Value {
        self.debug_held(car);
        self.debug_held(cdr);
        let at = self.bump(2);
        self.set_word(at, car.raw());
        self.set_word(at + 1, cdr.raw());
        self.pair_v(at)
    }

    // -------------------------------------------------------------- accessors
    #[inline(always)]
    pub fn car(&self, p: Value) -> Value {
        debug_assert!(p.is_pair());
        self.slot(self.ix(p))
    }
    #[inline(always)]
    pub fn cdr(&self, p: Value) -> Value {
        debug_assert!(p.is_pair());
        self.slot(self.ix(p) + 1)
    }
    #[inline]
    pub fn set_car(&mut self, p: Value, v: Value) {
        debug_assert!(p.is_pair());
        self.set_slot(self.ix(p), v);
    }
    #[inline]
    pub fn set_cdr(&mut self, p: Value, v: Value) {
        debug_assert!(p.is_pair());
        self.set_slot(self.ix(p) + 1, v);
    }

    #[inline]
    fn header_of(&self, o: Value) -> u64 {
        let h = self.word(self.main_of(o));
        debug_assert!(is_header(h), "object {o:?} does not lead to a header");
        h
    }

    /// The main header's index, relative to the active space, for either
    /// kind of object pointer: an older one points at it, a bloblet pointer
    /// at the suffix after the fields.
    #[inline(always)]
    fn main_of(&self, o: Value) -> usize {
        debug_assert!(o.is_bloblet(), "{o:?} is not an object");
        // The common case, inline: a trailer just before the suffix says how
        // far back the header is.
        let p = self.ix(o);
        let w = self.word(p - 1);
        if w & TAG_MASK == TAG_TRAILER {
            return p - 1 - layout::T_DISTANCE.get(w) as usize;
        }
        self.bloblet_main_cold(o)
    }

    /// A bloblet without a trailer: its header is just before the suffix (no
    /// fields) or found by the backward scan. Out of line, since the
    /// accessors' common case is a trailer.
    #[cold]
    #[inline(never)]
    fn bloblet_main_cold(&self, o: Value) -> usize {
        self.bloblet_main(o)
    }

    /// Where an object's payload starts: its first field, or for a bloblet
    /// with no fields, its suffix. For a bloblet with no fields that is the
    /// pointer itself, so its raw words are reached without a header read.
    #[inline]
    fn payload_base(&self, o: Value) -> usize {
        self.main_of(o) + 1
    }
    /// The type of a heap object. `None` for anything that is not an object.
    pub fn obj_type(&self, v: Value) -> Option<ObjType> {
        if !v.is_bloblet() {
            return None;
        }
        ObjType::from_code(header_kind(self.header_of(v)) as u16)
    }

    /// Field `j` of an object `alloc` made with `n` fields, read at its fixed
    /// offset from the pointer: `alloc` lays the fields out in order with a
    /// trailer after them, so field `j` is at `n + 1 - j`. One load, with no
    /// look at the trailer; for accessors of fixed-shape objects.
    #[inline]
    fn fixed(&self, o: Value, n: usize, j: usize) -> Value {
        debug_assert!(self.obj_len(o) == n, "{o:?} does not have {n} fields");
        self.slot(self.ix(o) - (n + 1 - j))
    }

    #[inline]
    fn set_fixed(&mut self, o: Value, n: usize, j: usize, v: Value) {
        debug_assert!(self.obj_len(o) == n, "{o:?} does not have {n} fields");
        self.set_slot(self.ix(o) - (n + 1 - j), v)
    }
    #[inline(always)]
    pub fn is_a(&self, v: Value, ty: ObjType) -> bool {
        self.obj_type(v) == Some(ty)
    }
    /// Payload length in words.
    #[inline]
    pub fn obj_len(&self, o: Value) -> usize {
        let words = read_head(self.mem.words(), self.main_of(o)).payload_words();
        // A trailer is the runtime's, not part of the object's contents.
        if o.is_bloblet() && self.word(self.ix(o) - 1) & TAG_MASK == TAG_TRAILER { words - 1 } else { words }
    }
    #[inline]
    pub fn obj_ref(&self, o: Value, i: usize) -> Value {
        debug_assert!(i < self.obj_len(o), "payload index {i} out of range");
        self.slot(self.payload_base(o) + i)
    }
    #[inline]
    pub fn obj_set(&mut self, o: Value, i: usize, v: Value) {
        debug_assert!(i < self.obj_len(o), "payload index {i} out of range");
        let at = self.payload_base(o) + i;
        self.set_slot(at, v);
    }
    #[inline]
    fn obj_word(&self, o: Value, i: usize) -> u64 {
        self.word(self.payload_base(o) + i)
    }
    /// Raw bits into payload word `i` of an object the collector does not
    /// trace into (a flonum's bits, a bignum's limbs): no write barrier,
    /// since the bits are no value, though they may look like a reference.
    #[inline]
    pub fn obj_set_word(&mut self, o: Value, i: usize, w: u64) {
        debug_assert!(i < self.obj_len(o), "payload index {i} out of range");
        debug_assert!(self.obj_type(o).is_some_and(|t| !t.payload_is_scanned()), "{o:?}'s payload is traced");
        let at = self.payload_base(o) + i;
        self.set_word(at, w)
    }

    // ------------------------------------------------------------ constructors
    pub fn make_vector(&mut self, len: usize, fill: Value) -> Value {
        self.alloc(ObjType::Vector, len, fill)
    }

    pub fn vector_from(&mut self, items: &[Value]) -> Value {
        self.vector_with(items.len(), |i| items[i])
    }

    /// A vector of `n` elements, element `i` being `f(i)`: for filling one
    /// from somewhere that is not a slice, without making one first.
    pub fn vector_with(&mut self, n: usize, mut f: impl FnMut(usize) -> Value) -> Value {
        // Laid out as `alloc` lays out a vector, each element written once.
        // A store into an object this new needs no barrier, as `cons`'s
        // need none: it is not in the old space unless the heap has no
        // nursery, and then no cards.
        let main = self.put_header(ObjType::Vector as u8, n + 1, 0);
        for i in 0..n {
            let w = f(i).raw();
            self.set_word(main + 1 + i, w);
        }
        self.set_word(main + 1 + n, Self::trailer_word(n + 1));
        self.blob_v(main + 2 + n)
    }

    /// A native frame (`layout` kind `native-frame`) of `fields` fields,
    /// each `f(i)` from the first (the next frame out) on, a trailer, and
    /// `raw`, its raw words, as its suffix: a frame of the stack cache
    /// copied into the heap (`fixpt-native`). The trailer, which a frame
    /// flushed in place has no room for, finds the header for each walk of
    /// the chain.
    pub fn native_frame_with(&mut self, fields: usize, raw: &[u64], mut f: impl FnMut(usize) -> Value) -> Value {
        // As `vector_with`: a store into an object this new needs no barrier.
        let main = self.put_header(const { layout::kind("native-frame") }, fields + 1, 8 * raw.len());
        for i in 0..fields {
            let w = f(i).raw();
            self.set_word(main + 1 + i, w);
        }
        self.set_word(main + 1 + fields, Self::trailer_word(fields + 1));
        for (i, &w) in raw.iter().enumerate() {
            self.set_word(main + 2 + fields + i, w);
        }
        self.blob_v(main + 2 + fields)
    }

    /// Native frame `v`'s fields (its trailer, if any, left out) and its
    /// raw words, its suffix.
    pub fn native_frame_parts(&self, v: Value) -> (&[u64], &[u64]) {
        self.native_frame_parts_after(v, 0)
    }

    /// [`native_frame_parts`](Self::native_frame_parts), its header looked
    /// for first at address `after`: where the frame before it in a chain
    /// ends, which is where it starts when the two lie in order (flushed
    /// together, or the second copied by the scan of the first, its link
    /// its first field: about half of `merge`'s). Taken only where `after` is an
    /// object's start, in a space whose objects lie end to end (the old
    /// space and the nursery below their tops, the native stack), and holds
    /// a frame's header whose suffix starts at `v`: so `v`'s own.
    pub fn native_frame_parts_after(&self, v: Value, after: u64) -> (&[u64], &[u64]) {
        let p = self.ix(v);
        let at = (after.wrapping_sub(self.mem.words().as_ptr() as u64) / 8) as usize;
        let dense = (self.active..self.top).contains(&at)
            || (NURSERY_BASE..self.nursery_top).contains(&at)
            || (NATIVE_STACK_BASE..NATIVE_STACK_BASE + NATIVE_STACK_WORDS).contains(&at);
        let main = match self.mem.words().get(at) {
            Some(&h) if dense && at < p && is_header(h) && !is_extension(h) && !header_is_large(h)
                && header_kind(h) == const { layout::kind("native-frame") }
                && at + 1 + layout::H_FIELDS.get(h) as usize == p => at,
            _ => self.main_of(v),
        };
        let head = read_head(self.mem.words(), main);
        let p = self.ix(v);
        let fields = p - main - 1 - (self.word(p - 1) & TAG_MASK == TAG_TRAILER) as usize;
        let words = self.mem.words();
        (&words[main + 1..main + 1 + fields], &words[p..p + head.bytes / 8])
    }

    /// A native frame made where its words are, on the native stack: its
    /// header written at address `at`, its `fields` fields (written already,
    /// as values) after it, and its `raw` raw words, its suffix: no trailer,
    /// which a frame on the stack has no room for (each word of a frame
    /// counts against the stack cache). An object of the nursery, which the
    /// next collection moves out: a frame flushed where it is.
    pub fn native_frame_in_place(&mut self, at: u64, fields: usize, raw: usize) -> Value {
        let main = ((at - self.mem.words().as_ptr() as u64) / 8) as usize;
        assert!((NATIVE_STACK_BASE..NATIVE_STACK_BASE + NATIVE_STACK_WORDS).contains(&main), "on the native stack");
        self.set_word(main, make_header(const { layout::kind("native-frame") }, fields, 8 * raw));
        self.blob_v(main + 1 + fields)
    }

    /// The native convention's stack: the addresses of its lowest word and
    /// one past its highest, at the nursery's top (`NATIVE_STACK_WORDS`).
    pub fn native_stack(&self) -> (u64, u64) {
        let at = |i: usize| self.mem.words().as_ptr() as u64 + 8 * i as u64;
        (at(NATIVE_STACK_BASE), at(NATIVE_STACK_BASE + NATIVE_STACK_WORDS))
    }

    /// A collection now: of the nursery alone if there is one, else of
    /// everything.
    pub fn collect_young(&mut self, extra_roots: &mut [&mut [Value]]) {
        if self.generational {
            self.collect_minor(extra_roots);
        } else {
            self.collect(extra_roots);
        }
    }

    /// Object `o`'s payload words, as they are: for copying many at once.
    pub fn obj_words(&self, o: Value) -> &[u64] {
        let base = self.payload_base(o);
        &self.mem.words()[base..base + self.obj_len(o)]
    }

    /// An object's payload, in order, with its base found once.
    pub fn obj_iter(&self, o: Value) -> impl Iterator<Item = Value> + '_ {
        let base = self.payload_base(o);
        (0..self.obj_len(o)).map(move |i| self.slot(base + i))
    }

    pub fn list_from(&mut self, items: &[Value]) -> Value {
        let mut acc = Value::NULL;
        for x in items.iter().rev() {
            acc = self.cons(*x, acc);
        }
        acc
    }

    /// Collect a proper list into a `Vec`. Returns `None` for an improper list.
    /// A proper list's elements, or `None` if it is improper or cyclic (the
    /// hare, `v`, meets the tortoise, which moves every other step).
    /// The length of `v` if it is a proper list: none for one that ends
    /// otherwise, or is cyclic (found as `list_to_vec` finds it), with
    /// nothing made.
    pub fn list_len(&self, mut v: Value) -> Option<usize> {
        let (mut n, mut slow) = (0, v);
        while v.is_pair() {
            n += 1;
            v = self.cdr(v);
            if n % 2 == 0 {
                slow = self.cdr(slow);
                if slow == v && v.is_pair() {
                    return None;
                }
            }
        }
        v.is_null().then_some(n)
    }

    pub fn list_to_vec(&self, mut v: Value) -> Option<Vec<Value>> {
        let mut out = Vec::new();
        let mut slow = v;
        while v.is_pair() {
            out.push(self.car(v));
            v = self.cdr(v);
            if out.len() % 2 == 0 {
                slow = self.cdr(slow);
                if slow == v && v.is_pair() {
                    return None;
                }
            }
        }
        if v.is_null() { Some(out) } else { None }
    }

    pub fn make_flonum(&mut self, x: f64) -> Value {
        let o = self.alloc(ObjType::Flonum, 1, Value::fixnum(0));
        self.obj_set_word(o, 0, x.to_bits());
        o
    }
    pub fn flonum_value(&self, o: Value) -> f64 {
        debug_assert!(self.is_a(o, ObjType::Flonum));
        f64::from_bits(self.obj_word(o, 0))
    }

    /// Strings are UTF-32 internally, two code points per word, so `string-ref`
    /// is O(1). UTF-8 would make the obvious character loop quadratic.
    pub fn make_string(&mut self, s: &str) -> Value {
        let mut cs = s.chars();
        self.string_with(s.chars().count(), |_, _| cs.next().expect("counted") as u32)
    }

    pub fn string_from_chars(&mut self, chars: &[char]) -> Value {
        self.string_with(chars.len(), |_, k| chars[k] as u32)
    }

    /// A string of `n` code points, the `k`th `point(heap, k)`, asked in
    /// order, written two to a word: nothing gathered first (`TODO.md`
    /// §126: strings through Rust's vectors were a fifth of the
    /// allocations loading kayak's compiler). `point` may read the heap;
    /// allocation never collects, so what it reads stays where it is.
    pub fn string_with(&mut self, n: usize, mut point: impl FnMut(&Heap, usize) -> u32) -> Value {
        let o = self.alloc(ObjType::String, 1 + n.div_ceil(2), Value::fixnum(0));
        let base = self.payload_base(o);
        self.set_word(base, n as u64);
        for k in 0..n.div_ceil(2) {
            let lo = point(self, 2 * k) as u64;
            let hi = if 2 * k + 1 < n { (point(self, 2 * k + 1) as u64) << 32 } else { 0 };
            self.set_word(base + 1 + k, lo | hi);
        }
        o
    }

    /// Code point `i` of string `o`.
    #[inline]
    pub fn string_point(&self, o: Value, i: usize) -> u32 {
        let w = self.obj_word(o, 1 + i / 2);
        if i.is_multiple_of(2) { w as u32 } else { (w >> 32) as u32 }
    }

    /// Code points `start` to `end` of string `o`, a new string.
    pub fn substring(&mut self, o: Value, start: usize, end: usize) -> Value {
        self.string_with(end - start, |h, k| h.string_point(o, start + k))
    }

    /// Where string `sub` is first found in string `s` at or past code
    /// point `from`, as a code point's index, or none (`from` past the end
    /// of `s` finds nothing; an empty `sub` is found at `from`).
    pub fn string_search(&self, s: Value, sub: Value, from: usize) -> Option<usize> {
        let (n, m) = (self.string_len(s), self.string_len(sub));
        if from > n {
            return None;
        }
        (from..=n.checked_sub(m)?).find(|&i| (0..m).all(|k| self.string_point(s, i + k) == self.string_point(sub, k)))
    }

    /// A string of code points `ps`, written a word, two of them, at a time,
    /// its body found once.
    pub fn string_from_points(&mut self, ps: &[u32]) -> Value {
        let words = 1 + ps.len().div_ceil(2);
        let o = self.alloc(ObjType::String, words, Value::fixnum(0));
        let base = self.payload_base(o);
        self.set_word(base, ps.len() as u64);
        for (k, pair) in ps.chunks(2).enumerate() {
            let hi = pair.get(1).map_or(0, |c| (*c as u64) << 32);
            self.set_word(base + 1 + k, pair[0] as u64 | hi);
        }
        o
    }

    /// The strings `parts`, one after another, as one new string, nothing
    /// gathered first. A string's code points are two to a word, the first
    /// in the low half: a part that starts at an even point is its words
    /// copied; at an odd one, its points shifted half a word, each word made
    /// of two of the part's. Allocation never collects, so `parts` stay
    /// where they are.
    pub fn string_append(&mut self, parts: &[Value]) -> Value {
        let n: usize = parts.iter().map(|p| self.string_len(*p)).sum();
        let o = self.alloc(ObjType::String, 1 + n.div_ceil(2), Value::fixnum(0));
        let base = self.payload_base(o);
        self.set_word(base, n as u64);
        let mut at = 0;
        for &p in parts {
            let pb = self.payload_base(p);
            let m = self.word(pb) as usize;
            let (src, dst) = (pb + 1, base + 1 + at / 2);
            let words = self.mem.words_mut();
            if at % 2 == 0 {
                words.copy_within(src..src + m.div_ceil(2), dst);
            } else if m > 0 {
                // Point 0 into the high half of the word begun; then point
                // 2k+1 and 2k+2 of the part make word k after it.
                let sw = m.div_ceil(2);
                words[dst] = words[dst] & 0xffff_ffff | words[src] << 32;
                for k in 0..m / 2 {
                    let next = if k + 1 < sw { words[src + k + 1] & 0xffff_ffff } else { 0 };
                    words[dst + 1 + k] = words[src + k] >> 32 | next << 32;
                }
            }
            at += m;
        }
        o
    }

    /// Whether string `o` has code point `c`, looked for where it is, two
    /// to a word, nothing copied.
    pub fn string_has(&self, o: Value, c: char) -> bool {
        let base = self.payload_base(o);
        let n = self.word(base) as usize;
        let c = c as u64;
        (0..n.div_ceil(2)).any(|k| {
            let w = self.word(base + 1 + k);
            w & 0xffff_ffff == c || (2 * k + 1 < n && w >> 32 == c)
        })
    }

    /// FNV-1a of string `o`'s code points, each as a `u64`, in the heap: the
    /// runtime's `%string-hash` before its shift, with nothing copied.
    pub fn string_fnv(&self, o: Value) -> u64 {
        let base = self.payload_base(o);
        let n = self.word(base) as usize;
        let mut h: u64 = 0xcbf2_9ce4_8422_2325;
        for i in 0..n {
            let w = self.word(base + 1 + i / 2);
            let c = if i.is_multiple_of(2) { w & 0xffff_ffff } else { w >> 32 };
            h ^= c;
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
        }
        h
    }

    /// String `o`'s code points onto `out`, its body found once.
    pub fn string_points_into(&self, o: Value, out: &mut Vec<u32>) {
        let base = self.payload_base(o);
        let n = self.word(base) as usize;
        out.reserve(n);
        for i in 0..n {
            let w = self.word(base + 1 + i / 2);
            out.push(if i.is_multiple_of(2) { w as u32 } else { (w >> 32) as u32 });
        }
    }

    #[inline]
    pub fn string_len(&self, o: Value) -> usize {
        debug_assert!(self.is_a(o, ObjType::String));
        self.obj_word(o, 0) as usize
    }
    #[inline]
    pub fn string_ref(&self, o: Value, i: usize) -> char {
        debug_assert!(i < self.string_len(o));
        let w = self.obj_word(o, 1 + i / 2);
        let half = if i.is_multiple_of(2) {
            w & 0xffff_ffff
        } else {
            w >> 32
        };
        char::from_u32(half as u32).expect("string holds valid code points")
    }
    pub fn string_set(&mut self, o: Value, i: usize, c: char) {
        debug_assert!(i < self.string_len(o));
        let wi = 1 + i / 2;
        let w = self.obj_word(o, wi);
        let w = if i.is_multiple_of(2) {
            (w & 0xffff_ffff_0000_0000) | (c as u64)
        } else {
            (w & 0x0000_0000_ffff_ffff) | ((c as u64) << 32)
        };
        self.obj_set_word(o, wi, w);
    }
    /// Strings `a` and `b` compared code point by code point, as their
    /// Rust `String`s compare (code-point order is UTF-8's byte order),
    /// with nothing copied: two code points to a word, the first low.
    pub fn string_cmp(&self, a: Value, b: Value) -> std::cmp::Ordering {
        // Each body found once, not at every word.
        let (pa, pb) = (self.payload_base(a), self.payload_base(b));
        let (n, m) = (self.word(pa) as usize, self.word(pb) as usize);
        for k in 0..n.min(m).div_ceil(2) {
            let (x, y) = (self.word(pa + 1 + k), self.word(pb + 1 + k));
            if x != y {
                // The first code point that differs, low half first; a
                // word past either string's end differs only where both
                // have characters.
                let (xl, yl) = (x & 0xffff_ffff, y & 0xffff_ffff);
                if xl != yl {
                    return xl.cmp(&yl);
                }
                if 2 * k + 1 < n.min(m) {
                    return (x >> 32).cmp(&(y >> 32));
                }
            }
        }
        n.cmp(&m)
    }

    pub fn string_to_rust(&self, o: Value) -> String {
        let mut out = String::new();
        self.string_into(o, &mut out);
        out
    }

    /// String `o`'s characters, after what `out` holds.
    pub fn string_into(&self, o: Value, out: &mut String) {
        // Its body found once, not at every code point (`string_points_into`).
        let base = self.payload_base(o);
        let n = self.word(base) as usize;
        out.reserve(n);
        for i in 0..n {
            let w = self.word(base + 1 + i / 2);
            let c = if i.is_multiple_of(2) { w as u32 } else { (w >> 32) as u32 };
            if c < 0x80 {
                out.push(c as u8 as char);
            } else {
                out.push(char::from_u32(c).expect("string holds valid code points"));
            }
        }
    }

    pub fn make_bytevector(&mut self, bytes: &[u8]) -> Value {
        let words = 1 + bytes.len().div_ceil(8);
        let o = self.alloc(ObjType::Bytevector, words, Value::fixnum(0));
        self.obj_set_word(o, 0, bytes.len() as u64);
        for (i, b) in bytes.iter().enumerate() {
            self.bytevector_set(o, i, *b);
        }
        o
    }
    /// A bytevector of `n` copies of `fill` that never moves while it lives
    /// (`TODO.md` §336, the user's B): laid out as any bytevector, so every
    /// operation on one takes it, but in a run of the reaps' chunks of its
    /// own, which a full collection marks where it is when it reaches it
    /// and gives back when it does not; a minor collection never does. For
    /// a buffer something outside the heap holds by its address (a
    /// syscall, the kernel's asynchronous I/O). Its run is at least a
    /// chunk, 64 KiB.
    pub fn make_pinned_bytevector(&mut self, n: usize, fill: u8) -> Value {
        let words = 1 + n.div_ceil(8);
        assert!(words as u64 * 8 <= layout::H_BYTES.max(), "an object's suffix is limited to 4 GiB");
        let start = self.regions.pinned_object(1 + words).unwrap_or_else(|| panic!("the reaps' area is full"));
        self.set_word(start, make_header(ObjType::Bytevector as u8, 0, words * 8));
        self.set_word(start + 1, n as u64);
        let pattern = u64::from_le_bytes([fill; 8]);
        let mem = self.mem.words_mut();
        mem[start + 2..start + 1 + words].fill(pattern);
        if n % 8 != 0 {
            // The last word's bytes past the end are 0, as `make_bytevector`
            // leaves them.
            mem[start + words] = pattern & ((1u64 << (n % 8 * 8)) - 1);
        }
        self.blob_v(start + 1)
    }

    /// The bytes of `file` as a frozen bytevector, not copied: mapped where
    /// a pinned one's would be (`TODO.md` §337, 2, `mmap-file`), privately
    /// and read-only, so that only the pages touched are read. Its run's
    /// first chunk holds its header and length in its last two words, the
    /// file mapped from the next (a page's start), a filler before them so
    /// that a collection's scan of the run starts at a header. Given back,
    /// as a pinned bytevector's run is, the run is anonymous memory again.
    /// A read past the file's end, it cut short by another program, ends
    /// the run (`fixpt_memmgmt::bus`). Unmappable where it cannot be mapped
    /// (empty, too long for a header, the table of watched ranges full): the
    /// caller reads it instead. Full where the reaps' area has no run long
    /// enough, which a full collection may give back.
    pub fn map_bytes(&mut self, file: &fixpt_memmgmt::Mapped) -> MapBytes {
        use regions::CHUNK_WORDS;
        let n = file.len();
        let data = n.div_ceil(8);
        if n == 0 || !file.can_map(file) || (1 + data) as u64 * 8 > layout::H_BYTES.max() {
            return MapBytes::Unmappable;
        }
        let Some(start) = self.regions.pinned_object(CHUNK_WORDS + data) else { return MapBytes::Full };
        let at = start + CHUNK_WORDS;
        let addr = self.mem.words().as_ptr() as usize + at * 8;
        let page = fixpt_memmgmt::reserve::probe::page();
        let watched = fixpt_memmgmt::bus::watch(addr, addr + n.div_ceil(page) * page);
        if !watched || !self.mem.map_from(at, file, file, false) {
            if watched {
                fixpt_memmgmt::bus::unwatch(addr);
            }
            let run = self.regions.pinned.pop().expect("just made");
            self.large_runs_given_back(vec![run]);
            return MapBytes::Unmappable;
        }
        self.regions.mapped.insert(start, addr);
        let filler = at - 2 - start - 1;
        self.set_word(start, make_header(layout::kind("bloblet"), 0, filler * 8));
        let header = layout::H_SUFFIX_FROZEN.put(make_header(ObjType::Bytevector as u8, 0, (1 + data) * 8), 1);
        self.set_word(at - 2, header);
        self.set_word(at - 1, n as u64);
        MapBytes::Mapped(self.blob_v(at - 1))
    }

    /// Whether `v` is a pinned object ([`make_pinned_bytevector`](Heap::make_pinned_bytevector)):
    /// one that never moves while it lives.
    pub fn is_pinned(&self, v: Value) -> bool {
        v.is_bloblet() && !v.is_suffix_ref() && {
            let i = self.ix(v) - 1;
            self.regions.pinned.iter().any(|&(start, end)| (start..end).contains(&i))
        }
    }

    #[inline]
    pub fn bytevector_len(&self, o: Value) -> usize {
        debug_assert!(self.is_a(o, ObjType::Bytevector));
        self.obj_word(o, 0) as usize
    }
    #[inline]
    pub fn bytevector_ref(&self, o: Value, i: usize) -> u8 {
        debug_assert!(i < self.bytevector_len(o));
        (self.obj_word(o, 1 + i / 8) >> ((i % 8) * 8)) as u8
    }
    pub fn bytevector_set(&mut self, o: Value, i: usize, b: u8) {
        debug_assert!(i < self.bytevector_len(o));
        let wi = 1 + i / 8;
        let shift = (i % 8) * 8;
        let w = (self.obj_word(o, wi) & !(0xffu64 << shift)) | ((b as u64) << shift);
        self.obj_set_word(o, wi, w);
    }
    /// Read the `i`th 32-bit word. Bytecode is stored in a bytevector, and a
    /// word read is on the VM's hottest path, so it goes straight at the heap
    /// word rather than through four byte reads.
    #[inline]
    pub fn bytevector_u32(&self, o: Value, i: usize) -> u32 {
        debug_assert!(4 * i + 4 <= self.bytevector_len(o));
        (self.obj_word(o, 1 + i / 2) >> ((i % 2) * 32)) as u32
    }

    pub fn bytevector_to_vec(&self, o: Value) -> Vec<u8> {
        (0..self.bytevector_len(o))
            .map(|i| self.bytevector_ref(o, i))
            .collect()
    }

    pub fn make_box(&mut self, v: Value) -> Value {
        self.alloc(ObjType::Box, 1, v)
    }
    #[inline]
    pub fn unbox(&self, b: Value) -> Value {
        debug_assert!(self.is_a(b, ObjType::Box));
        self.fixed(b, 1, 0)
    }
    #[inline]
    pub fn set_box(&mut self, b: Value, v: Value) {
        debug_assert!(self.is_a(b, ObjType::Box));
        self.set_fixed(b, 1, 0, v);
    }

    // ----------------------------------------------------------------- bloblets
    //
    // A bloblet pointer points at the start of the suffix, and a field is named
    // by its negative offset from there: field `k` (k ≥ 1) is the word `k`
    // before the suffix. A bloblet with a trailer has it as field 1, which only
    // the runtime writes. See `docs/object-model.md`.

    /// A new bloblet: `fields` fields, all the fixnum 0; `bytes` bytes of
    /// suffix, all zero; and, if `trailer`, a trailer after them, as field 1.
    /// Allocation never collects, so this is atomic as far as the collector is
    /// concerned. Code that cannot rely on that uses the construction protocol,
    /// [`bloblet_reserve`](Heap::bloblet_reserve) and after.
    pub fn make_bloblet(&mut self, kind: u8, fields: usize, bytes: usize, trailer: bool) -> Value {
        assert!(bytes as u64 <= layout::H_BYTES.max(), "a bloblet's suffix is limited to 4 GiB");
        let total = fields + trailer as usize;
        let main = self.put_header(kind, total, bytes);
        for i in 0..total + bytes.div_ceil(8) {
            self.set_word(main + 1 + i, 0);
        }
        if trailer {
            self.set_word(main + total, Self::trailer_word(total));
        }
        self.blob_v(main + 1 + total)
    }

    fn trailer_word(distance: usize) -> u64 {
        layout::T_DISTANCE.put(TAG_TRAILER, distance as u64)
    }

    /// Construction protocol, step 1: reserve room for a bloblet of `fields`
    /// fields, a trailer if `trailer`, and `bytes` suffix bytes, with a header
    /// saying `F = 0` and the whole of it suffix. A trailer is a field, so it
    /// is reserved, and zeroed in step 2, like the others. The room holds whatever it held, and that is
    /// harmless, since a suffix is never traced. Returns a pointer to the
    /// start of that suffix. Only ordinary headers: a large bloblet is made
    /// with [`make_bloblet`](Heap::make_bloblet), since its header could not
    /// change in one store.
    pub fn bloblet_reserve(&mut self, kind: u8, fields: usize, bytes: usize, trailer: bool) -> Value {
        let fields = fields + trailer as usize;
        assert!(fields as u64 <= layout::H_FIELDS.max(), "the construction protocol is for ordinary headers");
        let all = fields * 8 + bytes;
        assert!(all as u64 <= layout::H_BYTES.max(), "a bloblet's suffix is limited to 4 GiB");
        let main = self.put_header(kind, 0, all);
        self.blob_v(main + 1)
    }

    /// Construction protocol, step 2: zero the would-be fields `from..to`
    /// (counted from the header, 0-based, the trailer's slot last) of a
    /// bloblet reserved by
    /// [`bloblet_reserve`](Heap::bloblet_reserve). May be done a piece at a
    /// time, with collections in between: the words are still suffix.
    pub fn bloblet_zero_reserved(&mut self, v: Value, from: usize, to: usize) {
        let p = self.ix(v);
        for i in from..to {
            self.set_word(p + i, 0);
        }
    }

    /// Construction protocol, step 3: the one change of header, to `fields`
    /// fields (and the trailer, if one was reserved) and what is left of the
    /// suffix. Every would-be field, the trailer's slot included, must be the
    /// fixnum 0 by now: the header change makes them traced. Returns the
    /// bloblet's pointer, which has moved `fields` words forward.
    pub fn bloblet_publish(&mut self, v: Value, fields: usize, trailer: bool) -> Value {
        let main = self.ix(v) - 1;
        let head = read_head(self.mem.words(), main);
        assert_eq!(head.fields, 0, "only a reserved bloblet can be published");
        let total = fields + trailer as usize;
        assert!(head.bytes >= total * 8, "more fields than were reserved");
        for i in 0..total {
            assert_eq!(self.word(main + 1 + i), 0, "would-be field {i} is not zeroed");
        }
        let h = make_header(head.kind, total, head.bytes - total * 8);
        self.set_word(main, h);
        if trailer {
            self.set_word(main + total, Self::trailer_word(total));
        }
        self.blob_v(main + 1 + total)
    }

    /// The main header's index, relative to the active space.
    #[inline(always)]
    fn bloblet_main(&self, v: Value) -> usize {
        debug_assert!(v.is_bloblet(), "{v:?} is not a bloblet");
        find_main(self.mem.words(), self.ix(v)).expect("no forwarding pointers outside a collection")
    }

    /// What a bloblet's header says.
    #[inline(always)]
    pub fn bloblet_head(&self, v: Value) -> Head {
        read_head(self.mem.words(), self.bloblet_main(v))
    }

    #[inline]
    pub fn bloblet_kind(&self, v: Value) -> u8 {
        self.bloblet_head(v).kind
    }

    /// Whether field 1 is a trailer.
    pub fn bloblet_has_trailer(&self, v: Value) -> bool {
        self.bloblet_head(v).fields > 0 && self.word(self.ix(v) - 1) & TAG_MASK == TAG_TRAILER
    }

    // ------------------------------------------------------- a bloblet's values
    //
    // A bloblet's *values* are its fields but the trailer, counted from 0 in
    // the order the bloblet was made with them (`make_frozen`'s `fields`):
    // value `i` is field `i + 1`, or `i + 2` after a trailer. Code over
    // values (an FX-26 sum or product, a record of the runtime's) names them
    // so; a field by number is for the fixed layouts, each named by a
    // constant of its layout (`TODO.md` §205; `fixpt_tidy::fields`).

    /// The field value `i` of bloblet `v` is: one load, field 1's tag.
    #[inline(always)]
    fn value_field(&self, v: Value, i: usize) -> usize {
        let trailer = self.word(self.ix(v) - 1) & TAG_MASK == TAG_TRAILER;
        i + 1 + usize::from(trailer)
    }

    /// How many values bloblet `v` holds: its fields less its trailer.
    #[inline(always)]
    pub fn bloblet_len(&self, v: Value) -> usize {
        let fields = self.bloblet_head(v).fields;
        fields - usize::from(fields > 0 && self.word(self.ix(v) - 1) & TAG_MASK == TAG_TRAILER)
    }

    /// Value `i` of bloblet `v`, from 0. Unchecked but for debug builds, as
    /// [`bloblet_slot`](Heap::bloblet_slot) is.
    #[inline(always)]
    pub fn bloblet_value(&self, v: Value, i: usize) -> Value {
        debug_assert!(i < self.bloblet_len(v), "{v:?} has no value {i}");
        self.slot(self.ix(v) - self.value_field(v, i))
    }

    /// Value `i` of bloblet `v`, checked: none if it has no value `i`.
    pub fn bloblet_value_checked(&self, v: Value, i: usize) -> Option<Value> {
        (v.is_bloblet() && i < self.bloblet_len(v)).then(|| self.bloblet_value(v, i))
    }

    /// Set value `i` of bloblet `v`, from 0, in one store. For the runtime's
    /// own bloblets, and for making one: it does not look at the frozen
    /// flags, as [`set_bloblet_slot`](Heap::set_bloblet_slot) does not.
    #[inline]
    pub fn set_bloblet_value(&mut self, v: Value, i: usize, x: Value) {
        debug_assert!(i < self.bloblet_len(v), "{v:?} has no value {i}");
        let k = self.value_field(v, i);
        self.set_slot(self.ix(v) - k, x);
    }

    /// Bloblet `v`'s values, in order.
    pub fn bloblet_values(&self, v: Value) -> Vec<Value> {
        (0..self.bloblet_len(v)).map(|i| self.bloblet_value(v, i)).collect()
    }

    /// Fields `first` to the last, in order: a fixed layout's run of them,
    /// from the constant that starts it (a word's cells from `WORD_CELL0`,
    /// a closure's free values from `CLOSURE_FREE0`); none if `first` is
    /// past the last.
    pub fn bloblet_fields_from(&self, v: Value, first: usize) -> Vec<Value> {
        (first..=self.bloblet_head(v).fields).map(|k| self.bloblet_slot(v, k)).collect()
    }

    /// How many fields [`bloblet_fields_from`](Heap::bloblet_fields_from)
    /// gives.
    pub fn bloblet_count_from(&self, v: Value, first: usize) -> usize {
        (self.bloblet_head(v).fields + 1).saturating_sub(first)
    }

    /// Whether `v` is an FX-26 product (`productof`).
    pub fn is_product(&self, v: Value) -> bool {
        v.is_bloblet() && self.bloblet_kind(v) == const { layout::kind("product") }
    }

    /// Whether `v` is an FX-26 sum (`sumof`): a tag and a payload.
    pub fn is_sum(&self, v: Value) -> bool {
        v.is_bloblet() && self.bloblet_kind(v) == const { layout::kind("sum") }
    }

    /// Product `v`'s field at position `n`, counted from 1 as FX-26 writes
    /// a product's fields, `(productof (1 a) (2 b))`, and as `(extract p
    /// n)` takes them: its value `n - 1`.
    #[inline(always)]
    pub fn product_field(&self, v: Value, n: usize) -> Value {
        debug_assert!(n >= 1, "a product's fields are counted from 1");
        self.bloblet_value(v, n - 1)
    }

    /// Sum `v`'s tag, a symbol.
    #[inline]
    pub fn sum_tag(&self, v: Value) -> Value {
        self.bloblet_value(v, 0)
    }

    /// Sum `v`'s payload.
    #[inline(always)]
    pub fn sum_payload(&self, v: Value) -> Value {
        self.bloblet_value(v, 1)
    }

    fn field_slot(&self, v: Value, k: usize) -> Result<usize, BlobletError> {
        let head = self.bloblet_head(v);
        if k == 0 || k > head.fields {
            return Err(BlobletError::NoSuchField(k));
        }
        let at = self.ix(v) - k;
        if self.word(at) & TAG_MASK == TAG_TRAILER {
            return Err(BlobletError::Trailer);
        }
        Ok(at)
    }

    /// Field `k`, read in one load at `p - k`, without looking at the header:
    /// the fixed-offset access the layout exists for. For code that knows its
    /// bloblet's shape, as the engines know a code bloblet's. Checked only in
    /// debug builds; [`bloblet_field`](Heap::bloblet_field) is the checked
    /// form.
    #[inline]
    pub fn bloblet_slot(&self, v: Value, k: usize) -> Value {
        debug_assert!(v.is_bloblet() && k >= 1 && k <= self.bloblet_head(v).fields, "{v:?} has no field -{k}");
        self.slot(self.ix(v) - k)
    }

    /// Set field `k` in one store. Unchecked but for debug builds, as
    /// [`bloblet_slot`](Heap::bloblet_slot) is; it does not look at the frozen
    /// flags, so it is for the runtime's own bloblets.
    #[inline]
    pub fn set_bloblet_slot(&mut self, v: Value, k: usize, x: Value) {
        debug_assert!(v.is_bloblet() && k >= 1 && k <= self.bloblet_head(v).fields, "{v:?} has no field -{k}");
        debug_assert!(self.word(self.ix(v) - k) & TAG_MASK != TAG_TRAILER, "field -{k} is the trailer");
        self.set_slot(self.ix(v) - k, x);
    }

    /// Field `k`, `k` words before the suffix.
    pub fn bloblet_field(&self, v: Value, k: usize) -> Result<Value, BlobletError> {
        Ok(self.slot(self.field_slot(v, k)?))
    }

    pub fn set_bloblet_field(&mut self, v: Value, k: usize, x: Value) -> Result<(), BlobletError> {
        if matches!(x.tag(), TAG_TRAILER | TAG_HEADER | TAG_FORWARD) {
            return Err(BlobletError::NotAValue);
        }
        let at = self.field_slot(v, k)?;
        if self.bloblet_head(v).fields_frozen {
            return Err(BlobletError::FieldsFrozen);
        }
        self.set_slot(at, x);
        Ok(())
    }

    /// Byte `i` of the suffix.
    pub fn bloblet_byte(&self, v: Value, i: usize) -> Result<u8, BlobletError> {
        if i >= self.bloblet_head(v).bytes {
            return Err(BlobletError::NoSuchByte(i));
        }
        Ok((self.word(self.ix(v) + i / 8) >> ((i % 8) * 8)) as u8)
    }

    /// Word `i` of raw object `o` (one the collector does not trace into, a
    /// bytevector: its byte count, then its bytes), read with no look at its
    /// header, which is just before its words: for a runtime object read on
    /// a hot path (`fixpt_runtime::eqtable`'s index). Within the heap's
    /// memory in any build; within `o`, checked in debug builds.
    #[inline]
    pub fn raw_word(&self, o: Value, i: usize) -> u64 {
        debug_assert!(self.obj_type(o).is_some_and(|t| !t.payload_is_scanned()) && i < self.obj_len(o));
        self.word(self.ix(o) + i)
    }

    /// [`raw_word`](Heap::raw_word)'s store: no barrier, the bits no value.
    #[inline]
    pub fn set_raw_word(&mut self, o: Value, i: usize, w: u64) {
        debug_assert!(self.obj_type(o).is_some_and(|t| !t.payload_is_scanned()) && i < self.obj_len(o));
        let at = self.ix(o) + i;
        self.set_word(at, w);
    }

    /// The first `len` bytes of bloblet `v`'s suffix, lent in place, found
    /// with no look at its header: for a runtime object that keeps its
    /// suffix's length itself, read on a hot path (`fixpt_runtime::eqtable`'s
    /// plan). `len` is at most the suffix's, checked in debug builds; in any
    /// build the bytes are within the heap's memory.
    #[inline]
    pub fn bloblet_suffix_prefix(&self, v: Value, len: usize) -> &[u8] {
        debug_assert!(len <= self.bloblet_head(v).bytes, "{v:?}'s suffix is shorter than {len}");
        self.mem.bytes(self.ix(v) * 8, len)
    }

    /// The suffix of bloblet `v`, its bytes, lent in place (no copy, no
    /// byte at a time): for reading text and bytes in bulk.
    #[inline]
    pub fn bloblet_suffix(&self, v: Value) -> &[u8] {
        self.mem.bytes(self.ix(v) * 8, self.bloblet_head(v).bytes)
    }

    pub fn set_bloblet_byte(&mut self, v: Value, i: usize, b: u8) -> Result<(), BlobletError> {
        let head = self.bloblet_head(v);
        if i >= head.bytes {
            return Err(BlobletError::NoSuchByte(i));
        }
        if head.suffix_frozen {
            return Err(BlobletError::SuffixFrozen);
        }
        let wi = self.ix(v) + i / 8;
        let shift = (i % 8) * 8;
        let w = (self.word(wi) & !(0xffu64 << shift)) | ((b as u64) << shift);
        self.set_word(wi, w);
        Ok(())
    }

    /// A flat array of `n` elements of layout `code` (`layout::FLAT_*`),
    /// all bits zero.
    pub fn make_flat_array(&mut self, code: i64, n: usize) -> Value {
        let a = self.make_bloblet(const { layout::kind("flat-array") }, 1, n * layout::flat_size(code), true);
        self.set_bloblet_slot(a, 2, Value::fixnum(code));
        a
    }
    /// A flat array's layout (`layout::FLAT_*`).
    pub fn flat_array_code(&self, a: Value) -> i64 {
        self.bloblet_slot(a, 2).as_fixnum()
    }
    /// A flat array's length.
    pub fn flat_array_len(&self, a: Value) -> usize {
        self.bloblet_head(a).bytes / layout::flat_size(self.flat_array_code(a))
    }
    /// Element `i`'s bits (zero-extended if 4 bytes wide); in range.
    pub fn flat_bits(&self, a: Value, i: usize) -> u64 {
        if layout::flat_size(self.flat_array_code(a)) == 8 {
            self.word(self.ix(a) + i)
        } else {
            (self.word(self.ix(a) + i / 2) >> ((i % 2) * 32)) as u32 as u64
        }
    }
    /// Element `i` := `bits` (their low 32, if 4 bytes wide); in range.
    pub fn set_flat_bits(&mut self, a: Value, i: usize, bits: u64) {
        if layout::flat_size(self.flat_array_code(a)) == 8 {
            self.set_word(self.ix(a) + i, bits);
        } else {
            let (wi, shift) = (self.ix(a) + i / 2, (i % 2) * 32);
            let w = (self.word(wi) & !(0xffff_ffffu64 << shift)) | ((bits & 0xffff_ffff) << shift);
            self.set_word(wi, w);
        }
    }

    /// The whole suffix, as bytes.
    pub fn bloblet_bytes(&self, v: Value) -> Vec<u8> {
        let n = self.bloblet_head(v).bytes;
        (0..n).map(|i| (self.word(self.ix(v) + i / 8) >> ((i % 8) * 8)) as u8).collect()
    }

    /// Write `bytes` into the suffix starting at byte `at`.
    pub fn set_bloblet_bytes(&mut self, v: Value, at: usize, bytes: &[u8]) -> Result<(), BlobletError> {
        // As `set_bloblet_byte` of each in turn: those that fit written,
        // then the first that does not refused; a word at a time.
        let head = self.bloblet_head(v);
        if head.suffix_frozen && !bytes.is_empty() {
            return Err(if at < head.bytes { BlobletError::SuffixFrozen } else { BlobletError::NoSuchByte(at) });
        }
        let fit = bytes.len().min(head.bytes.saturating_sub(at));
        let base = self.ix(v);
        let mut i = 0;
        while i < fit {
            let (wi, off) = (base + (at + i) / 8, (at + i) % 8);
            let n = (8 - off).min(fit - i);
            let mut w = self.word(wi).to_le_bytes();
            w[off..off + n].copy_from_slice(&bytes[i..i + n]);
            self.set_word(wi, u64::from_le_bytes(w));
            i += n;
        }
        if fit < bytes.len() {
            return Err(BlobletError::NoSuchByte(at + fit));
        }
        Ok(())
    }

    // -------------------------------------------------------------- suffix refs

    /// A suffix ref to byte `offset` of bloblet `owner`'s suffix
    /// (`value.rs`): refused if the suffix has no such byte, or is too large
    /// to point into.
    pub fn suffix_ref(&self, owner: Value, offset: usize) -> Result<Value, BlobletError> {
        debug_assert!(owner.is_bloblet(), "{owner:?} is not a bloblet");
        let bytes = self.bloblet_head(owner).bytes;
        if bytes >= crate::value::SUFFIX_OFFSET_LIMIT {
            return Err(BlobletError::SuffixTooLarge(bytes));
        }
        if offset >= bytes {
            return Err(BlobletError::NoSuchByte(offset));
        }
        Ok(Value::suffix_ref(self.ix(owner), offset).expect("in range, checked"))
    }
    /// The object reference `v` keeps alive: a suffix ref's owner, or `v`.
    #[inline]
    pub fn object_of(&self, v: Value) -> Value {
        if v.is_suffix_ref() { self.suffix_ref_owner(v) } else { v }
    }
    /// Suffix ref `r`'s owner, a bloblet.
    #[inline]
    pub fn suffix_ref_owner(&self, r: Value) -> Value {
        debug_assert!(r.is_suffix_ref(), "{r:?} is not a suffix ref");
        Value::bloblet(r.owner() + self.base)
    }
    /// How many bytes of its owner's suffix lie from suffix ref `r` on: what
    /// an array that runs to the end of the suffix has (`TODO.md` §77).
    pub fn suffix_ref_room(&self, r: Value) -> usize {
        let (o, at) = (self.suffix_ref_owner(r), r.offset());
        self.bloblet_head(o).bytes.saturating_sub(at)
    }
    /// Suffix ref `r` moved `delta` bytes along its owner's suffix: checked
    /// again, as one made there would be.
    pub fn suffix_ref_add(&self, r: Value, delta: i64) -> Result<Value, BlobletError> {
        let at = r.offset() as i64 + delta;
        if at < 0 {
            return Err(BlobletError::NoSuchByte(0));
        }
        self.suffix_ref(self.suffix_ref_owner(r), at as usize)
    }
    /// The `width` bytes at suffix ref `r` (1, 2, 4 or 8), little-endian,
    /// zero-extended; refused if they run past the suffix. Any alignment.
    pub fn suffix_ref_read(&self, r: Value, width: usize) -> Result<u64, BlobletError> {
        let (o, at) = (self.suffix_ref_owner(r), r.offset());
        if at + width > self.bloblet_head(o).bytes {
            return Err(BlobletError::NoSuchByte(at + width - 1));
        }
        let base = self.ix(o);
        Ok((0..width).fold(0u64, |acc, k| {
            let i = at + k;
            acc | (((self.word(base + i / 8) >> ((i % 8) * 8)) & 0xff) << (8 * k))
        }))
    }
    /// The `width` bytes at suffix ref `r` := `bits`' low ones; refused if
    /// they run past the suffix, or the suffix is frozen. Bytes are no
    /// pointers: no card is marked.
    pub fn suffix_ref_write(&mut self, r: Value, width: usize, bits: u64) -> Result<(), BlobletError> {
        let (o, at) = (self.suffix_ref_owner(r), r.offset());
        let head = self.bloblet_head(o);
        if at + width > head.bytes {
            return Err(BlobletError::NoSuchByte(at + width - 1));
        }
        if head.suffix_frozen {
            return Err(BlobletError::SuffixFrozen);
        }
        let base = self.ix(o);
        for k in 0..width {
            let i = at + k;
            let (wi, shift) = (base + i / 8, (i % 8) * 8);
            let w = (self.word(wi) & !(0xffu64 << shift)) | (((bits >> (8 * k)) & 0xff) << shift);
            self.set_word(wi, w);
        }
        Ok(())
    }

    /// The 32-bit word `i` of the suffix: an instruction, for code. One load,
    /// with no look at the header outside debug builds.
    #[inline]
    pub fn bloblet_u32(&self, v: Value, i: usize) -> u32 {
        debug_assert!(4 * i + 4 <= self.bloblet_head(v).bytes);
        (self.word(self.ix(v) + i / 2) >> ((i % 2) * 32)) as u32
    }

    /// A new bloblet: `v`'s fields and suffix, with `new` prepended — in front
    /// of the existing fields, `new[0]` furthest from the suffix. Every
    /// existing field keeps its offset from the suffix, so code written
    /// against `v`'s fields works on the extension. A trailer is renewed for
    /// the new size. `v` is untouched, and the new bloblet is not frozen.
    pub fn bloblet_extend(&mut self, v: Value, new: &[Value]) -> Value {
        let head = self.bloblet_head(v);
        let trailer = self.bloblet_has_trailer(v);
        let old = head.fields - trailer as usize;
        let n = self.make_bloblet(head.kind, new.len() + old, head.bytes, trailer);
        let skip = trailer as usize;
        // Old field k (counting from the suffix) is at the same k in the new.
        for k in 1 + skip..=head.fields {
            let x = self.slot(self.ix(v) - k);
            self.set_slot(self.ix(n) - k, x);
        }
        for (i, x) in new.iter().enumerate() {
            // `new[0]` is furthest from the suffix.
            let k = head.fields + new.len() - i;
            self.set_slot(self.ix(n) - k, *x);
        }
        for w in 0..head.bytes.div_ceil(8) {
            let x = self.word(self.ix(v) + w);
            self.set_word(self.ix(n) + w, x);
        }
        n
    }

    /// A cellular closure over nothing, its word to come (field 2 is #f
    /// until set): what a compiler makes once for a procedure it lifts,
    /// before the procedures that call it are compiled.
    pub fn closure_over_nothing(&mut self) -> Value {
        let c = self.make_bloblet(const { layout::kind("cellular-closure") }, 1, 0, true);
        self.set_bloblet_slot(c, layout::cellular::CLOSURE_WORD, Value::FALSE);
        c
    }

    /// A frozen bloblet of `kind` with `fields`, in order: a sum or a
    /// product, as `%make-frozen` makes them, or as a compiler makes a
    /// constant one once.
    pub fn make_frozen(&mut self, kind: u8, fields: &[Value]) -> Value {
        let b = self.make_bloblet(kind, fields.len(), 0, true);
        for (i, v) in fields.iter().enumerate() {
            self.set_bloblet_slot(b, i + 2, *v);
        }
        self.freeze_bloblet(b, true, true);
        b
    }

    /// A copy, in this heap, of everything `root` reaches in heap `from`:
    /// pairs and bloblets alike, sharing and cycles kept, raw suffixes as
    /// they are, frozen flags too; an interned symbol is this heap's symbol
    /// of the same name. For carrying compiled code between heaps (a cache
    /// of it in an image of its own). Nothing collects meanwhile: allocation
    /// never does. A code bloblet of `from`'s is copied into the same part
    /// of this heap's code area, but for `from`'s shared stub, which is this
    /// heap's (`foreign_stub`).
    pub fn copy_graph_from(&mut self, from: &Heap, root: Value) -> Value {
        self.copy_graph_with(from, root, |_| false, &HashMap::default()).0
    }

    /// The same, but each bloblet of `from`'s that `as_code` says made a
    /// code bloblet here too, in the native part, its code flushed to run;
    /// and each object of
    /// `from`'s that `given` maps (by its raw bits) this heap's object
    /// instead, not copied, nor what it reaches. With every object copied
    /// or given, by its raw bits in `from`. For native code kept in a cache
    /// (`TODO.md` §126).
    pub fn copy_graph_with(&mut self, from: &Heap, root: Value, as_code: impl Fn(Value) -> bool, given: &HashMap<u64, Value>) -> (Value, HashMap<u64, Value>) {
        self.copy_graph_redirected(from, root, as_code, given, &HashMap::default())
    }

    /// [`copy_graph_with`](Self::copy_graph_with), but each object of
    /// `from`'s that `redirect` maps (by its raw bits) to another of
    /// `from`'s is copied as that one: wherever the first is reached, the
    /// copy of the second is. For a `.fasl` file's value, its native
    /// closures kept as the cellular ones they were made from
    /// (`docs/research/fasl.md`).
    pub fn copy_graph_redirected(
        &mut self,
        from: &Heap,
        root: Value,
        as_code: impl Fn(Value) -> bool,
        given: &HashMap<u64, Value>,
        redirect: &HashMap<u64, Value>,
    ) -> (Value, HashMap<u64, Value>) {
        use std::collections::hash_map::Entry;
        // A stamp copied from `from` is of `from`'s count; what is copied is
        // elsewhere here, so no such stamp, nor this heap's own, is current
        // after (`move_count`).
        self.moved_by_image(from.move_count());
        // First every object is made, empty; then the fields are filled in.
        let mut made: HashMap<u64, Value> = given.clone();
        let mut code: Vec<Value> = Vec::new();
        let mut order: Vec<Value> = Vec::new();
        let mut todo = vec![root];
        while let Some(v) = todo.pop() {
            if !v.is_ref() {
                continue;
            }
            if let Some(&to) = redirect.get(&v.raw()) {
                todo.push(to);
                continue;
            }
            // A suffix ref is its owner's copy, at the same offset.
            if v.is_suffix_ref() {
                todo.push(Value::bloblet(v.owner() + from.base));
                continue;
            }
            let Entry::Vacant(slot) = made.entry(v.raw()) else { continue };
            if v.is_pair() {
                slot.insert(self.cons(Value::NULL, Value::NULL));
                order.push(v);
                todo.extend([from.car(v), from.cdr(v)]);
                continue;
            }
            if let Some(name) = from.is_interned_symbol(v).then(|| from.symbol_text(v).and_then(|n| from.names.get(n))).flatten() {
                // Its name this heap's: by its text, the numbers each heap's own.
                slot.insert(self.intern(name));
                continue;
            }
            if v == from.code.stub {
                slot.insert(self.foreign_stub());
                continue;
            }
            let head = from.bloblet_head(v);
            let trailer = from.bloblet_has_trailer(v);
            let part = from.code_part(v).or_else(|| as_code(v).then_some(CodePart::Native));
            let copy = match part {
                Some(part) => {
                    let c = self.make_code_bloblet_in(part, head.kind, head.fields - trailer as usize, head.bytes, trailer);
                    code.push(c);
                    c
                }
                None => self.make_bloblet(head.kind, head.fields - trailer as usize, head.bytes, trailer),
            };
            slot.insert(copy);
            order.push(v);
            for k in (1 + trailer as usize)..=head.fields {
                todo.push(from.slot(from.ix(v) - k));
            }
        }
        let (base, from_base) = (self.base, from.base);
        let map = |x: Value| match x {
            x if x.is_suffix_ref() => rebuilt(base, x, made[&Value::bloblet(x.owner() + from_base).raw()]),
            x if x.is_ref() => made[&redirect.get(&x.raw()).unwrap_or(&x).raw()],
            x => x,
        };
        for v in order {
            let copy = made[&v.raw()];
            if v.is_pair() {
                let (a, d) = (map(from.car(v)), map(from.cdr(v)));
                self.set_car(copy, a);
                self.set_cdr(copy, d);
                continue;
            }
            let head = from.bloblet_head(v);
            let trailer = from.bloblet_has_trailer(v);
            for k in (1 + trailer as usize)..=head.fields {
                let x = map(from.slot(from.ix(v) - k));
                self.set_bloblet_slot(copy, k, x);
            }
            for j in 0..head.bytes.div_ceil(8) {
                let w = from.word(from.ix(v) + j);
                let at = self.ix(copy) + j;
                self.set_word(at, w);
            }
            if head.fields_frozen || head.suffix_frozen {
                self.freeze_bloblet(copy, head.fields_frozen, head.suffix_frozen);
            }
        }
        for c in code {
            self.flush_code(c);
        }
        (map(root), made)
    }

    /// A copy of what `root` reaches in this heap, but for what `share`
    /// says to keep as it is (and what that reaches): pairs and bloblets,
    /// sharing and cycles kept, raw suffixes as they are, frozen flags too.
    /// For a message sent between FX-26's processes, which shares nothing
    /// mutable with its sender (`fixpt_runtime::sched`). The code area's
    /// bloblets are shared, as `share` keeps them: code, its fields frozen,
    /// which never moves. Nothing collects meanwhile: allocation never
    /// does.
    pub fn copy_within(&mut self, root: Value, share: impl Fn(&Heap, Value) -> bool) -> (Value, usize) {
        use std::collections::hash_map::Entry;
        let mut made: std::collections::HashMap<u64, Value, std::hash::BuildHasherDefault<WordHasher>> = std::collections::HashMap::default();
        let mut order: Vec<Value> = Vec::new();
        let mut todo = vec![root];
        let mut words = 0;
        while let Some(v) = todo.pop() {
            if !v.is_ref() {
                continue;
            }
            // A suffix ref is its owner's copy, at the same offset.
            if v.is_suffix_ref() {
                todo.push(Value::bloblet(v.owner() + self.base));
                continue;
            }
            if share(self, v) || self.is_code_bloblet(v) {
                continue;
            }
            let Entry::Vacant(slot) = made.entry(v.raw()) else { continue };
            if v.is_pair() {
                slot.insert(self.cons(Value::NULL, Value::NULL));
                order.push(v);
                words += 2;
                todo.extend([self.car(v), self.cdr(v)]);
                continue;
            }
            let head = self.bloblet_head(v);
            let trailer = self.bloblet_has_trailer(v);
            let copy = self.make_bloblet(head.kind, head.fields - trailer as usize, head.bytes, trailer);
            slot.insert(copy);
            order.push(v);
            words += 1 + head.fields + head.bytes.div_ceil(8);
            for k in (1 + trailer as usize)..=head.fields {
                todo.push(self.slot(self.ix(v) - k));
            }
        }
        let base = self.base;
        let map = |x: Value| match x {
            x if x.is_suffix_ref() => match made.get(&Value::bloblet(x.owner() + base).raw()) {
                Some(owner) => rebuilt(base, x, *owner),
                None => x,
            },
            x if x.is_ref() => made.get(&x.raw()).copied().unwrap_or(x),
            x => x,
        };
        for v in order {
            let copy = made[&v.raw()];
            if v.is_pair() {
                let (a, d) = (map(self.car(v)), map(self.cdr(v)));
                self.set_car(copy, a);
                self.set_cdr(copy, d);
                continue;
            }
            let head = self.bloblet_head(v);
            let trailer = self.bloblet_has_trailer(v);
            for k in (1 + trailer as usize)..=head.fields {
                let x = map(self.slot(self.ix(v) - k));
                self.set_bloblet_slot(copy, k, x);
            }
            for j in 0..head.bytes.div_ceil(8) {
                let w = self.word(self.ix(v) + j);
                let at = self.ix(copy) + j;
                self.set_word(at, w);
            }
            if head.fields_frozen || head.suffix_frozen {
                self.freeze_bloblet(copy, head.fields_frozen, head.suffix_frozen);
            }
        }
        (map(root), words)
    }

    /// Freeze a bloblet's fields, its suffix, or both. There is no thawing.
    pub fn freeze_bloblet(&mut self, v: Value, fields: bool, suffix: bool) {
        let main = self.bloblet_main(v);
        let mut h = self.word(main);
        if fields {
            h = layout::H_FIELDS_FROZEN.put(h, 1);
        }
        if suffix {
            h = layout::H_SUFFIX_FROZEN.put(h, 1);
        }
        self.set_word(main, h);
    }

    // ----------------------------------------------------------------- closures

    /// A closure over `code`, with `extra` its environment or captured values.
    /// See `layout::closure` for why it is laid out back to front.
    pub fn make_closure(&mut self, code: Value, extra: &[Value]) -> Value {
        use layout::closure::{CLOSURE_CODE, CLOSURE_EXTRA0, CLOSURE_STUB};
        let stub = self.foreign_stub();
        let c = self.make_bloblet(ObjType::Closure as u8, 2 + extra.len(), 0, true);
        self.set_bloblet_slot(c, CLOSURE_STUB, stub);
        self.set_bloblet_slot(c, CLOSURE_CODE, code);
        for (i, x) in extra.iter().enumerate() {
            self.set_bloblet_slot(c, CLOSURE_EXTRA0 + i, *x);
        }
        c
    }

    /// A closure's code. One load.
    #[inline]
    pub fn closure_code(&self, c: Value) -> Value {
        self.bloblet_slot(c, layout::closure::CLOSURE_CODE)
    }

    /// A closure's extra value `i`: its environment, or captured value `i`.
    /// One load.
    #[inline]
    pub fn closure_ref(&self, c: Value, i: usize) -> Value {
        self.bloblet_slot(c, layout::closure::CLOSURE_EXTRA0 + i)
    }

    #[inline]
    pub fn set_closure_ref(&mut self, c: Value, i: usize, x: Value) {
        self.set_bloblet_slot(c, layout::closure::CLOSURE_EXTRA0 + i, x)
    }

    // ----------------------------------------------------------------- symbols
    /// The symbol `name`, if it has been interned; making none.
    pub fn interned(&self, name: &str) -> Option<Value> {
        self.symbol_place(name).map(|i| self.table_get(Which::Symbols, i.index()))
    }

    /// Where `name`'s symbol is in `symbols`, if it is interned: by its
    /// name's number, if the heap has the name, making none.
    fn symbol_place(&self, name: &str) -> Option<Place> {
        self.symbol_index.get(&self.names.find(name)?).copied()
    }

    /// Text `v`'s text, if it is a text and a name of this heap's.
    pub fn text_of(&self, v: Value) -> Option<&str> {
        self.names.get(self.names.name(v.text_number()?)?)
    }

    /// The heap's names (`fixpt_memmgmt::names`): what an interner of them
    /// is made of (`fixpt_read::Interner::of_names`), its `Sym`s their
    /// numbers, a symbol's ([`symbol_text`](Heap::symbol_text)).
    pub fn names(&self) -> &fixpt_memmgmt::names::Owner {
        &self.names
    }

    /// Interned symbol `sym`'s name: its number in the heap's names.
    #[inline]
    pub fn symbol_text(&self, sym: Value) -> Option<fixpt_memmgmt::names::NameId> {
        self.names.name(self.fixed(sym, 3, 0).text_number()?)
    }

    /// Whether string `o` holds `text`, compared in place.
    pub fn string_is(&self, o: Value, text: &str) -> bool {
        let n = self.string_len(o);
        let mut i = 0;
        for c in text.chars() {
            if i >= n || self.string_point(o, i) != c as u32 {
                return false;
            }
            i += 1;
        }
        i == n
    }

    /// `intern(name)`, for a name the runtime asks for at every turn (the
    /// scheduler's, `fixpt_runtime::sched`): found again by where the name
    /// is kept, one comparison among a few, not by hashing it.
    pub fn intern_static(&mut self, name: &'static str) -> Value {
        // In 64 bits on any machine: a 32-bit one's address and length kept apart.
        let key = name.as_ptr() as usize as u64 ^ (name.len() as u64) << 48;
        if let Some((_, r)) = self.static_symbols.iter().find(|(k, _)| *k == key) {
            return self.symbol_of(r);
        }
        let v = self.intern(name);
        let r = self.symbol_ref(v);
        self.static_symbols.push((key, r));
        v
    }

    /// `intern` of the name heap string `s` holds: found without making a
    /// string of Rust's, if it is interned already.
    pub fn intern_string(&mut self, s: Value) -> Value {
        let mut name = std::mem::take(&mut self.name_buf);
        name.clear();
        self.string_into(s, &mut name);
        let sym = self.intern(&name);
        self.name_buf = name;
        sym
    }

    /// The interned symbol `name`: `[name, hash, global-slot]`, its name
    /// a text, a name of the heap's own (`fixpt_memmgmt::names`), kept
    /// once there as long as the heap keeps it; the global slot allocated
    /// eagerly, so that a global reference is one array index, not a
    /// lookup.
    pub fn intern(&mut self, name: &str) -> Value {
        let n = self.names.intern(name);
        self.intern_text(n)
    }

    /// The interned symbol of the heap's name `n`.
    pub fn intern_text(&mut self, n: fixpt_memmgmt::names::NameId) -> Value {
        if let Some(&i) = self.symbol_index.get(&n) {
            return self.table_get(Which::Symbols, i.index());
        }
        let hash = symbol_hash_of(self.names.get(n).expect("a name of the heap's"));
        // As long as the heap lives: not in a region, which may end.
        let region = self.regions.target.take();
        let sym = self.alloc(ObjType::Symbol, 3, Value::fixnum(0));
        self.regions.target = region;
        // Its name written as only the heap writes a text: no store refuses
        // it (`debug_held`).
        let at = self.payload_base(sym);
        self.store_barriered(at, Value::text_numbered(n.bits()));
        self.obj_set(sym, 1, Value::fixnum(hash));
        // A place freed, else a new one, with its global (unbound, as a
        // freed place's is).
        let place = match self.free_places.pop() {
            Some(p) => {
                debug_assert!(self.table_get(Which::Globals, p.index()).is_unbound(), "a freed place's global bound");
                self.table_set(Which::Symbols, p.index(), sym);
                p
            }
            None => {
                let slot = self.table_push(Which::Globals, Value::UNBOUND, false);
                let p = Place::new(self.table_push(Which::Symbols, sym, false));
                debug_assert_eq!(slot, p.index(), "the tables grow together");
                p
            }
        };
        self.obj_set(sym, 2, Value::fixnum(place.index() as i64));
        self.symbol_index.insert(n, place);
        sym
    }

    pub fn is_interned_symbol(&self, sym: Value) -> bool {
        self.is_a(sym, ObjType::Symbol) && self.fixed(sym, 3, 2).as_fixnum() >= 0
    }

    /// Look up an already-interned symbol without allocating. Useful when a
    /// `&Heap` is all that is available, e.g. after loading an image.
    pub fn intern_existing(&self, name: &str) -> Option<Value> {
        self.interned(name)
    }

    /// Interned symbol `sym`'s place, its global's slot: within the heap
    /// only, for the call it is got in. The Rust side holds a place by a
    /// [`SymbolRef`] ([`symbol_ref`](Heap::symbol_ref)).
    #[inline(always)]
    pub(crate) fn symbol_global_slot(&self, sym: Value) -> usize {
        debug_assert!(self.is_a(sym, ObjType::Symbol));
        self.fixed(sym, 3, 2).as_fixnum() as usize
    }

    /// Symbol `sym`, held while the ref, or a clone, lives: an interned
    /// one's place pinned, an uninterned one kept (`gensym`).
    pub fn symbol_ref(&mut self, sym: Value) -> SymbolRef {
        if self.is_interned_symbol(sym) {
            return self.pins.pin(symref::Held::Place(Place::new(self.symbol_global_slot(sym))));
        }
        let j = self.uninterned_entry(sym);
        self.pins.pin(symref::Held::Handle(j))
    }

    /// The symbol `r` holds, which must be of this heap.
    #[inline]
    pub fn symbol_of(&self, r: &SymbolRef) -> Value {
        assert!(r.of(&self.pins), "a symbol ref of another heap");
        match r.held() {
            symref::Held::Place(p) => self.table_get(Which::Symbols, p.index()),
            symref::Held::Handle(j) => self.sym_handles[j.index()].expect("an entry a ref holds"),
        }
    }

    /// The place of the interned symbol `r` holds.
    fn place_of(&self, r: &SymbolRef) -> Place {
        assert!(r.of(&self.pins), "a symbol ref of another heap");
        match r.held() {
            symref::Held::Place(p) => p,
            symref::Held::Handle(_) => panic!("an uninterned symbol has no global"),
        }
    }

    /// How many symbols' places refs pin now.
    pub fn symbols_pinned(&self) -> usize {
        self.pins.count()
    }

    /// Interned symbol `sym`'s global's value (`Value::UNBOUND` if unbound).
    #[inline]
    pub fn global_of(&self, sym: Value) -> Value {
        self.table_get(Which::Globals, self.symbol_global_slot(sym))
    }

    /// Set interned symbol `sym`'s global.
    #[inline]
    pub fn set_global_of(&mut self, sym: Value, v: Value) {
        let slot = self.symbol_global_slot(sym);
        self.table_set(Which::Globals, slot, v);
    }

    /// The global of the symbol `r` holds.
    #[inline]
    pub fn global_at(&self, r: &SymbolRef) -> Value {
        self.table_get(Which::Globals, self.place_of(r).index())
    }

    /// Set the global of the symbol `r` holds.
    #[inline]
    pub fn set_global_at(&mut self, r: &SymbolRef, v: Value) {
        let p = self.place_of(r);
        self.table_set(Which::Globals, p.index(), v);
    }

    /// The code every adapter to the native convention shares
    /// (`fixpt-native`'s `adapt`), once made: a code bloblet, which never
    /// moves, held in a global of its own, so that it lives as the heap does.
    pub fn adapter_code(&self) -> Option<Value> {
        self.adapter_slot.as_ref().map(|r| self.global_at(r))
    }
    /// The next cell made for global `name` starts its count of writes at
    /// `n` (`layout::cellular::GLOBAL_WRITES`), not 0: a session's plan for
    /// a definition, so that the write that defines it leaves the
    /// definition's stamp, which a guard compiled anywhere expects of it.
    pub fn plan_global_writes(&mut self, name: &str, n: i64) {
        self.planned_writes.insert(name.to_string(), n);
    }
    /// Where a cell made now for global `name` starts its count: as
    /// planned (once), else 0.
    pub fn first_global_writes(&mut self, name: &str) -> i64 {
        self.planned_writes.remove(name).unwrap_or(0)
    }
    /// The plans not taken, let go.
    pub fn forget_planned_writes(&mut self) {
        self.planned_writes.clear();
    }
    pub fn set_adapter_code(&mut self, code: Value) {
        let sym = self.intern("%fx26-adapter-code");
        self.set_global_of(sym, code);
        self.adapter_slot = Some(self.symbol_ref(sym));
    }

    /// An adapter to the native convention over `f`: a native closure of
    /// the adapters' code, `f` its one free value; none until that code is
    /// made (`set_adapter_code`). Allocated as anything is, so in a place
    /// within `in_region`.
    pub fn adapter(&mut self, f: Value) -> Option<Value> {
        use crate::layout::cellular::{CLOSURE_FREE0, CLOSURE_WORD};
        let code = self.adapter_code()?;
        let c = self.make_bloblet(crate::layout::kind("native-closure"), 2, 0, true);
        self.set_bloblet_slot(c, CLOSURE_WORD, code);
        self.set_bloblet_slot(c, CLOSURE_FREE0, f);
        Some(c)
    }

    /// What `v` adapts, if it is an adapter to the native convention (a
    /// native closure of the adapters' code, `adapter_code`): the procedure
    /// of the other convention it calls, its one free value. What cellular
    /// code makes in a program whose convention is native (`nclosure`) is
    /// one, over the cellular closure it made.
    pub fn adapted(&self, v: Value) -> Option<Value> {
        use crate::layout::cellular::{CLOSURE_FREE0, CLOSURE_WORD};
        let code = self.adapter_code()?;
        let native = v.is_bloblet() && self.bloblet_kind(v) == crate::layout::kind("native-closure");
        (native && self.bloblet_slot(v, CLOSURE_WORD) == code).then(|| self.bloblet_slot(v, CLOSURE_FREE0))
    }

    /// The global in slot `slot`: a number a word of code holds beside its
    /// symbol, which keeps it (else [`global_of`](Heap::global_of),
    /// [`global_at`](Heap::global_at)).
    #[inline]
    pub(crate) fn global(&self, slot: usize) -> Value {
        self.table_get(Which::Globals, slot)
    }
    #[inline]
    pub(crate) fn set_global(&mut self, slot: usize, v: Value) {
        self.table_set(Which::Globals, slot, v);
    }

    /// Hold off collection until the matching [`allow_collection`].
    ///
    /// [`allow_collection`]: Heap::allow_collection
    pub fn inhibit_collection(&mut self) {
        self.inhibited += 1;
    }

    pub fn allow_collection(&mut self) {
        self.inhibited -= 1;
    }

    /// Collections of the nursery alone until the matching
    /// [`young_only_exit`](Heap::young_only_exit) (`young_only`).
    pub fn young_only_enter(&mut self) {
        self.young_only += 1;
    }

    pub fn young_only_exit(&mut self) {
        self.young_only -= 1;
    }

    /// Whether collections are of the nursery alone now.
    pub fn is_young_only(&self) -> bool {
        self.young_only > 0
    }

    /// Allocation in the old space until the matching
    /// [`tenure_exit`](Heap::tenure_exit) (`tenuring`).
    #[inline(always)]
    pub fn tenure_enter(&mut self) {
        self.tenuring += 1;
    }

    #[inline(always)]
    pub fn tenure_exit(&mut self) {
        self.tenuring -= 1;
    }

    /// Major collections made (a minor one moves nothing older than the
    /// nursery).
    #[inline(always)]
    pub fn majors(&self) -> u64 {
        self.gc_count
    }

    /// Whether reference `v` is to the nursery, which a minor collection
    /// moves.
    #[inline(always)]
    pub fn is_young_ref(&self, v: Value) -> bool {
        v.is_ref() && v.index() >= self.base && young::is_young(self.ix(v))
    }

    /// Whether collection is held off ([`inhibit_collection`](Heap::inhibit_collection)).
    pub fn collection_inhibited(&self) -> bool {
        self.inhibited > 0
    }

    /// Every Value the heap itself roots, for `sro`.
    pub(crate) fn roots_for_sro(&self) -> Vec<Value> {
        let symbols = self.table_values(Which::Symbols);
        self.roots.iter().copied().chain(self.table_values(Which::Globals)).chain(symbols).chain(self.sym_handles.iter().flatten().copied()).collect()
    }

    // ------------------------------------------------------------ native roots
    /// Root `v` for the duration of a native operation that spans a safepoint.
    /// Returns the depth to unwind to.
    pub fn push_root(&mut self, v: Value) -> usize {
        self.debug_held(v);
        self.roots.push(v);
        self.roots.len() - 1
    }
    /// How many explicit roots there are: the depth to pop back to.
    pub fn root_count(&self) -> usize {
        self.roots.len()
    }
    pub fn root_at(&self, depth: usize) -> Value {
        self.roots[depth]
    }
    pub fn set_root_at(&mut self, depth: usize, v: Value) {
        self.debug_held(v);
        self.roots[depth] = v;
    }
    pub fn pop_roots_to(&mut self, depth: usize) {
        self.roots.truncate(depth);
    }

    // -------------------------------------------------------------- collection
    /// Collect if the heap warrants it. Call only at an engine safepoint, with
    /// every live `Value` reachable from `extra_roots` or the heap's own roots.
    pub fn maybe_collect(&mut self, extra_roots: &mut [&mut [Value]]) {
        if self.collection_due() {
            self.collect_due(extra_roots);
        }
    }

    /// The collection [`collection_due`](Heap::collection_due) said is due:
    /// of the nursery alone, of the old space too, or of the code area too.
    pub fn collect_due(&mut self, extra_roots: &mut [&mut [Value]]) {
        if self.due_code {
            self.collect(extra_roots);
        } else if self.generational && !self.due_major {
            self.collect_minor(extra_roots);
        } else {
            self.collect_old(extra_roots);
        }
    }

    /// A safepoint, counted: whether the heap warrants a collection there,
    /// which the caller then makes with [`collect`](Heap::collect). For a
    /// machine whose roots cost something to gather, which it gathers only
    /// then.
    pub fn collection_due(&mut self) -> bool {
        if self.inhibited > 0 || (self.young_only > 0 && !self.generational) {
            return false;
        }
        let full = self.major_due() && self.young_only == 0;
        self.safepoints += 1;
        // The stress policy's (`gc_every`): each period, of safepoints.
        let every = |n: u64| n > 0 && self.safepoints.is_multiple_of(n);
        let (forced, forced_major, forced_code) = (every(self.gc_every), every(self.gc_major_every), every(self.gc_code_every));
        let nursery_full = self.generational && (self.nursery_top - NURSERY_BASE >= self.nursery_words || self.card_budget <= 0);
        self.due_code = self.code_due() || forced_code;
        self.due_major = full || self.due_code || forced_major || (forced && !self.generational);
        if self.young_only > 0 {
            (self.due_code, self.due_major) = (false, false);
        }
        self.due_major || forced || nursery_full
    }

    /// Whether the stress policy is on (`gc_every`), of any period.
    pub fn stressed(&self) -> bool {
        self.gc_every > 0 || self.gc_major_every > 0 || self.gc_code_every > 0
    }

    /// A leaf primitive's call begun (`fixpt_runtime::prim::call_leaf`);
    /// nothing in a build without debug assertions.
    #[inline(always)]
    pub fn leaf_enter(&mut self) {
        #[cfg(debug_assertions)]
        {
            self.leaf_primitives += 1;
        }
    }

    /// And ended.
    #[inline(always)]
    pub fn leaf_leave(&mut self) {
        #[cfg(debug_assertions)]
        {
            self.leaf_primitives -= 1;
        }
    }

    /// That no leaf primitive is running, which `what` (what runs code, or a
    /// collection) asks before it starts: one that does either is to be
    /// `PrimKind::Reenters` (`TODO.md` §261). Nothing in a build without
    /// debug assertions.
    #[inline(always)]
    #[track_caller]
    pub fn assert_not_in_leaf(&self, what: &str) {
        #[cfg(debug_assertions)]
        assert!(
            self.leaf_primitives == 0,
            "{what} inside a primitive declared `PrimKind::Simple`: one that runs code or collects is `Reenters` (`TODO.md` §261)"
        );
        let _ = what;
    }

    /// Whether a code collection is due: code allocated since the last
    /// (`LIVE_RATIO - 1` times what it found live, or `MIN_MAJOR_BUDGET`);
    /// or, as a backstop, either of the code area's parts walkable past
    /// `COLLECT_THRESHOLD` of its room, since one full fails its next
    /// allocation. The code area is collected only so, never by a major
    /// collection alone (`collect_old`), whose budget does not count it.
    pub fn code_due(&self) -> bool {
        self.code.taken >= ((LIVE_RATIO - 1) * self.code_live).max(MIN_MAJOR_BUDGET)
            || self.code.parts.iter().any(|p| past_threshold(p.top - p.base, p.limit() - p.base))
    }

    /// Words a major collection waits for, allocated across the spaces it
    /// reclaims: `LIVE_RATIO - 1` times the most it has found live, or
    /// [`MIN_MAJOR_BUDGET`].
    pub fn major_budget(&self) -> usize {
        ((LIVE_RATIO - 1) * self.peak_live).max(MIN_MAJOR_BUDGET)
    }

    /// Whether a major collection is due: the budget allocated since the
    /// last, in the old space (promoted, or allocated there), the reaps'
    /// chunks and code outside the heap (the code area's has a budget of its
    /// own, `code_due`); or, as a backstop, the
    /// old space at `COLLECT_THRESHOLD` of its semispace (one made small).
    pub fn major_due(&self) -> bool {
        let taken = (self.top - self.top_after_major) + self.regions.reap_taken + self.outside_taken;
        taken >= self.major_budget() || past_threshold(self.top - self.active, self.semi)
    }

    /// `words` of code installed outside the heap by a machine for it
    /// (`fixpt-native`'s cellular machine's code space), which its major
    /// collections let go, by its weak references: allocation the budget
    /// counts, and live until the machine says otherwise.
    pub fn note_outside_code(&mut self, words: usize) {
        self.outside_taken += words;
        self.outside_code += words;
    }

    /// The machine's code for this heap, live after it was collected.
    pub fn set_outside_code(&mut self, words: usize) {
        self.outside_code = words;
    }

    /// Which heap this is, among those this process has made.
    pub fn serial(&self) -> u64 {
        self.serial
    }

    /// Whether the heap of serial `s` is still alive (not dropped).
    pub fn serial_live(s: u64) -> bool {
        LIVE_SERIALS.lock().expect("not poisoned").contains(&s)
    }

    /// A weak pair: `car` held weakly (no collection keeps it alive for the
    /// pair's sake; one that finds it dead clears it to [`WEAK_DEAD`]),
    /// `cdr` as a pair holds it. A bloblet of kind `weak-pair`
    /// (`layout::KINDS`), so that an image keeps it.
    pub fn make_weak_pair(&mut self, car: Value, cdr: Value) -> Value {
        let p = self.make_bloblet(const { layout::kind("weak-pair") }, 2, 0, false);
        self.set_bloblet_slot(p, 2, car);
        self.set_bloblet_slot(p, 1, cdr);
        p
    }

    /// Whether `v` is a weak pair.
    pub fn is_weak_pair(&self, v: Value) -> bool {
        v.is_bloblet() && self.bloblet_head(v).kind == const { layout::kind("weak-pair") }
    }

    /// A weak pair's car, if its referent is alive (or it is not a
    /// reference).
    pub fn weak_car(&self, p: Value) -> Option<Value> {
        let v = self.bloblet_slot(p, 2);
        (v != WEAK_DEAD).then_some(v)
    }

    pub fn weak_cdr(&self, p: Value) -> Value {
        self.bloblet_slot(p, 1)
    }

    pub fn set_weak_cdr(&mut self, p: Value, v: Value) {
        self.set_bloblet_slot(p, 1, v);
    }

    /// A weak reference to `v`, a pair or bloblet: its number, for
    /// [`weak_get`](Heap::weak_get). It does not keep `v` alive.
    pub fn weak_add(&mut self, v: Value) -> usize {
        assert!(v.is_ref(), "a weak reference is to an object");
        match self.weak_free.pop() {
            Some(i) => {
                self.weak[i] = v;
                i
            }
            None => {
                self.weak.push(v);
                self.weak.len() - 1
            }
        }
    }

    /// Weak reference `i`'s object, where it is now; `None` once a
    /// collection has found it dead.
    pub fn weak_get(&self, i: usize) -> Option<Value> {
        let v = self.weak[i];
        v.is_ref().then_some(v)
    }

    /// The provenances the dead register words held let go
    /// (`crate::provenance`), after a collection has updated the weak
    /// references.
    pub(crate) fn provenance_swept(&mut self) {
        if self.provenance.is_empty() {
            return;
        }
        let weak = &self.weak;
        let released = self.provenance.swept(|i| weak[i].is_ref());
        for i in released {
            self.weak_release(i);
        }
    }

    /// Weak reference `i` no longer wanted: its number may be given again.
    pub fn weak_release(&mut self, i: usize) {
        self.weak[i] = WEAK_DEAD;
        self.weak_free.push(i);
    }

    /// A full collection: the old space and the nursery, and the code area
    /// too (a code collection, `collect_major`). What a caller asks for.
    pub fn collect(&mut self, extra_roots: &mut [&mut [Value]]) {
        self.collect_major(extra_roots, true);
    }

    /// A major collection that leaves the code area be: none of its objects
    /// freed, nor any traced; what they refer to in the old space found by
    /// its cards, as the static area's is.
    pub fn collect_old(&mut self, extra_roots: &mut [&mut [Value]]) {
        self.collect_major(extra_roots, false);
    }

    /// The interned symbols only the symbols table may need, each taken out
    /// of it for a major collection (`Value::FREE_PLACE` in its place), with
    /// its place and name: one nothing pins (`SymbolRef`), its global unbound,
    /// that a collection moves (an image's static ones are kept). What the
    /// collection finds no other way to is freed after
    /// ([`symbols_weakened`](Heap::symbols_weakened)).
    fn weaken_symbols(&mut self) -> Vec<(Place, Value, fixpt_memmgmt::names::NameId)> {
        let mut out = Vec::new();
        for i in 0..self.symbols.len {
            let s = self.table_get(Which::Symbols, i);
            let place = Place::new(i);
            if s == Value::FREE_PLACE || self.pins.pinned(symref::Held::Place(place)) || !self.table_get(Which::Globals, i).is_unbound() || !self.moves(s) {
                continue;
            }
            let n = self.symbol_text(s).expect("an interned symbol's name");
            self.table_set(Which::Symbols, i, Value::FREE_PLACE);
            out.push((place, s, n));
        }
        out
    }

    /// After a major collection: each symbol [`weaken_symbols`] took out
    /// put back where it is now, or, if nothing reached it (`survived` says
    /// [`WEAK_DEAD`]), freed: its name no longer its, its place to be given
    /// again. Then every name no symbol has and no holder holds is freed.
    ///
    /// [`weaken_symbols`]: Heap::weaken_symbols
    fn symbols_weakened(&mut self, weak: Vec<(Place, Value, fixpt_memmgmt::names::NameId)>, survived: Vec<Value>) {
        for ((place, _, n), now) in weak.into_iter().zip(survived) {
            if now == WEAK_DEAD {
                self.symbol_index.remove(&n);
                self.free_places.push(place);
            } else {
                self.table_set(Which::Symbols, place.index(), now);
            }
        }
        let index = &self.symbol_index;
        self.names.sweep(|n| index.contains_key(&n));
    }

    /// Cheney semispace copy of the old space and the nursery, and, if
    /// `code`, a mark and sweep of the code area. Compacts, which is also
    /// what makes a dumped image contiguous and relocation-free.
    fn collect_major(&mut self, extra_roots: &mut [&mut [Value]], code: bool) {
        // Nothing older than the nursery moves now (`young_only`).
        if self.young_only > 0 {
            if self.generational {
                self.collect_minor(extra_roots);
            }
            return;
        }
        self.assert_not_in_leaf("a major collection");
        let started = std::time::Instant::now();
        // The mutator's phase paused (`TODO.md` §252).
        let phase = fixpt_memmgmt::phases::collection("gc:major");
        if self.verify_barrier {
            self.verify_remembered().unwrap_or_else(|e| panic!("the write barrier missed a store: {e}"));
        }
        let before = self.used();
        self.peak_words = self.peak_words.max(before as u64);
        self.words_allocated += self.top.saturating_sub(self.top_after_gc) as u64 + (self.nursery_top - NURSERY_BASE) as u64;
        let from = self.active;
        let to = if self.active == 0 { MAX_SEMI_WORDS } else { 0 };
        let (remembered, stressed) = (self.remembered(), self.stressed());
        // A code collection scans the whole tables area: roots, all of them.
        if code {
            self.tables_all_dirty();
        }
        // The symbols only the table holds, out of it while the collection
        // runs: those it finds no other way to are freed after.
        let weak_symbols = self.weaken_symbols();
        // And the uninterned symbols no ref holds now, as roots no longer.
        self.release_unheld();
        let mem = self.mem.words_mut();
        let reaps = self.regions.live.len();
        let arenas: Vec<(usize, usize)> = self.regions.arena_ranges().collect();
        let owner = std::mem::take(&mut self.regions.owner);
        let mut c = Copier {
            base: self.base,
            from,
            to,
            free: 0,
            owner,
            new: vec![Vec::new(); reaps],
            marked: HashSet::default(),
            large_marks: HashSet::default(),
            large_gray: Vec::new(),
            code_marks: HashSet::default(),
            code_gray: Vec::new(),
            weak_pairs: Vec::new(),
            regions: &mut self.regions,
            minor: false,
            trace_code: code,
            crossing: &mut self.crossing,
            last_card: usize::MAX,
            cards_scanned: 0,
            barrier_cards: 0,
        };

        // `scan` and `c.free` are relative to `to`.
        let mut scan = 0usize;

        // Under the bug-finding policy, start to-space with a filler whose
        // size changes from one collection to the next, so that every object
        // moves at every collection. Otherwise a copying collector tends to
        // put each object back where it was, and a stale Value someone held
        // across a collection still finds its object, and the bug hides.
        if stressed {
            let pad = 1 + (self.gc_count as usize % 7);
            if self.top - self.active + pad <= self.semi {
                // A raw bloblet: a header, then a suffix the scan skips.
                mem[to] = make_header(const { layout::kind("bloblet") }, 0, (pad - 1) * 8);
                for i in 1..pad {
                    mem[to + i] = 0;
                }
                c.free = pad;
                scan = pad;
                c.crossed(to, pad);
            }
        }

        // Forward every root. Done by hand rather than through a closure so the
        // borrow checker stays out of the way in the hot loop.
        macro_rules! fwd {
            ($v:expr) => {{
                let v = $v;
                if v.is_ref() {
                    Self::copy_out(mem, &mut c, v)
                } else {
                    v
                }
            }};
        }

        for i in 0..self.roots.len() {
            self.roots[i] = fwd!(self.roots[i]);
        }
        for i in 0..self.sym_handles.len() {
            if let Some(v) = self.sym_handles[i] {
                self.sym_handles[i] = Some(fwd!(v));
            }
        }
        // The tables' chunks of the heap's own (`tables`), as roots; the
        // tables area's are scanned below.
        for chunk in self.globals.chunks.iter_mut().chain(self.symbols.chunks.iter_mut()) {
            if !tables::in_tables(chunk.index() - c.base) {
                *chunk = fwd!(*chunk);
            }
        }
        for slice in extra_roots.iter_mut() {
            for v in slice.iter_mut() {
                *v = fwd!(*v);
            }
        }
        // What the arenas hold is live, and stays where it is.
        for (lo, hi) in arenas {
            let mut at = lo;
            while at < hi {
                at += Self::scan_one(mem, at, &mut c);
            }
        }
        // Each field of the static area that held code that may be freed:
        // in a code collection, what it holds marked, and the field kept if
        // it still does; else kept as it is.
        let mut slots = std::mem::take(&mut self.static_code_slots);
        let mut sorted = self.static_code_sorted;
        if code {
            let mut k = 0;
            slots.retain(|&f| {
                k += 1;
                let v = Value(mem[f]);
                let held = remembered.kind(c.base, v) == Some(young::Held::Code);
                if held {
                    Self::copy_out(mem, &mut c, v);
                } else if k <= self.static_code_sorted {
                    sorted -= 1;
                }
                held
            });
        }
        // What the static area's mutable half holds is live too, and stays
        // where it is: only the cards that may refer to what moves (or to
        // code that may be freed), by either table, its remembered set
        // (each left in the second if it still does). So is what the code
        // area holds, by its cards, in a major collection that does not
        // collect it; one that does finds what is live there by tracing
        // from everything else, its cards no roots (a dead bloblet's card
        // would keep alive what it refers to, and so, round a cycle, the
        // bloblet).
        let older = young::OlderScan { table: &mut self.old_cards, remembered, major: true, slots: Some(&mut slots) };
        young::scan_dirty_cards(&mut self.cards, mem, &mut c, STATIC_MUTABLE_BASE, self.static_top, Some(older));
        // Those added since put in order: alone, then merged.
        let mut added = slots.split_off(sorted);
        if !added.is_empty() {
            added.sort_unstable();
            added.dedup();
            let old = std::mem::take(&mut slots);
            slots.reserve(old.len() + added.len());
            let (mut i, mut j) = (0, 0);
            while i < old.len() || j < added.len() {
                let next = if j == added.len() || (i < old.len() && old[i] <= added[j]) {
                    i += 1;
                    old[i - 1]
                } else {
                    j += 1;
                    added[j - 1]
                };
                if slots.last() != Some(&next) {
                    slots.push(next);
                }
            }
        }
        self.static_code_sorted = slots.len();
        self.static_code_slots = slots;
        if code {
            // What an image brought there is never freed (`code::Part::
            // fixed`): roots, as the static area's objects are, each traced
            // whole, so that what it refers to in the old space or the code
            // area is found though nothing else refers to it.
            for part in &self.code.parts {
                for &at in part.starts.iter().take_while(|&&at| at < part.fixed) {
                    if c.code_marks.insert(at) {
                        c.code_gray.push(at);
                    }
                }
            }
        } else {
            for part in &self.code.parts {
                let older = young::OlderScan { table: &mut self.old_cards, remembered: young::Remembered::NONE, major: true, slots: None };
                young::scan_code_cards(&mut self.cards, mem, &mut c, part.base, &part.starts, older);
            }
        }
        // The tables area, by its cards of either table; in a code
        // collection, all of them (`tables_all_dirty`, above), so that the
        // code its slots hold is marked.
        let older = young::OlderScan { table: &mut self.old_cards, remembered: young::Remembered::NONE, major: true, slots: None };
        young::scan_code_cards(&mut self.cards, mem, &mut c, TABLES_BASE, &self.tables.starts, older);

        // Scan to-space linearly, and each reap's new chunks, until neither
        // has anything left to scan: each may copy into the other.
        let mut reap_scan = vec![(0usize, 0usize); reaps];
        loop {
            let mut more = false;
            while scan < c.free {
                scan += Self::scan_one(mem, to + scan, &mut c);
                more = true;
            }
            // The code area's bloblets found live, scanned in place; and
            // the reaps' large objects, each from its run's start.
            while let Some(main) = c.code_gray.pop() {
                Self::scan_one(mem, main, &mut c);
                more = true;
            }
            while let Some(start) = c.large_gray.pop() {
                Self::scan_one(mem, start, &mut c);
                more = true;
            }
            for (h, rs) in reap_scan.iter_mut().enumerate() {
                while let Some(&(start, fill)) = c.new[h].get(rs.0) {
                    let at = rs.1.max(start);
                    if at < fill {
                        rs.1 = at + Self::scan_one(mem, at, &mut c);
                        more = true;
                    } else if rs.0 + 1 < c.new[h].len() {
                        *rs = (rs.0 + 1, 0);
                    } else {
                        rs.1 = at;
                        break;
                    }
                }
            }
            if !more {
                break;
            }
        }
        let large = Some((&c.regions.large_of, &c.large_marks));
        update_weak(mem, self.base, &mut self.weak, from, false, large);
        update_weak_pairs(mem, self.base, &c.weak_pairs, from, false, large);
        let survived: Vec<Value> = weak_symbols.iter().map(|&(_, s, _)| weak_moved(mem, self.base, s, from, false, large)).collect();
        // The code area's bloblets never move, so the update above keeps a
        // weak reference to one; one not found live is swept just below (in
        // a code collection: no other knows what is live there).
        for w in self.weak.iter_mut() {
            if code
                && w.is_bloblet()
                && !w.is_suffix_ref()
                && code::in_code_area(w.index() - self.base)
                && find_main(mem, w.index() - self.base).is_ok_and(|main| !c.code_marks.contains(&main))
            {
                *w = WEAK_DEAD;
            }
        }
        let Copier { free, new, marked, large_marks, code_marks, cards_scanned, barrier_cards, .. } = c;
        if code {
            self.sweep_code(&code_marks);
            self.code_live = self.code.used();
            // A live bloblet's fields were moved on as it was traced, each
            // card of the second table still marked where they refer to the
            // old space; one of the first, whose young referents are old
            // now, moved to the second (the next scan of the cards sorts
            // them).
            self.code_cards_aged();
        }
        self.provenance_swept();
        // Ended reaps' chunks no reference was found into may be reused;
        // the rest wait for a collection that finds none.
        self.regions.quarantine_ends(&marked);
        // The heap's pinned objects not reached given back; the rest stay
        // where they are.
        let (kept, dead): (Vec<(usize, usize)>, Vec<(usize, usize)>) = std::mem::take(&mut self.regions.pinned).into_iter().partition(|(start, _)| large_marks.contains(start));
        self.large_runs_given_back(dead);
        self.regions.pinned = kept;

        // Each reap's old chunks given back, its new ones in their place:
        // the last is its current chunk, which machine code allocates in.
        for (h, mut chunks) in new.into_iter().enumerate() {
            if !self.regions.reap[h] {
                continue;
            }
            // Its large objects not reached given back; the rest stay.
            let (kept, dead): (Vec<(usize, usize)>, Vec<(usize, usize)>) = std::mem::take(&mut self.regions.large[h]).into_iter().partition(|(start, _)| large_marks.contains(start));
            self.large_runs_given_back(dead);
            self.regions.large[h] = kept;
            let old: Vec<(usize, usize)> = self.regions.chunks_of(h).collect();
            let old_current = self.regions.current(h).map_or(0, |(start, fill)| fill - start);
            // Every reference into them has been moved on: they may be
            // reused at once.
            for (start, _) in old {
                self.mem.release(start..start + regions::CHUNK_WORDS);
                self.regions.reap_free.push(start);
            }
            let current = chunks.pop();
            let r = &mut self.regions;
            r.set_slot(h, current.map_or([0, 0], |(start, fill)| [fill, start + regions::CHUNK_WORDS]));
            let new_current = current.map_or(0, |(start, fill)| fill - start);
            // Allocated before, as `region_words` counts: what was current,
            // though copied. What is current now is not counted yet.
            r.words = r.words + old_current as u64 - new_current as u64;
            for &(start, _) in chunks.iter().chain(current.iter()) {
                r.owner.insert(start, h);
            }
            r.live[h] = chunks;
        }
        self.regions.reap_taken = 0;

        self.active = to;
        self.top = to + free;
        self.gc_count += 1;
        self.words_copied += free as u64;
        phase.copied(free as u64);
        // The nursery emptied into the old space; no card of it dirty.
        self.nursery_top = NURSERY_BASE;
        self.card_budget = card_budget_of(self.nursery_words);
        self.clear_cards(to, to + free);
        self.clear_cards(STATIC_BASE, self.immutable_top);

        // The next major collection after `major_budget` is allocated, in
        // proportion to the most found live across the spaces it reclaims
        // (the code area swept above; code outside the heap as last known):
        // the old space room for that and a nursery's promotion before its
        // threshold, so that the threshold does not come first.
        self.outside_taken = 0;
        self.top_after_gc = self.top;
        self.budget_from(free);
        self.symbols_weakened(weak_symbols, survived);
        let nanos = started.elapsed().as_nanos() as u64;
        self.gc_nanos += nanos;
        self.max_major_nanos = self.max_major_nanos.max(nanos);
        self.traced("major", self.gc_count, nanos, free, before, (cards_scanned, barrier_cards));
    }

    /// For `FIXPT_GC_TRACE`: a line for the collection just made, of `kind`
    /// and number `n`, which took `nanos` and copied `copied` words, the
    /// heap having `before` words in use as it started, and scanned `cards`
    /// dirty cards (of 64 words each), the first count every one, the
    /// second those of the barrier's mark, which the card budget bounds.
    pub(crate) fn traced(&self, kind: &str, n: u64, nanos: u64, copied: usize, before: usize, cards: (usize, usize)) {
        let (cards, barrier) = cards;
        if self.trace {
            let m = |w: usize| w as f64 / 1e6;
            eprintln!(
                "; gc {kind} {n}: {:.2} ms, {:.2} M words copied, {:.2} M in use before, {:.2} M after, {cards} dirty cards, {barrier} the barrier's",
                nanos as f64 / 1e6,
                m(copied),
                m(before),
                m(self.used())
            );
        }
    }

    /// For machine code that allocates without calling in (`fixpt-native`):
    /// where `top` is. The address holds while the heap does not move.
    pub fn top_address(&mut self) -> *mut usize {
        if self.generational { &mut self.nursery_top } else { &mut self.top }
    }

    /// How far machine code may take `top` before it must call in to
    /// allocate: short of where a safepoint would collect, so that
    /// collection comes when it would have, whichever machine runs the
    /// program, and runs compare. (Machine code needs no headroom, and could
    /// go to the end of the semispace; a program that allocates mostly
    /// inline would then collect less often, but at other points than the
    /// Rust machine.) 0 while the stress policy is on (`gc_every`), or
    /// collection is inhibited: then every allocation calls in.
    pub fn inline_limit(&self) -> usize {
        if self.stressed() || self.inhibited > 0 || (self.generational && self.card_budget <= 0) {
            0
        } else if self.generational {
            NURSERY_BASE + self.nursery_words
        } else {
            self.active + COLLECT_THRESHOLD.0 * self.semi / COLLECT_THRESHOLD.1
        }
    }

    /// As [`inline_limit`](Heap::inline_limit), for code that must allocate
    /// exactly where the Rust machine's safepoints would not collect
    /// (`fixpt_native::wasm`): 0 unless the heap is generational, nothing
    /// confines it to the nursery, and no collection is due for another
    /// reason (a major one, the code area's), which allocation in the
    /// nursery or a region's current chunk does not change. Then a
    /// safepoint collects exactly when the nursery's top is at or past it.
    pub fn inline_limit_strict(&self) -> usize {
        if !self.generational || self.young_only > 0 || self.major_due() || self.code_due() {
            0
        } else {
            self.inline_limit()
        }
    }

    /// Words allocated since the heap was made: in the semispaces and the
    /// nursery, in regions, and in the code area.
    pub fn allocated(&self) -> u64 {
        self.words_allocated
            + self.top.saturating_sub(self.top_after_gc) as u64
            + (self.nursery_top - NURSERY_BASE) as u64
            + self.region_words()
            + self.code.allocated
    }

    /// Collections made, minor and major.
    #[inline(always)]
    pub fn collections(&self) -> u64 {
        self.gc_count + self.minor_count
    }

    /// A count that grows whenever what this heap holds may have moved:
    /// each collection, and each image it was made of or had spliced in,
    /// counted past the count the heap that made the image had, since an
    /// image's objects are not where that heap had them (Heist's
    /// `fixpt-mapping-in-dump.md`). What a table hashed by address stamps
    /// itself with (`fixpt_runtime::eqtable`, `intern_datum`'s): one whose
    /// stamp is not this count rehashes before it is read. So no stamp in
    /// an image is current once it is loaded, whatever the loader's count.
    #[inline(always)]
    pub fn move_count(&self) -> u64 {
        self.collections() + self.image_moves
    }

    /// An image whose heap's count was `moves` loaded or spliced in: this
    /// heap's count past it, and past its own.
    pub fn moved_by_image(&mut self, moves: u64) {
        self.image_moves += moves + 1;
    }

    /// The semispace's size in words, for reports.
    pub fn semispace_words(&self) -> usize {
        self.semi
    }

    /// Forward the references in the object or pair that starts at `at`;
    /// its size. The first word at a boundary is either a header (an object
    /// follows) or an ordinary Value (a pair cell follows); see `value.rs` on
    /// why tag 110 is reserved to make this unambiguous.
    #[inline(always)]
    fn scan_one(mem: &mut [u64], at: usize, c: &mut Copier) -> usize {
        let w = mem[at];
        if is_header(w) {
            // The collector needs only `F` and `B`: trace the fields, skip
            // the suffix. It never asks what kind of object this is.
            let main = at + is_extension(w) as usize;
            let head = read_head(mem, main);
            // A weak pair's car is not traced: noted, to be moved on or
            // cleared once everything live is copied.
            let first = if head.kind == const { layout::kind("weak-pair") } {
                c.weak_pairs.push(main);
                1
            } else {
                0
            };
            for i in first..head.fields {
                let v = Value(mem[main + 1 + i]);
                if v.is_ref() {
                    // Written only if moved: a page of what never moves (the
                    // code area, the image's, mapped from its file) is not
                    // written by a collection that finds nothing in it moved.
                    let to = Self::copy_out(mem, c, v).raw();
                    if to != v.raw() {
                        mem[main + 1 + i] = to;
                    }
                }
            }
            head.size()
        } else {
            for i in 0..2 {
                let v = Value(mem[at + i]);
                if v.is_ref() {
                    let to = Self::copy_out(mem, c, v).raw();
                    if to != v.raw() {
                        mem[at + i] = to;
                    }
                }
            }
            2
        }
    }

    /// Copy one object out of from-space, or out of a live reap's old
    /// chunks, if it is not already; leaving a forwarding pointer behind.
    /// Returns where it is now. Anything else (an arena's, or a reference an
    /// ended region left) stays as it is.
    ///
    /// A forwarding pointer always records where the object's *main header*
    /// went, whichever kind of pointer found it.
    #[inline(always)]
    fn copy_out(mem: &mut [u64], c: &mut Copier, v: Value) -> Value {
        // A suffix ref: its owner forwarded as any bloblet pointer, and the
        // ref rebuilt over the owner's new place, its offset kept.
        if v.is_suffix_ref() {
            let o = Self::copy_out_object(mem, c, Value::bloblet(v.owner() + c.base));
            return rebuilt(c.base, v, o);
        }
        Self::copy_out_object(mem, c, v)
    }

    /// [`copy_out`](Self::copy_out) of a pair or a bloblet pointer.
    #[inline(always)]
    fn copy_out_object(mem: &mut [u64], c: &mut Copier, v: Value) -> Value {
        // Every reference a collection traces is to this heap's memory: one
        // past it is another heap's (each heap's memory its own address
        // space, `MEM_WORDS` words), never followed, nor kept alive, so it
        // would dangle once that heap is dropped. Refused where it is met,
        // a minor collection's too, rather than taken for a reference an
        // ended region left.
        let i = v.index().wrapping_sub(c.base);
        if i >= MEM_WORDS {
            another_heaps(v, c.base);
        }
        let young = young::is_young(i);
        // A minor collection copies the nursery's objects, and only them.
        if c.minor && !young {
            return v;
        }
        let reap = if young || (c.from..c.from + MAX_SEMI_WORDS).contains(&i) {
            None
        } else if in_static(i) {
            // It never moves, and is scanned whole as a root.
            return v;
        } else if tables::in_tables(i) {
            // A chunk of the tables area: never moves, scanned by its cards.
            return v;
        } else if code::in_code_area(i) {
            // It never moves: marked, and scanned once, in a code
            // collection; else live, what it refers to found by its cards.
            debug_assert!(v.tag() == TAG_BLOBLET, "only bloblets are in the code area");
            if c.trace_code {
                code::mark_code(mem, i, &mut c.code_marks, &mut c.code_gray);
            }
            return v;
        } else if i >= REAP_BASE {
            // A bloblet with no suffix is pointed at one past its fields,
            // which may be the next chunk; its last field is not.
            let within = if v.is_pair() { i } else { i - 1 };
            let chunk = within & !(regions::CHUNK_WORDS - 1);
            // A live reap's large object: not copied, but marked where it
            // is, and scanned there once.
            if let Some(&start) = c.regions.large_of.get(&chunk) {
                if c.large_marks.insert(start) {
                    c.large_gray.push(start);
                }
                return v;
            }
            match c.owner.get(&chunk) {
                Some(&h) => Some(h),
                None => {
                    // A reference an ended reap left: not followed, but
                    // its run not reused while it is there.
                    if let Some(&start) = c.regions.quarantine.get(&chunk) {
                        c.marked.insert(start);
                    }
                    return v;
                }
            }
        } else {
            return v;
        };
        if v.is_pair() {
            let first = Value(mem[i]);
            if first.is_forward() {
                return Value::pair(first.index() + c.base);
            }
            let dst = c.alloc(reap, 2);
            mem[dst] = mem[i];
            mem[dst + 1] = mem[i + 1];
            mem[i] = Value::forward(dst).raw();
            return Value::pair(dst + c.base);
        }
        // A bloblet pointer, at the start of the suffix. Find the header, by
        // the trailer or the backward scan, and copy as any object. Leave a
        // second forward just before the suffix, so that the next pointer to
        // this bloblet finds it in one step, trailer or not.
        debug_assert!(v.tag() == TAG_BLOBLET);
        let new_main = match find_main(mem, i) {
            Err(done) => done,
            Ok(main) => {
                let new_main = Self::copy_object(mem, main, c, reap);
                if i - 1 != main {
                    mem[i - 1] = Value::forward(new_main).raw();
                }
                new_main
            }
        };
        let head = read_head(mem, new_main);
        Value::bloblet(new_main + 1 + head.fields + c.base)
    }

    /// Copy the object whose main header is at `main`, unless it has been
    /// already: to to-space, or to reap `reap`'s new chunks. Returns its
    /// main header's new index.
    fn copy_object(mem: &mut [u64], main: usize, c: &mut Copier, reap: Option<usize>) -> usize {
        let first = Value(mem[main]);
        if first.is_forward() {
            return first.index();
        }
        let head = read_head(mem, main);
        let start = main - head.pre;
        let words = head.size();
        let dst = c.alloc(reap, words);
        mem.copy_within(start..start + words, dst);
        let new_main = dst + head.pre;
        mem[main] = Value::forward(new_main).raw();
        new_main
    }

    /// Large objects' runs, a reap's or pinned, `(start, end)`, that a full
    /// collection did not reach: their pages given back to the system, and
    /// the runs to reuse.
    fn large_runs_given_back(&mut self, dead: Vec<(usize, usize)>) {
        for (start, end) in dead {
            let k = (end - start).div_ceil(regions::CHUNK_WORDS);
            // A file mapped there: the memory the heap's again, zeros.
            match self.regions.mapped.remove(&start) {
                Some(addr) => {
                    assert!(self.mem.map_anonymous(start..start + k * regions::CHUNK_WORDS), "a mapped file's run made anonymous again");
                    fixpt_memmgmt::bus::unwatch(addr);
                }
                None => self.mem.release(start..start + k * regions::CHUNK_WORDS),
            }
            for i in 0..k {
                self.regions.large_of.remove(&(start + i * regions::CHUNK_WORDS));
            }
            self.regions.reap_run_free(start, k);
        }
    }

    // ------------------------------------------------------- image support
    /// The live prefix of the active semispace, ready to be written out as-is.
    /// The live words, globals, symbols and roots, with every reference
    /// rebased as though the active semispace began at word 0: an image's
    /// contents, which `from_image` loads at word 0. Raw suffix words are
    /// left as they are.
    pub fn image_parts(&self) -> (Vec<u64>, Vec<Value>, Vec<Value>, Vec<Value>) {
        self.image_parts_at(0, 0)
    }

    /// [`image_parts`](Heap::image_parts), its references addresses of a
    /// heap whose memory starts at word `to` (`0`, or
    /// [`image_base_word`](Heap::image_base_word)), the old space's words
    /// (and the nursery's after them) at word `old_at` of it: the start of
    /// its active semispace, or of its static area, for an image whose old
    /// space is to be static where it is read (`TODO.md` §161).
    pub fn image_parts_at(&self, to: usize, old_at: usize) -> (Vec<u64>, Vec<Value>, Vec<Value>, Vec<Value>) {
        assert_eq!(self.all_live_regions(), 0, "an image is made with no region live");
        assert!(old_at == 0 || self.static_top == STATIC_BASE, "an old space made static where there is a static area already");
        let rebase = self.image_rebase(to, old_at);
        let (old, young) = (self.top - self.active, self.nursery_top - NURSERY_BASE);
        let mut words = Vec::with_capacity(old + young);
        words.extend_from_slice(&self.mem.words()[self.active..self.top]);
        words.extend_from_slice(&self.mem.words()[NURSERY_BASE..self.nursery_top]);
        map_refs(&mut words, &rebase);
        let all = |vs: &[Value]| vs.iter().map(|v| rebase(*v)).collect::<Vec<_>>();
        (words, all(&self.table_values(Which::Globals)), all(&self.table_values(Which::Symbols)), all(&self.roots))
    }

    /// The code area as an image carries it: each part's words, rebased as
    /// [`image_parts`](Heap::image_parts) rebases the rest, and its free
    /// blocks, each from the part's start. It does not move: a reference
    /// into it counts from where the heap's memory starts.
    pub fn image_code(&self, to: usize, old_at: usize) -> [(Vec<u64>, Vec<(usize, usize)>); 2] {
        let rebase = self.image_rebase(to, old_at);
        self.code_image().map(|(mut words, free)| {
            map_refs(&mut words, &rebase);
            (words, free)
        })
    }

    /// The static area as an image carries it: its words, rebased as
    /// [`image_parts_at`](Heap::image_parts_at) rebases the rest. It does
    /// not move: a reference into it counts from where the heap's memory
    /// starts.
    pub fn image_static(&self, to: usize, old_at: usize) -> [Vec<u64>; 2] {
        [(STATIC_BASE, self.immutable_top), (STATIC_MUTABLE_BASE, self.static_top)].map(|(lo, hi)| {
            let mut words = self.mem.words()[lo..hi].to_vec();
            map_refs(&mut words, self.image_rebase(to, old_at));
            words
        })
    }

    /// The old space's objects (and the nursery's), as an image whose words
    /// are all its static area's (`TODO.md` §161): each object in the half
    /// its kind or its frozen fields say (`layout::settable`), every
    /// reference addresses of a heap whose memory starts at word `to`, as
    /// [`image_parts_at`](Heap::image_parts_at) makes them; its globals,
    /// symbols and roots so too; and its code area, as
    /// [`image_code`](Heap::image_code) makes it. For a heap of its own made
    /// to be an image, with no static area of its own.
    #[allow(clippy::type_complexity)]
    pub fn image_split_static(&self, to: usize) -> ([Vec<u64>; 2], Vec<Value>, Vec<Value>, Vec<Value>, [(Vec<u64>, Vec<(usize, usize)>); 2]) {
        assert_eq!(self.all_live_regions(), 0, "an image is made with no region live");
        assert!(self.immutable_top == STATIC_BASE && self.static_top == STATIC_MUTABLE_BASE, "an old space made static where there is a static area already");
        let mem = self.mem.words();
        // Each object: where it is, how long, and which half it goes in.
        let mut objects: Vec<(usize, usize, usize)> = Vec::new();
        for (lo, hi) in [(self.active, self.top), (NURSERY_BASE, self.nursery_top)] {
            let mut at = lo;
            while at < hi {
                let w = mem[at];
                let (n, immutable) = if is_header(w) {
                    let main = at + is_extension(w) as usize;
                    let head = read_head(mem, main);
                    // Immutable if neither its fields nor its suffix may be
                    // written: a string's or a bytevector's characters may
                    // be, whatever its kind says of its fields (Heist's
                    // `fixpt-mapping-in-dump.md`: that half is mapped
                    // read-only where the image is resumed).
                    let fields = !layout::settable(head.kind) || head.fields_frozen;
                    (head.size(), fields && (!layout::suffix_written(head.kind) || head.suffix_frozen))
                } else {
                    (2, false)
                };
                objects.push((at, n, if immutable { 0 } else { 1 }));
                at += n;
            }
        }
        // The interned symbols first in the immutable half, together: what
        // a load reads of every symbol (its name's text and its hash,
        // `splice`) is then on a few pages, not on most of the half (the
        // front end's, with their names: 153 pages, not 1,604). An
        // object by a reference to it, as `goes` finds it below.
        let mut first = vec![false; objects.len()];
        let object_of = |i: usize| objects.partition_point(|&(at, _, _)| at < i).checked_sub(1);
        for sym in self.symbols() {
            let i = sym.index() - self.base;
            if let Some(k) = object_of(i).filter(|&k| objects[k].2 == 0 && i <= objects[k].0 + objects[k].1) {
                first[k] = true;
            }
        }
        // Each object, where it is and where it goes, by where it is.
        let mut moved: Vec<(usize, usize)> = Vec::with_capacity(objects.len());
        let mut halves = [Vec::new(), Vec::new()];
        for pass in [true, false] {
            for (k, &(at, n, half)) in objects.iter().enumerate() {
                if first[k] == pass {
                    moved.push((at, [STATIC_BASE, STATIC_MUTABLE_BASE][half] + halves[half].len()));
                    halves[half].extend_from_slice(&mem[at..at + n]);
                }
            }
        }
        moved.sort_unstable();
        // Where word `i` of an object of the old space or the nursery goes:
        // a pair's reference is to its first word, a bloblet's past its
        // header (to its suffix, which for one with none is where the next
        // object starts), so of the last object that starts before it.
        let goes = |i: usize, pair: bool| -> usize {
            let k = moved.partition_point(|&(at, _)| if pair { at <= i } else { at < i }) - 1;
            let (at, to) = moved[k];
            to + (i - at)
        };
        let base = self.base;
        let code_shift = (base as u64).wrapping_sub(to as u64) << 3;
        let rebase = |v: Value| -> Value {
            if !v.is_ref() {
                return v;
            }
            if v.is_suffix_ref() {
                let o = v.owner();
                let o = if code::in_code_area(o) || in_static(o) { o } else { goes(o, false) };
                return Value::suffix_ref(o, v.offset()).expect("an image is smaller than the heap");
            }
            let i = v.index() - base;
            if code::in_code_area(i) || in_static(i) {
                Value(v.raw().wrapping_sub(code_shift))
            } else {
                Value(v.raw() - ((v.index() as u64) << 3) + (((to + goes(i, v.is_pair())) as u64) << 3))
            }
        };
        for h in &mut halves {
            map_refs(h, &rebase);
        }
        let all = |vs: &[Value]| vs.iter().map(|v| rebase(*v)).collect::<Vec<_>>();
        let code = self.code_image().map(|(mut words, free)| {
            map_refs(&mut words, &rebase);
            (words, free)
        });
        (halves, all(&self.table_values(Which::Globals)), all(&self.table_values(Which::Symbols)), all(&self.roots), code)
    }

    /// A reference, as an image has it: as though the active semispace
    /// began at word `old_at`, the nursery after it; into the code area or
    /// the static area, from where the heap's memory starts.
    fn image_rebase(&self, to: usize, old_at: usize) -> impl Fn(Value) -> Value {
        // The old space, then the nursery after it, as one run of words.
        let (active, base) = (self.active, self.base);
        let old = self.top - active;
        // `to` may be past `base`: each by wrapping, as a difference.
        let shift = ((base + active) as u64).wrapping_sub(to as u64 + old_at as u64) << 3;
        let young_shift = ((base + NURSERY_BASE) as u64).wrapping_sub(to as u64 + old_at as u64 + old as u64) << 3;
        let code_shift = (base as u64).wrapping_sub(to as u64) << 3;
        // A suffix ref's owner counts from where the heap's memory starts,
        // not an address: moved as the words are, by their index.
        let rebase_owner = move |r: Value| {
            let o = r.owner();
            let o = if code::in_code_area(o) || in_static(o) {
                o
            } else if young::is_young(o) {
                o - NURSERY_BASE + old + old_at
            } else {
                o - active + old_at
            };
            Value::suffix_ref(o, r.offset()).expect("an image is smaller than the heap")
        };
        move |v: Value| match v.is_ref() {
            true if v.is_suffix_ref() => rebase_owner(v),
            true if code::in_code_area(v.index() - base) || in_static(v.index() - base) => Value(v.raw().wrapping_sub(code_shift)),
            true if young::is_young(v.index() - base) => Value(v.raw().wrapping_sub(young_shift)),
            true => Value(v.raw().wrapping_sub(shift)),
            false => v,
        }
    }

    /// The explicit roots, in order: part of an image, since a runtime
    /// finds its own by position (`fixpt_runtime::ERROR_RTD_ROOT`).
    pub fn roots_slice(&self) -> &[Value] {
        &self.roots
    }

    pub fn live_words(&self) -> &[u64] {
        &self.mem.words()[self.active..self.top]
    }

    /// Where the heap's memory starts, in words.
    pub fn base_word(&self) -> usize {
        self.base
    }

    /// Where an image's references are made for, in words, whatever heap
    /// it is made of: the fixed base, where a process's first heap is, so
    /// that one loaded there moves nothing (`TODO.md` §160).
    pub fn image_base_word() -> usize {
        FIXED_BASE / 8
    }

    /// The interned symbols, in the order of their places.
    pub fn symbols(&self) -> Vec<Value> {
        self.table_values(Which::Symbols).into_iter().filter(|&s| s != Value::FREE_PLACE).collect()
    }


    /// Rebuild a heap from a dumped image. `words` is the live region; the
    /// references inside it are already base-relative, so nothing is relocated.
    pub fn from_image(
        words: &[u64],
        globals: Vec<Value>,
        symbols: Vec<Value>,
        roots: Vec<Value>,
    ) -> Result<Heap, String> {
        Self::from_image_with_code(words.len(), |w| w.copy_from_slice(words), [&[], &[]], Default::default(), globals, symbols, roots, 0, &[], &Default::default())
    }

    /// The same, with the code area an image carries (`image_code`), and
    /// the live region's `n_words` written in place by `fill`: an image's
    /// bytes go straight to where they are kept, not by a `Vec` of them.
    pub fn from_image_with_code(
        n_words: usize,
        fill: impl FnOnce(&mut [u64]),
        statics: [&[u64]; 2],
        code: [(Vec<u64>, Vec<(usize, usize)>); 2],
        globals: Vec<Value>,
        symbols: Vec<Value>,
        roots: Vec<Value>,
        image_base: usize,
        fixups: &[usize],
        texts: &crate::image::ImageTexts,
    ) -> Result<Heap, String> {
        let mut semi = DEFAULT_SEMI_WORDS;
        while semi < n_words {
            semi *= 2;
        }
        if code.iter().any(|(w, _)| w.len() > CODE_WORDS / 2) {
            return Err("its code area is larger than a heap's".into());
        }
        let mut heap = Heap::with_semispace(semi);
        // An image's references are addresses of a heap at `image_base`:
        // here, of where it is loaded. At the same base, only the words
        // `fixups` names are touched (`TODO.md` §160), but where
        // `FIXPT_IMAGE_RELOCATE` asks for the walk.
        let shift = (heap.base as u64).wrapping_sub(image_base as u64) << 3;
        let walk = shift != 0 || relocating();
        // A suffix ref's owner is an index already, of a heap loaded at word
        // 0: left as it is. A call-out is the call-out itself, encoded
        // (`Value::callout`): left as it is too.
        let relocate = |v: Value| match v.is_ref() && !v.is_suffix_ref() {
            true => Value(v.raw().wrapping_add(shift)),
            false => v,
        };
        fill(&mut heap.mem.words_mut()[..n_words]);
        let [immutable, mutable] = statics;
        if immutable.len() > STATIC_WORDS / 2 || mutable.len() > STATIC_WORDS / 2 {
            return Err("its static area is larger than a heap's".into());
        }
        heap.mem.words_mut()[STATIC_BASE..STATIC_BASE + immutable.len()].copy_from_slice(immutable);
        heap.mem.words_mut()[STATIC_MUTABLE_BASE..STATIC_MUTABLE_BASE + mutable.len()].copy_from_slice(mutable);
        heap.immutable_top = STATIC_BASE + immutable.len();
        heap.static_top = STATIC_MUTABLE_BASE + mutable.len();
        let mut code = code;
        if walk {
            map_refs(&mut heap.mem.words_mut()[..n_words], relocate);
            map_refs(&mut heap.mem.words_mut()[STATIC_BASE..heap.immutable_top], relocate);
            map_refs(&mut heap.mem.words_mut()[STATIC_MUTABLE_BASE..heap.static_top], relocate);
            for (w, _) in &mut code {
                map_refs(w, relocate);
            }
        } else {
            for &p in fixups {
                let w = match code::part_of(p) {
                    Some((k, i)) => &mut code[k].0[i],
                    None => &mut heap.mem.words_mut()[p],
                };
                *w = relocate(Value(*w)).raw();
            }
        }
        // Its texts by their numbers here, where any is another.
        let numbers = texts.numbers(&heap);
        if let Some(numbers) = &numbers {
            for &p in &texts.places {
                let w = match code::part_of(p) {
                    Some((k, i)) => &mut code[k].0[i],
                    None => &mut heap.mem.words_mut()[p],
                };
                *w = crate::image::retext(numbers, Value(*w))?.raw();
            }
        }
        let retext = |v: Value| numbers.as_ref().map_or(Ok(v), |m| crate::image::retext(m, v));
        heap.top = n_words;
        // What the image holds counts as live, not as allocated.
        heap.budget_from(n_words);
        heap.cross_all(0, n_words);
        heap.cross_all(STATIC_BASE, heap.immutable_top);
        heap.cross_all(STATIC_MUTABLE_BASE, heap.static_top);
        heap.remember_moving(STATIC_MUTABLE_BASE, heap.static_top);
        heap.roots = roots.into_iter().map(|r| retext(relocate(r))).collect::<Result<_, _>>()?;
        heap.code_from_image(code)?;
        // What its code refers to that moves remembered, as by the barrier.
        for (lo, hi) in heap.code.parts.each_ref().map(|p| (p.base, p.top)) {
            heap.remember_moving(lo, hi);
        }
        if heap.immutable_top > STATIC_BASE {
            heap.fix_code();
        }
        // The tables, the image's: in the tables area.
        for g in globals {
            heap.table_push(Which::Globals, retext(relocate(g))?, true);
        }
        for s in symbols {
            heap.table_push(Which::Symbols, relocate(s), true);
        }
        heap.symbol_index = SymbolIndex::with_capacity_and_hasher(heap.symbols.len, Default::default());
        for i in 0..heap.symbols.len {
            let s = heap.table_get(Which::Symbols, i);
            if s == Value::FREE_PLACE {
                heap.free_places.push(Place::new(i));
                continue;
            }
            let n = heap.symbol_text(s).ok_or("an interned symbol named by no text")?;
            heap.symbol_index.insert(n, Place::new(i));
        }
        heap.code_stub_found();
        Ok(heap)
    }

    /// Walk the whole live region and check it is structurally sound. Used by
    /// `fixpt image verify`, after every collection under `gc-stress`, and in
    /// tests — it is the cheapest way to catch a scan that desynchronised.
    pub fn verify(&self) -> Result<(), String> {
        self.verify_range(self.active, self.top)?;
        self.verify_range(STATIC_BASE, self.immutable_top).map_err(|e| format!("in the static area's immutable half: {e}"))?;
        self.verify_immutable()?;
        self.verify_range(STATIC_MUTABLE_BASE, self.static_top).map_err(|e| format!("in the static area's mutable half: {e}"))?;
        self.verify_range(NURSERY_BASE, self.nursery_top).map_err(|e| format!("in the nursery: {e}"))?;
        for (lo, hi) in self.regions.ranges() {
            self.verify_range(lo, hi).map_err(|e| format!("in a region: {e}"))?;
        }
        for p in &self.code.parts {
            self.verify_range(p.base, p.top).map_err(|e| format!("in the code area: {e}"))?;
        }
        self.verify_tables()?;
        self.verify_range(TABLES_BASE, self.tables.top).map_err(|e| format!("in the tables area: {e}"))?;
        for (i, g) in self.table_values(Which::Globals).into_iter().enumerate() {
            self.check_ref(g, i)
                .map_err(|e| format!("global {i}: {e}"))?;
        }
        for (i, s) in self.table_values(Which::Symbols).into_iter().enumerate() {
            if s == Value::FREE_PLACE {
                if !self.table_get(Which::Globals, i).is_unbound() {
                    return Err(format!("free place {i}'s global is bound"));
                }
                continue;
            }
            if !self.is_a(s, ObjType::Symbol) {
                return Err(format!("symbol table entry {i} is not a symbol"));
            }
        }
        Ok(())
    }

    /// The objects and pairs from `lo` up to `top`, walked and checked.
    fn verify_range(&self, lo: usize, top: usize) -> Result<(), String> {
        let mut scan = lo;
        while scan < top {
            let w = self.word(scan);
            if is_header(w) {
                let main = scan + is_extension(w) as usize;
                if main >= top || !is_header(self.word(main)) || is_extension(self.word(main)) {
                    return Err(format!("the extension word at {scan} is not followed by a main header"));
                }
                if is_extension(w) != header_is_large(self.word(main)) {
                    return Err(format!("the header at {main} disagrees with its extension word"));
                }
                let head = read_head(self.mem.words(), main);
                if scan + head.size() > top {
                    return Err(format!("object at {scan} runs past the end of the heap"));
                }
                for i in 0..head.fields {
                    let v = self.slot(main + 1 + i);
                    if v.tag() == TAG_TRAILER {
                        if i + 1 != head.fields {
                            return Err(format!("a trailer at word {} is not the last field", main + 1 + i));
                        }
                        let dist = layout::T_DISTANCE.get(v.raw()) as usize;
                        if dist != head.fields {
                            return Err(format!("the trailer of the object at {main} says {dist}, not {}", head.fields));
                        }
                    }
                    self.check_ref(v, main)?;
                }
                scan += head.size();
            } else {
                if scan + 2 > top {
                    return Err(format!("pair at {scan} runs past the end of the heap"));
                }
                self.check_ref(self.slot(scan), scan)?;
                self.check_ref(self.slot(scan + 1), scan)?;
                scan += 2;
            }
        }
        Ok(())
    }

    /// Whether `v` may be shown without reading outside what the heap
    /// holds: an immediate or fixnum, or a reference into what it has
    /// allocated (the old space, the nursery, a live region, the code
    /// area). For a debugger, which shows words it does not know to be
    /// values (`fixpt_native::direct::fixpt_debug_show`).
    pub fn plausible(&self, v: Value) -> bool {
        use crate::value::{TAG_FIXNUM, TAG_IMMEDIATE, TAG_PAIR, TAG_SUFFIX_REF};
        match v.tag() {
            TAG_FIXNUM | TAG_IMMEDIATE => return true,
            TAG_PAIR | TAG_BLOBLET | TAG_SUFFIX_REF => {}
            _ => return false,
        }
        let Some(i) = (if v.is_suffix_ref() { Some(v.owner()) } else { v.index().checked_sub(self.base) }) else { return false };
        let within = |lo: usize, hi: usize| if v.is_bloblet() { i > lo && i <= hi } else { i >= lo && i < hi };
        within(self.active, self.top)
            || within(NURSERY_BASE, self.nursery_top)
            || self.regions.ranges().into_iter().any(|(lo, hi)| within(lo, hi))
            || self.code.parts.iter().any(|p| within(p.base, p.top))
    }

    fn check_ref(&self, v: Value, at: usize) -> Result<(), String> {
        if v.is_forward() {
            return Err(format!(
                "forwarding pointer survived a collection, at word {at}"
            ));
        }
        // A suffix ref names a live bloblet whose suffix covers its offset.
        if v.is_suffix_ref() {
            let o = Value::bloblet(v.owner() + self.base);
            self.check_ref(o, at).map_err(|e| format!("the owner of suffix ref {v:?}: {e}"))?;
            if Self::in_region_area(v.owner()) {
                return Ok(());
            }
            let bytes = self.bloblet_head(o).bytes;
            if v.offset() >= bytes {
                return Err(format!("suffix ref {v:?} at word {at} is past its owner's {bytes} bytes"));
            }
            return Ok(());
        }
        // A region's objects are checked as its chunks are walked; and a
        // reference to one ended may linger, unused, in what is dead.
        if v.is_ref() && Self::in_region_area(self.ix(v)) {
            return Ok(());
        }
        // The code area's objects are checked as it is walked: a reference
        // into it, only that it is within what is walkable.
        if v.is_bloblet() && code::in_code_area(self.ix(v)) {
            let i = self.ix(v);
            if !self.code.parts.iter().any(|p| (p.base..=p.top).contains(&i)) {
                return Err(format!("dangling reference {v:?} into the code area at word {at}"));
            }
            return Ok(());
        }
        if v.is_ref() {
            // A bloblet with no suffix is pointed at one past its last field,
            // which for the last object in the heap is the top itself.
            let (lo, hi) = if young::is_young(self.ix(v)) {
                (NURSERY_BASE, self.nursery_top)
            } else if in_immutable(self.ix(v)) {
                (STATIC_BASE, self.immutable_top)
            } else if in_static(self.ix(v)) {
                (STATIC_MUTABLE_BASE, self.static_top)
            } else {
                (self.active, self.top)
            };
            let beyond = if v.is_bloblet() { self.ix(v) > hi || self.ix(v) <= lo } else { self.ix(v) >= hi || self.ix(v) < lo };
            if beyond {
                return Err(format!("dangling reference {v:?} at word {at}"));
            }
            if v.is_bloblet() {
                let p = self.ix(v);
                let main = find_main(self.mem.words(), p)
                    .map_err(|_| format!("bloblet reference {v:?} at word {at} meets a forwarding pointer"))?;
                let head = read_head(self.mem.words(), main);
                if main + 1 + head.fields != p {
                    return Err(format!(
                        "bloblet reference {v:?} at word {at} is not at the start of its suffix"
                    ));
                }
            }
            if v.is_pair() && is_header(self.word(self.ix(v))) {
                return Err(format!(
                    "pair reference {v:?} at word {at} lands on a header"
                ));
            }
        }
        Ok(())
    }
}

/// Where a collection copies to: the heap's to-space, and each live reap's
/// new chunks.
struct Copier<'r> {
    /// Where the heap's memory starts, in words (`Heap::base`).
    base: usize,
    from: usize,
    to: usize,
    /// Words used in to-space.
    free: usize,
    /// Each live reap's chunks before this collection, by where they start,
    /// with its handle: what is copied out of them.
    owner: HashMap<usize, usize>,
    /// Each region's new chunks, by handle, and how far each is filled
    /// (none for an arena).
    new: Vec<Vec<(usize, usize)>>,
    /// The quarantined runs a reference was found into, by where they
    /// start.
    marked: HashSet<usize>,
    /// The live reaps' large objects found live, by where their runs
    /// start, and those not yet scanned.
    large_marks: HashSet<usize>,
    large_gray: Vec<usize>,
    /// The code area's bloblets found live, by main header, and those not
    /// yet scanned.
    code_marks: HashSet<usize>,
    code_gray: Vec<usize>,
    /// The weak pairs scanned, by main header: their cars, untraced, to be
    /// moved on or cleared at the end (`update_weak_pairs`).
    weak_pairs: Vec<usize>,
    regions: &'r mut regions::Regions,
    /// Whether this is a minor collection, which copies the nursery's
    /// objects to the end of the old space and nothing else.
    minor: bool,
    /// Whether a reference to the code area's object marks it, to be
    /// scanned (`code_gray`): in a code collection, but while it scans the
    /// code area's own cards.
    trace_code: bool,
    /// The crossing map, kept as objects are copied into the old space; and
    /// the card the last one started in.
    crossing: &'r mut fixpt_memmgmt::Words,
    last_card: usize,
    /// The dirty cards scanned, of every table: the remembered set's size
    /// this collection, for `FIXPT_GC_TRACE`.
    cards_scanned: usize,
    /// Of those, the first table's of the barrier's mark (`CARD_BARRIER`):
    /// the card budget spent.
    barrier_cards: usize,
}

impl Copier<'_> {
    /// `n` words to copy into: in reap `reap`'s new chunks, or, for the
    /// heap's objects (or if the reaps' area is used up), in to-space.
    #[inline(always)]
    fn alloc(&mut self, reap: Option<usize>, n: usize) -> usize {
        if let Some(h) = reap {
            if let Some((start, fill)) = self.new[h].last_mut()
                && *fill + n <= *start + regions::CHUNK_WORDS
            {
                let at = *fill;
                *fill += n;
                return at;
            }
            if let Some(chunk) = self.regions.reap_chunk() {
                self.new[h].push((chunk, chunk + n));
                return chunk;
            }
        }
        let at = self.to + self.free;
        self.free += n;
        self.crossed(at, n);
        at
    }
}

/// A store into the heap at `base` of `v`, a reference to none of its words,
/// or a suffix ref to no byte of its bloblets' (`Heap::debug_held`).
#[cold]
#[inline(never)]
fn another_heaps_stored(v: Value, base: usize) -> ! {
    panic!("{v:?} stored in the heap at word {base:#x}: a reference to no object of this heap's (another heap's, which nothing here keeps alive, or a suffix ref past its owner)")
}

/// A collection that met reference `v`, not to the memory of the heap at
/// `base`: another heap's, or none's (`Heap::copy_out_object`).
#[cold]
#[inline(never)]
fn another_heaps(v: Value, base: usize) -> ! {
    panic!("a collection traced {v:?}, a reference to no word of this heap's (its memory at word {base:#x}, {MEM_WORDS:#x} words): another heap's object, which nothing here keeps alive")
}

/// Whether word `i` of the heap's memory is in the static area.
#[inline(always)]
pub(crate) fn in_static(i: usize) -> bool {
    (STATIC_BASE..STATIC_BASE + STATIC_WORDS).contains(&i)
}

/// Where the static area's two halves start, and how many words each spans:
/// the immutable, then the mutable.
pub(crate) fn static_area() -> [(usize, usize); 2] {
    [(STATIC_BASE, STATIC_WORDS / 2), (STATIC_MUTABLE_BASE, STATIC_WORDS / 2)]
}

/// Whether word `i` of the heap's memory is in the static area's immutable
/// half.
#[inline(always)]
pub(crate) fn in_immutable(i: usize) -> bool {
    (STATIC_BASE..STATIC_MUTABLE_BASE).contains(&i)
}

/// A store of what may move into the static area's immutable half: what no
/// collection would follow, so refused, in every build, before it is.
#[cold]
#[inline(never)]
fn moving_into_immutable(rel: usize, v: Value) -> ! {
    eprintln!("fixpt: {v:?}, which may move, stored at word {rel}, in the static area's immutable half");
    std::process::abort()
}

/// Where the code area's two parts start in a heap's memory, in words: where
/// an image's code sections go.
pub(crate) fn code_part_bases() -> [usize; 2] {
    code::PART_BASES
}

/// How many words each part of the code area spans.
pub(crate) fn code_part_words() -> usize {
    CODE_WORDS / 2
}

/// Word `i` of a heap's memory as a part of the code area and a place in
/// it, for an image's fixups.
pub(crate) fn code_part_of(i: usize) -> Option<(usize, usize)> {
    code::part_of(i)
}

/// Whether an image is to be walked and moved even where it is loaded at
/// the base it was made at (`FIXPT_IMAGE_RELOCATE=1`): so that tests keep
/// the walk working that a heap elsewhere needs.
pub(crate) fn relocating() -> bool {
    static R: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *R.get_or_init(|| std::env::var("FIXPT_IMAGE_RELOCATE").is_ok_and(|v| v == "1"))
}

/// Each field of `words`, a sequence of objects and pairs as a semispace
/// is: `f` of where it is (`at` plus its place in them) and what it holds.
pub(crate) fn each_field(words: &[u64], at: usize, mut f: impl FnMut(usize, Value)) {
    let mut scan = 0;
    while scan < words.len() {
        let w = words[scan];
        let (first, count, size) = if is_header(w) {
            let main = scan + is_extension(w) as usize;
            let head = read_head(words, main);
            (main + 1, head.fields, head.size())
        } else {
            (scan, 2, 2)
        };
        for i in first..first + count {
            f(at + i, Value(words[i]));
        }
        scan += size;
    }
}

/// Where an image's words hold what a load at the base it was made at must
/// still write (`TODO.md` §160): each reference to one of its interned
/// `symbols`, which may be the reader's own. Where in it: the live region's words from
/// 0, the code area's at their place in the heap's memory.
///
/// And where they hold a text (`Value::text`), whose number is the
/// process's: a load in another names it by the number it has there.
pub(crate) fn image_fixups(spaces: &[(usize, &[u64])], symbols: &[Value]) -> (Vec<usize>, Vec<(usize, u32)>) {
    let symbols: HashSet<u64> = symbols.iter().map(|s| s.raw()).collect();
    let (mut out, mut texts) = (Vec::new(), Vec::new());
    let mut note = |at: usize, v: Value| {
        if v.is_ref() && !v.is_suffix_ref() && symbols.contains(&v.raw()) {
            out.push(at);
        } else if let Some(n) = v.text_number() {
            texts.push((at, n));
        }
    };
    for &(place, words) in spaces {
        each_field(words, place, &mut note);
    }
    (out, texts)
}

/// Every reference in `words`, a sequence of objects and pairs as a
/// semispace is, replaced by `f` of it.
fn map_refs(words: &mut [u64], f: impl Fn(Value) -> Value) {
    let mut scan = 0;
    while scan < words.len() {
        let w = words[scan];
        if is_header(w) {
            let main = scan + is_extension(w) as usize;
            let head = read_head(words, main);
            for i in 0..head.fields {
                words[main + 1 + i] = f(Value(words[main + 1 + i])).raw();
            }
            scan += head.size();
        } else {
            words[scan] = f(Value(words[scan])).raw();
            words[scan + 1] = f(Value(words[scan + 1])).raw();
            scan += 2;
        }
    }
}

/// The hash `intern` keeps in symbol `name` (`%symbol-hash`), as a
/// fixnum: what a compiler may know of it from the name alone.
pub fn symbol_hash_of(name: &str) -> i64 {
    Value::fixnum_wrapping(fnv1a(name) as i64 & i64::MAX).as_fixnum()
}

/// `%string-hash` of a string of `text`: FNV-1a of its code points, shifted
/// into a fixnum (`Heap::string_fnv`).
pub fn string_hash_of(text: &str) -> i64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for c in text.chars() {
        h ^= c as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    (h >> 4) as i64
}

fn fnv1a(s: &str) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in s.as_bytes() {
        h ^= *b as u64;
        h = h.wrapping_mul(0x100_0000_01b3);
    }
    h
}

/// A hasher for a map keyed by values' bits, as `copy_within`'s, or by
/// symbols' names (`intern`): one multiply a word (Fibonacci hashing),
/// where the standard hasher's SipHash, made to resist chosen keys, cost a
/// message most of its copy (`TODO.md` §92, H3), and each of the
/// scheduler's operations an `intern`'s worth. The keys are addresses the
/// heap chose, or names the program and the runtime chose.
#[derive(Default)]
struct WordHasher(u64);

/// The interned symbols' numbers by their names' texts (`Heap::symbol_index`).
type SymbolIndex = std::collections::HashMap<fixpt_memmgmt::names::NameId, Place, std::hash::BuildHasherDefault<WordHasher>>;

impl std::hash::Hasher for WordHasher {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        let mut words = bytes.chunks_exact(8);
        for w in &mut words {
            self.write_u64(u64::from_le_bytes(w.try_into().expect("8 bytes")));
        }
        let rest = words.remainder();
        if !rest.is_empty() {
            let mut last = [0u8; 8];
            last[..rest.len()].copy_from_slice(rest);
            self.write_u64(u64::from_le_bytes(last) ^ (rest.len() as u64) << 59);
        }
    }
    fn write_u64(&mut self, x: u64) {
        self.0 = (self.0 ^ x).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    }
    fn write_u32(&mut self, x: u32) {
        self.write_u64(x as u64);
    }
}

impl Drop for Heap {
    fn drop(&mut self) {
        // Its mapped files, unmapped with it, no longer watched.
        for &addr in self.regions.mapped.values() {
            fixpt_memmgmt::bus::unwatch(addr);
        }
        if self.at_fixed {
            FIXED_TAKEN.store(false, std::sync::atomic::Ordering::SeqCst);
        }
        if let Ok(mut live) = LIVE_SERIALS.lock() {
            live.retain(|s| *s != self.serial);
        }
    }
}

#[cfg(test)]
mod gen_tests {
    use super::*;

    /// Each area's first word, last word and the word past it are of the
    /// generation (and flags) the layout says, and the biased address a
    /// machine would use finds the same byte.
    #[test]
    fn each_area_is_of_its_generation_at_its_edges() {
        let areas = [
            (0, 2 * MAX_SEMI_WORDS, GEN_OLD),
            (ARENA_BASE, REAP_BASE - ARENA_BASE, GEN_OLD),
            (REAP_BASE, NURSERY_BASE - REAP_BASE, GEN_OLD),
            (NURSERY_BASE, NURSERY_MAX, GEN_YOUNG),
            (STATIC_BASE, STATIC_WORDS / 2, GEN_STILL | GEN_IMMUTABLE),
            (STATIC_MUTABLE_BASE, STATIC_WORDS / 2, GEN_STILL),
            (TABLES_BASE, TABLES_WORDS, GEN_TABLES),
            (CODE_BASE, CODE_WORDS, GEN_CODE),
        ];
        for (k, &(start, len, expected)) in areas.iter().enumerate() {
            assert_eq!(gen_of(start), expected, "area {k}'s first word");
            assert_eq!(gen_of(start + len - 1), expected, "area {k}'s last word");
            if let Some(&(next, _, after)) = areas.get(k + 1) {
                assert_eq!(start + len, next, "areas {k} and {} are adjacent", k + 1);
                assert_eq!(gen_of(start + len), after, "the word past area {k}");
            }
        }
        assert_eq!(areas.last().map(|&(s, n, _)| s + n), Some(MEM_WORDS));
        // The biased address of the machines: for a heap at any base it is
        // given (`FIXED_BASE`, or one `Words::new_aligned` makes), the byte
        // for an address is the one `gen_of` reads for its word; for a
        // second heap, not at `FIXED_BASE`, too.
        let (h, second) = (Heap::new(), Heap::new());
        assert_eq!(second.base % (1 << GEN_SHIFT), 0, "a second heap at a multiple of a chunk too");
        for &(start, len, _) in &areas {
            for i in [start, start + len / 2, start + len - 1] {
                let address = (h.base + i) << 3;
                let at = h.gen_table_address().wrapping_add(address >> 30);
                assert_eq!(at - GEN.as_ptr() as usize, i >> GEN_SHIFT, "word {i}");
            }
        }
    }

    /// An allocation where the nursery is full, between two safepoints, in
    /// the old space (`TODO.md` §275): its cards marked, so that a young
    /// reference it was made with is moved on by the next minor collection.
    #[test]
    fn a_full_nursery_allocates_in_the_old_space() {
        let mut h = Heap::new();
        if !h.is_generational() {
            return;
        }
        let young = h.cons(Value::fixnum(7), Value::NULL);
        h.nursery_end = h.nursery_top + 8;
        let mut filler = Value::NULL;
        for _ in 0..4 {
            filler = h.cons(Value::fixnum(1), filler);
        }
        let old = h.cons(young, Value::NULL);
        assert_ne!(gen_of(h.ref_ix(old)), GEN_YOUNG, "made in the old space");
        assert!(young::card_marked(&h, h.ix(old)));
        assert!(h.words_spilled > 0);
        h.verify_remembered().expect("each young reference in the old space on a dirty card");
        let mut roots = [old, filler];
        h.collect_young(&mut [&mut roots]);
        let (old, filler) = (roots[0], roots[1]);
        assert_eq!(h.car(h.car(old)), Value::fixnum(7));
        assert_eq!(h.car(filler), Value::fixnum(1));
        h.nursery_end = NATIVE_STACK_BASE;
        let again = h.cons(Value::NULL, Value::NULL);
        assert_eq!(gen_of(h.ref_ix(again)), GEN_YOUNG, "the nursery, collected, used again");
    }

    /// The remembered set's budget (`TODO.md` §276): a store of a young
    /// value onto a clean card of an older area takes one; onto a dirty
    /// card, or of an old value, none; spent, a collection is due and
    /// machine code calls in to allocate; a minor collection restores it.
    #[test]
    fn the_barrier_spends_the_card_budget_and_a_collection_restores_it() {
        let mut h = Heap::new();
        if !h.is_generational() {
            return;
        }
        h.set_nursery(2048);
        let budget = card_budget_of(2048);
        assert_eq!(h.card_budget, budget);
        let cards = budget as usize + 4;
        let mut roots = [h.make_vector(cards << young::CARD_SHIFT, Value::NULL)];
        h.collect_young(&mut [&mut roots]);
        let old = roots[0];
        assert_ne!(gen_of(h.ref_ix(old)), GEN_YOUNG);
        // An old value, and a second store onto a dirty card: free.
        h.obj_set(old, 0, old);
        let young = h.cons(Value::NULL, Value::NULL);
        h.obj_set(old, 0, young);
        h.obj_set(old, 1, young);
        assert_eq!(h.card_budget, budget - 1);
        for c in 1..budget as usize {
            let young = h.cons(Value::NULL, Value::NULL);
            h.obj_set(old, c << young::CARD_SHIFT, young);
        }
        assert_eq!(h.card_budget, 0);
        assert!(h.collection_due(), "the budget spent");
        assert_eq!(h.inline_limit(), 0, "machine code calls in");
        h.collect_young(&mut [&mut roots]);
        assert_eq!(h.card_budget, budget);
        assert!(!h.collection_due());
    }

    #[test]
    fn the_barrier_marks_a_young_store_into_older_and_nothing_else() {
        let mut h = Heap::new();
        if !h.is_generational() {
            return;
        }
        let young = h.cons(Value::fixnum(1), Value::NULL);
        assert_eq!(gen_of(h.ref_ix(young)), GEN_YOUNG);
        // A young place: nothing to remember.
        let other = h.cons(Value::NULL, Value::NULL);
        h.set_car(other, young);
        assert_eq!(young::card_marked(&h, h.ix(other)), false);
    }

    /// The verifier knows that much of an arena (`TODO.md` §340, 6): a
    /// young value put into an object a minor collection has scanned, with
    /// no barrier, is a missed store.
    #[test]
    #[should_panic(expected = "the write barrier missed a store")]
    fn an_arenas_store_without_the_barrier_is_caught() {
        let mut h = Heap::new();
        h.set_nursery(4096);
        h.verify_barrier = true;
        let r = h.region_enter();
        let v = h.in_region(r, |h| h.make_vector(10, Value::NULL));
        let mut none: [Value; 0] = [];
        h.collect_due(&mut [&mut none]);
        let young = h.cons(Value::fixnum(1), Value::NULL);
        let at = h.payload_base(v) + 4;
        h.set_word(at, young.raw());
        h.collect_due(&mut [&mut none]);
    }
}
