//! The `Value` representation: one 64-bit word, low-3-bit tagged.
//!
//! Every reference is a **word offset into the active semispace**, never a Rust
//! pointer. That is what lets the collector move objects, lets a heap image be
//! written with `write_all` and read back with no relocation pass, and lets the
//! whole system avoid reference counting.
//!
//! ```text
//! tag 000  fixnum       value = (w as i64) >> 3          (61-bit signed)
//! tag 001  pair         (w & !7) = address of a 2-word car/cdr cell
//! tag 010  suffix ref   bits 3..37 owner, 37..64 byte offset (below)
//! tag 011  immediate    subtag in bits 3..8, payload in bits 8..64
//! tag 100  bloblet      (w & !7) = address of the start of a bloblet's suffix
//! tag 101  trailer      a bloblet's last field, if it has one; never traced
//! tag 110  header       never a Value; marks an object header word (see below)
//! tag 111  forwarding   GC-internal; never observable outside a collection
//! ```
//!
//! A *suffix ref* (tag `010`) points into a bloblet's binary suffix: bits
//! 3..37 hold its owner, the word index of the owner's suffix start counted
//! from where the heap's memory starts (`Heap::ix`, not an address, so that
//! it fits 34 bits: `MEM_WORDS < 2^34`); bits 37..64 a byte offset into the
//! suffix, below the suffix's length and so below 2^27 (128 MiB). It keeps
//! its whole owner alive; the collector forwards the owner and keeps the
//! offset. Owner and offset are canonical, so `eq?` is a word compare.
//! Only binary suffixes are pointed into, never fields, pairs or headers.
//!
//! Tag `110` is deliberately not producible by any constructor here. That is
//! what makes a linear scan of to-space unambiguous: at any object boundary the
//! first word is either a header (tag `110`, so an object of known length
//! follows) or an ordinary `Value` (so a 2-word pair cell follows). Without a
//! reserved pattern, a pair whose car happened to look like a header would
//! desynchronise the scan.

use crate::layout;
use core::fmt;

// The tags are specified in `layout.rs`; these are the same numbers, as
// constants for the hot paths, checked against the table in a test.
pub const TAG_MASK: u64 = 0b111;
pub const TAG_FIXNUM: u64 = 0b000;
pub const TAG_PAIR: u64 = 0b001;
/// A suffix ref: a pointer to a byte of a bloblet's binary suffix (the
/// module's comment). Once a pointer to an object's header, before every
/// object was a bloblet pointed at its suffix.
pub const TAG_SUFFIX_REF: u64 = 0b010;
pub const TAG_IMMEDIATE: u64 = 0b011;
pub const TAG_BLOBLET: u64 = 0b100;
pub const TAG_TRAILER: u64 = 0b101;
pub const TAG_HEADER: u64 = 0b110;
pub const TAG_FORWARD: u64 = 0b111;

/// Fixnums are 61-bit signed.
pub const FIXNUM_BITS: u32 = 61;
pub const FIXNUM_MAX: i64 = (1 << (FIXNUM_BITS - 1)) - 1;
pub const FIXNUM_MIN: i64 = -(1 << (FIXNUM_BITS - 1));

/// A suffix ref's owner: bits 3..37, a word index below 2^34.
pub const SUFFIX_OWNER_BITS: u32 = 34;
/// A suffix ref's offset: bits 37..64, a byte offset below 2^27.
pub const SUFFIX_OFFSET_SHIFT: u32 = 3 + SUFFIX_OWNER_BITS;
pub const SUFFIX_OFFSET_LIMIT: usize = 1 << (64 - SUFFIX_OFFSET_SHIFT);
const SUFFIX_OWNER_MASK: u64 = (1 << SUFFIX_OWNER_BITS) - 1;

// Immediate subtags, bits 3..8.
const IMM_FALSE: u64 = 0;
const IMM_TRUE: u64 = 1;
const IMM_NULL: u64 = 2;
const IMM_UNIT: u64 = 3;
const IMM_EOF: u64 = 4;
const IMM_UNSPECIFIED: u64 = 5;
const IMM_DEFAULT: u64 = 6;
const IMM_UNBOUND: u64 = 7;
const IMM_CHAR: u64 = 8;
/// An IEEE binary32 (FX-26's `f32`), its bits in the word's upper half.
const IMM_F32: u64 = 9;
/// A call-out of native code (`fixpt-native`'s `Callout`): in a code
/// bloblet's field, its number in the table of the machine that runs the
/// code, which the code reads; in a `.fasl`'s image, the call-out itself,
/// encoded, which a loader numbers in its own machine. Tagged so that either
/// is known wherever it is, and nothing else is taken for one.
const IMM_CALLOUT: u64 = 10;
/// A text: its number among its heap's names (`fixpt_memmgmt::names`), which
/// hold each once, so that two of a heap's are `eq?` exactly when their
/// texts are equal. A number is its heap's alone: an image carries the texts
/// its words name and where (`image`), and copying to another heap makes it
/// that heap's name.
const IMM_TEXT: u64 = 11;
/// A place of the symbols table no symbol has now ([`Value::FREE_PLACE`]):
/// the heap's alone.
const IMM_FREE_PLACE: u64 = 12;
/// What a mapping's lookup gives where its key has no entry
/// ([`Value::ABSENT`]): the runtime's alone.
const IMM_ABSENT: u64 = 13;

const IMM_SHIFT: u32 = 3;
const IMM_MASK: u64 = 0b1_1111;
const IMM_PAYLOAD_SHIFT: u32 = 8;

/// A Scheme value. `Copy`, so it is cheap to pass around — but see the module
/// docs in `heap`: a `Value` held across a *collection* is stale. It stays
/// valid across allocation, which never moves anything.
#[derive(Copy, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Value(pub(crate) u64);

impl Value {
    /// The value whose word is `bits`, unchecked: for a word read from
    /// memory that holds a value (a frame slot, a machine's register). Raw
    /// bits that are no value (a bignum's limb, a float's bits) are never
    /// made a `Value`: `Heap::obj_set_word` stores them.
    #[inline(always)]
    pub const fn from_raw(bits: u64) -> Value {
        Value(bits)
    }
    #[inline(always)]
    pub const fn raw(self) -> u64 {
        self.0
    }
    #[inline(always)]
    pub const fn tag(self) -> u64 {
        self.0 & TAG_MASK
    }

    // ---------------------------------------------------------------- fixnums
    /// The fixnum `n`, which must fit in 61 bits (`try_fixnum` asks).
    #[inline(always)]
    #[track_caller]
    pub fn fixnum(n: i64) -> Value {
        debug_assert!(n >= FIXNUM_MIN && n <= FIXNUM_MAX, "{n} is no fixnum's integer");
        Value((n as u64) << 3)
    }
    /// `n`'s low 61 bits as a fixnum, the rest dropped: for what wants a
    /// fixnum of any integer, as a hash does, never for an integer's value.
    #[inline(always)]
    pub const fn fixnum_wrapping(n: i64) -> Value {
        Value((n as u64) << 3)
    }
    #[inline(always)]
    pub const fn is_fixnum(self) -> bool {
        self.tag() == TAG_FIXNUM
    }
    #[inline(always)]
    #[track_caller]
    pub fn as_fixnum(self) -> i64 {
        debug_assert!(self.is_fixnum(), "as_fixnum of {self:?} ({:#x}), no fixnum", self.0);
        (self.0 as i64) >> 3
    }
    /// `None` when `n` does not fit in 61 bits, so callers can promote to a bignum.
    #[inline(always)]
    pub const fn try_fixnum(n: i64) -> Option<Value> {
        if n >= FIXNUM_MIN && n <= FIXNUM_MAX { Some(Value::fixnum_wrapping(n)) } else { None }
    }

    // ------------------------------------------------------------- references
    #[inline(always)]
    pub const fn pair(index: usize) -> Value {
        Value(((index as u64) << 3) | TAG_PAIR)
    }
    #[inline(always)]
    pub const fn is_pair(self) -> bool {
        self.tag() == TAG_PAIR
    }
    /// A pointer to a bloblet: the index of the start of its suffix, which is
    /// where every tagged pointer to a bloblet points (`docs/object-model.md`).
    #[inline(always)]
    pub const fn bloblet(index: usize) -> Value {
        Value(((index as u64) << 3) | TAG_BLOBLET)
    }
    #[inline(always)]
    pub const fn is_bloblet(self) -> bool {
        self.tag() == TAG_BLOBLET
    }
    /// Where the referent is, in words: its address over 8. Only
    /// meaningful for references: a pair's cell, an object's header, a
    /// bloblet's suffix. (The heap finds its word as this less where its
    /// memory starts, `Heap::ix`.)
    #[inline(always)]
    #[track_caller]
    pub fn index(self) -> usize {
        debug_assert!(matches!(self.tag(), TAG_PAIR | TAG_BLOBLET | TAG_FORWARD), "index of {self:?} ({:#x}), no pair, bloblet or forwarding pointer", self.0);
        (self.0 >> 3) as usize
    }
    /// True for anything the collector must trace.
    #[inline(always)]
    pub const fn is_ref(self) -> bool {
        matches!(self.tag(), TAG_PAIR | TAG_BLOBLET | TAG_SUFFIX_REF)
    }

    /// A suffix ref to byte `offset` of the suffix whose start is word
    /// `owner` of the heap (`Heap::ix`); `None` if either does not fit. That
    /// the suffix has such a byte is the heap's to check (`Heap::suffix_ref`).
    #[inline(always)]
    pub const fn suffix_ref(owner: usize, offset: usize) -> Option<Value> {
        if owner as u64 > SUFFIX_OWNER_MASK || offset >= SUFFIX_OFFSET_LIMIT {
            return None;
        }
        Some(Value(((offset as u64) << SUFFIX_OFFSET_SHIFT) | ((owner as u64) << 3) | TAG_SUFFIX_REF))
    }
    #[inline(always)]
    pub const fn is_suffix_ref(self) -> bool {
        self.tag() == TAG_SUFFIX_REF
    }
    /// A suffix ref's owner: the word index of its suffix's start.
    #[inline(always)]
    #[track_caller]
    pub fn owner(self) -> usize {
        debug_assert!(self.is_suffix_ref(), "owner of {self:?} ({:#x}), no suffix ref", self.0);
        ((self.0 >> 3) & SUFFIX_OWNER_MASK) as usize
    }
    /// A suffix ref's byte offset into its owner's suffix.
    #[inline(always)]
    #[track_caller]
    pub fn offset(self) -> usize {
        debug_assert!(self.is_suffix_ref(), "offset of {self:?} ({:#x}), no suffix ref", self.0);
        (self.0 >> SUFFIX_OFFSET_SHIFT) as usize
    }

    // ------------------------------------------------------------- immediates
    #[inline(always)]
    const fn imm(subtag: u64, payload: u64) -> Value {
        Value((payload << IMM_PAYLOAD_SHIFT) | (subtag << IMM_SHIFT) | TAG_IMMEDIATE)
    }
    #[inline(always)]
    pub const fn is_immediate(self) -> bool {
        self.tag() == TAG_IMMEDIATE
    }
    #[inline(always)]
    const fn subtag(self) -> u64 {
        (self.0 >> IMM_SHIFT) & IMM_MASK
    }
    #[inline(always)]
    const fn is_imm(self, subtag: u64) -> bool {
        self.is_immediate() && self.subtag() == subtag
    }

    pub const FALSE: Value = Value::imm(IMM_FALSE, 0);
    pub const TRUE: Value = Value::imm(IMM_TRUE, 0);
    /// The empty list, `'()`.
    pub const NULL: Value = Value::imm(IMM_NULL, 0);
    /// FX's unit value, `#u`. Distinct from `unspecified`, which is Scheme's.
    pub const UNIT: Value = Value::imm(IMM_UNIT, 0);
    pub const EOF: Value = Value::imm(IMM_EOF, 0);
    pub const UNSPECIFIED: Value = Value::imm(IMM_UNSPECIFIED, 0);
    /// The value of an omitted optional argument.
    pub const DEFAULT: Value = Value::imm(IMM_DEFAULT, 0);
    /// Fills an unassigned global slot or a `letrec` binding before its
    /// initialiser runs; referencing one is an error, which is how R7RS
    /// `letrec` restrictions get enforced.
    pub const UNBOUND: Value = Value::imm(IMM_UNBOUND, 0);
    /// What the symbols table holds where a symbol was freed, until a symbol
    /// is given its place again: the heap's alone, in no other word.
    pub(crate) const FREE_PLACE: Value = Value::imm(IMM_FREE_PLACE, 0);
    /// What a mapping's entry lookup gives where its key has none
    /// (`fixpt_runtime::eqtable::entry`), read at once by the code a
    /// `tagcase` on `mapping-lookup` compiles to, or by `mapping-update!`'s:
    /// the runtime's alone, never a program's value, so never a value a
    /// mapping holds.
    pub const ABSENT: Value = Value::imm(IMM_ABSENT, 0);

    #[inline(always)]
    pub const fn boolean(b: bool) -> Value {
        if b { Value::TRUE } else { Value::FALSE }
    }
    #[inline(always)]
    pub const fn is_false(self) -> bool {
        self.0 == Value::FALSE.0
    }
    /// Scheme truthiness: everything except `#f` is true.
    #[inline(always)]
    pub const fn is_true(self) -> bool {
        self.0 != Value::FALSE.0
    }
    #[inline(always)]
    pub const fn is_null(self) -> bool {
        self.is_imm(IMM_NULL)
    }
    #[inline(always)]
    pub const fn is_unit(self) -> bool {
        self.is_imm(IMM_UNIT)
    }
    #[inline(always)]
    pub const fn is_eof(self) -> bool {
        self.is_imm(IMM_EOF)
    }
    #[inline(always)]
    pub const fn is_unbound(self) -> bool {
        self.is_imm(IMM_UNBOUND)
    }
    #[inline(always)]
    pub const fn is_boolean(self) -> bool {
        self.is_imm(IMM_FALSE) || self.is_imm(IMM_TRUE)
    }

    #[inline(always)]
    pub const fn char(c: char) -> Value {
        Value::imm(IMM_CHAR, c as u64)
    }
    #[inline(always)]
    pub const fn is_char(self) -> bool {
        self.is_imm(IMM_CHAR)
    }
    #[inline(always)]
    #[track_caller]
    pub fn as_char(self) -> char {
        debug_assert!(self.is_char(), "as_char of {self:?}");
        char::from_u32((self.0 >> IMM_PAYLOAD_SHIFT) as u32).expect("valid char payload")
    }

    /// An `f32`: its bits in bits 32..64, so that unboxing is one shift (or
    /// a 4-byte load of a word's upper half), under subtag 9.
    #[inline(always)]
    pub const fn f32(x: f32) -> Value {
        Value::imm(IMM_F32, (x.to_bits() as u64) << (32 - IMM_PAYLOAD_SHIFT))
    }
    #[inline(always)]
    pub const fn is_f32(self) -> bool {
        self.is_imm(IMM_F32)
    }
    #[inline(always)]
    #[track_caller]
    pub fn as_f32(self) -> f32 {
        debug_assert!(self.is_f32(), "as_f32 of {self:?}");
        f32::from_bits((self.0 >> 32) as u32)
    }

    /// A call-out, `n` its number or its encoding ([`IMM_CALLOUT`]): read
    /// by native code as the word shifted right by [`Value::CALLOUT_SHIFT`].
    #[inline(always)]
    pub const fn callout(n: u64) -> Value {
        Value::imm(IMM_CALLOUT, n)
    }
    #[inline(always)]
    pub const fn is_callout(self) -> bool {
        self.is_imm(IMM_CALLOUT)
    }
    #[inline(always)]
    #[track_caller]
    pub fn as_callout(self) -> u64 {
        debug_assert!(self.is_callout(), "as_callout of {self:?}");
        self.0 >> IMM_PAYLOAD_SHIFT
    }
    /// How far a call-out's word is shifted right for its number.
    pub const CALLOUT_SHIFT: u32 = IMM_PAYLOAD_SHIFT;

    /// The name whose number in its heap's names is `n` ([`IMM_TEXT`];
    /// `Heap::text`, `Heap::text_of`): a word of that heap's, and nothing
    /// apart from it.
    #[inline(always)]
    pub(crate) const fn text_numbered(n: u32) -> Value {
        Value::imm(IMM_TEXT, n as u64)
    }
    #[inline(always)]
    pub const fn is_text(self) -> bool {
        self.is_imm(IMM_TEXT)
    }
    /// Its number in its heap's names, if it is a text.
    #[inline(always)]
    pub(crate) const fn text_number(self) -> Option<u32> {
        if self.is_text() { Some((self.0 >> IMM_PAYLOAD_SHIFT) as u32) } else { None }
    }

    // --------------------------------------------------------- GC-private bits
    #[inline]
    pub(crate) const fn forward(index: usize) -> Value {
        Value(((index as u64) << 3) | TAG_FORWARD)
    }
    #[inline]
    pub(crate) const fn is_forward(self) -> bool {
        self.tag() == TAG_FORWARD
    }
}

impl fmt::Debug for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.tag() {
            TAG_FIXNUM => write!(f, "{}", self.as_fixnum()),
            TAG_PAIR => write!(f, "#<pair @{}>", self.index()),
            TAG_SUFFIX_REF => write!(f, "#<suffix-ref @{}+{}>", self.owner(), self.offset()),
            TAG_BLOBLET => write!(f, "#<bloblet @{}>", self.index()),
            TAG_TRAILER => write!(f, "#<trailer {:#x}>", self.0 >> 3),
            TAG_IMMEDIATE => match self.subtag() {
                IMM_FALSE => f.write_str("#f"),
                IMM_TRUE => f.write_str("#t"),
                IMM_NULL => f.write_str("()"),
                IMM_UNIT => f.write_str("#u"),
                IMM_EOF => f.write_str("#<eof>"),
                IMM_UNSPECIFIED => f.write_str("#<unspecified>"),
                IMM_DEFAULT => f.write_str("#<default>"),
                IMM_UNBOUND => f.write_str("#<unbound>"),
                IMM_CHAR => write!(f, "#\\{}", self.as_char()),
                IMM_F32 => write!(f, "{}f32", self.as_f32()),
                IMM_CALLOUT => write!(f, "#<callout {}>", self.as_callout()),
                IMM_TEXT => write!(f, "#<text #{}>", self.0 >> IMM_PAYLOAD_SHIFT),
                IMM_FREE_PLACE => write!(f, "#<free place>"),
                IMM_ABSENT => write!(f, "#<absent>"),
                s => write!(f, "#<immediate {s}>"),
            },
            TAG_FORWARD => write!(f, "#<forward @{}>", self.index()),
            t => write!(f, "#<bad-tag {t} {:#x}>", self.0),
        }
    }
}

// ---------------------------------------------------------------------- header

/// The header word, laid out as `layout.rs` specifies: kind, `F` fields and `B`
/// suffix bytes, and flags. The collector needs `F` and `B` only.
#[inline]
pub const fn make_header(kind: u8, fields: usize, bytes: usize) -> u64 {
    let w = layout::H_TAG.put(0, TAG_HEADER);
    let w = layout::H_KIND.put(w, kind as u64);
    let w = layout::H_FIELDS.put(w, fields as u64);
    layout::H_BYTES.put(w, bytes as u64)
}
/// A large header: `F` does not fit the main word, so it goes in an extension
/// word *before* the main header. The payload then still starts one word
/// after the main header, whatever the size, and a backward scan from the
/// suffix still stops at the main header first. Returns (extension, main).
#[inline]
pub const fn make_large_header(kind: u8, fields: usize, bytes: usize) -> (u64, u64) {
    let x = layout::H_TAG.put(0, TAG_HEADER);
    let x = layout::X_KIND.put(x, layout::KIND_EXTENSION as u64);
    let x = layout::X_FIELDS.put(x, fields as u64);
    let main = make_header(kind, 0, bytes);
    (x, layout::H_LARGE.put(main, 1))
}
#[inline]
pub const fn header_kind(h: u64) -> u8 {
    layout::H_KIND.get(h) as u8
}
#[inline]
pub const fn header_is_large(h: u64) -> bool {
    layout::H_LARGE.get(h) != 0
}
/// Whether a header-tagged word is a large header's extension, not a header.
#[inline]
pub const fn is_extension(w: u64) -> bool {
    is_header(w) && layout::X_KIND.get(w) == layout::KIND_EXTENSION as u64
}
#[inline]
pub const fn header_bytes(h: u64) -> usize {
    layout::H_BYTES.get(h) as usize
}
#[inline]
pub const fn is_header(w: u64) -> bool {
    w & TAG_MASK == TAG_HEADER
}

/// Every kind of heap object. Deliberately a small closed set: FX's own runtime
/// shapes (`*module*`, `*sum*`, `*product*`) are ordinary [`ObjType::Record`]s
/// rather than new cases, exactly as `code.scm` builds them out of ordinary
/// Scheme lists and vectors.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
#[repr(u16)]
pub enum ObjType {
    /// `[charlen, packed u32 code points, 2 per word]`
    String = 1,
    /// `[name, hash, global-slot]`: an interned one's name a text (`Value::text`), an
    /// uninterned one's field 0 a record (`heap/gensym.rs`)
    Symbol = 2,
    /// `[elems…]`
    Vector = 3,
    /// `[bytelen, bytes…]`
    Bytevector = 4,
    /// `[f64 bits]`
    Flonum = 5,
    /// `[negative?, nlimbs, u64 limbs…]` little-endian
    Bignum = 6,
    /// `[numerator, denominator]`, both exact integers, den > 1, gcd 1
    Ratnum = 7,
    /// `[code:Code, captured…]`
    Closure = 8,
    /// `[name, arity, consts:Vector, bytecode:Bytevector]`
    Code = 9,
    /// `[value]` — the cell an assignment-converted variable lives in
    Box = 10,
    /// `[rtd:RecordType, fields…]`
    Record = 11,
    /// `[name:Symbol, field-names:Vector]`
    RecordType = 12,
    /// `[kind, id, buffer, position]`
    Port = 13,
    /// `[saved-stack:Vector, winders]`
    Continuation = 14,
    /// `[vals…]` — the result of `(values …)` with n /= 1
    Values = 15,
    /// `[forced?, value-or-thunk]`
    Promise = 16,
    /// `[kind, count, buckets:Vector]`
    HashTable = 17,
    /// `[parent, names:Vector, values:Vector]` — first-class `eval` environments
    Environment = 18,
    /// `[name:Symbol, index, arity-min, arity-max]`
    Primitive = 19,
}

impl ObjType {
    pub fn from_code(c: u16) -> Option<ObjType> {
        use ObjType::*;
        Some(match c {
            1 => String,
            2 => Symbol,
            3 => Vector,
            4 => Bytevector,
            5 => Flonum,
            6 => Bignum,
            7 => Ratnum,
            8 => Closure,
            9 => Code,
            10 => Box,
            11 => Record,
            12 => RecordType,
            13 => Port,
            14 => Continuation,
            15 => Values,
            16 => Promise,
            17 => HashTable,
            18 => Environment,
            19 => Primitive,
            _ => return None,
        })
    }

    /// Whether the payload words are `Value`s the collector must trace.
    ///
    /// The four `false` cases hold raw bits — characters, bytes, an `f64`,
    /// bignum limbs — which would be catastrophic to trace as if they were
    /// references.
    #[inline]
    pub const fn payload_is_scanned(self) -> bool {
        !matches!(self, ObjType::String | ObjType::Bytevector | ObjType::Flonum | ObjType::Bignum)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fixnum_roundtrip() {
        for n in [0i64, 1, -1, 42, -42, FIXNUM_MAX, FIXNUM_MIN] {
            let v = Value::fixnum(n);
            assert!(v.is_fixnum(), "{n} should be a fixnum");
            assert_eq!(v.as_fixnum(), n);
        }
        assert!(Value::try_fixnum(FIXNUM_MAX).is_some());
        assert!(Value::try_fixnum(FIXNUM_MAX + 1).is_none());
        assert!(Value::try_fixnum(FIXNUM_MIN - 1).is_none());
    }

    #[test]
    fn immediates_are_distinct() {
        let all = [
            Value::FALSE,
            Value::TRUE,
            Value::NULL,
            Value::UNIT,
            Value::EOF,
            Value::UNSPECIFIED,
            Value::DEFAULT,
            Value::UNBOUND,
        ];
        for (i, a) in all.iter().enumerate() {
            for (j, b) in all.iter().enumerate() {
                assert_eq!(i == j, a == b, "{a:?} vs {b:?}");
            }
            assert!(a.is_immediate());
            assert!(!a.is_ref());
        }
    }

    /// A suffix ref's fields at their edges: offset 0 and the largest,
    /// the largest owner, and what does not fit.
    #[test]
    fn suffix_refs_encode_their_edges() {
        let max_owner = (1usize << SUFFIX_OWNER_BITS) - 1;
        let max_offset = SUFFIX_OFFSET_LIMIT - 1;
        for (owner, offset) in [(0, 0), (1, 0), (12345, 7), (max_owner, 0), (0, max_offset), (max_owner, max_offset)] {
            let r = Value::suffix_ref(owner, offset).expect("fits");
            assert!(r.is_suffix_ref() && r.is_ref() && !r.is_bloblet() && !r.is_pair(), "{r:?}");
            assert_eq!((r.owner(), r.offset()), (owner, offset));
            assert_ne!(r.tag(), TAG_FORWARD);
            assert_ne!(r.tag(), TAG_HEADER);
        }
        assert_eq!(Value::suffix_ref(max_owner + 1, 0), None);
        assert_eq!(Value::suffix_ref(0, SUFFIX_OFFSET_LIMIT), None);
        // Canonical: one owner and offset, one word.
        assert_eq!(Value::suffix_ref(9, 3), Value::suffix_ref(9, 3));
        assert_ne!(Value::suffix_ref(9, 3), Value::suffix_ref(9, 4));
        assert_ne!(Value::suffix_ref(9, 3), Value::suffix_ref(10, 3));
    }

    #[test]
    fn scheme_truthiness_is_only_false() {
        assert!(Value::FALSE.is_false());
        for v in [Value::TRUE, Value::NULL, Value::UNIT, Value::fixnum(0), Value::char('\0')] {
            assert!(v.is_true(), "{v:?} must be true in Scheme");
        }
    }

    #[test]
    fn chars_roundtrip() {
        for c in ['a', '\0', 'λ', '\u{10FFFF}'] {
            let v = Value::char(c);
            assert!(v.is_char());
            assert_eq!(v.as_char(), c);
        }
    }

    #[test]
    fn header_tag_is_unreachable_from_any_value_constructor() {
        // The whole linear-scan design rests on this.
        let candidates = [
            Value::fixnum(-1),
            Value::fixnum(i64::MAX >> 3),
            Value::pair(usize::MAX >> 3),
            Value::bloblet(usize::MAX >> 3),
            Value::TRUE,
            Value::char('\u{10FFFF}'),
            Value::UNBOUND,
        ];
        for v in candidates {
            assert_ne!(v.tag(), TAG_HEADER, "{v:?} collides with the header tag");
        }
    }

    #[test]
    fn header_roundtrip() {
        for ty in [ObjType::String, ObjType::Vector, ObjType::Code, ObjType::Primitive] {
            for (fields, bytes) in [(0usize, 0usize), (1, 0), (0, 56), (7, 13), ((1 << 18) - 1, u32::MAX as usize)] {
                let h = make_header(ty as u8, fields, bytes);
                assert!(is_header(h) && !is_extension(h) && !header_is_large(h));
                assert_eq!(layout::H_FIELDS.get(h) as usize, fields);
                assert_eq!(header_bytes(h), bytes);
                assert_eq!(ObjType::from_code(header_kind(h) as u16), Some(ty));
            }
        }
        let (x, h) = make_large_header(ObjType::Vector as u8, 1 << 30, 0);
        assert!(is_extension(x) && header_is_large(h) && !is_extension(h));
        assert_eq!(layout::X_FIELDS.get(x), 1 << 30);
    }

    /// The hot-path constants here are the table's.
    #[test]
    fn the_tags_are_the_layout_tables() {
        for (name, bits) in [
            ("fixnum", TAG_FIXNUM),
            ("pair", TAG_PAIR),
            ("suffix-ref", TAG_SUFFIX_REF),
            ("immediate", TAG_IMMEDIATE),
            ("bloblet", TAG_BLOBLET),
            ("trailer", TAG_TRAILER),
            ("header", TAG_HEADER),
            ("forward", TAG_FORWARD),
        ] {
            assert_eq!(layout::tag(name), bits, "{name}");
        }
        for k in layout::KINDS.iter().filter(|k| k.code < 32) {
            let ty = ObjType::from_code(k.code as u16).unwrap_or_else(|| panic!("no ObjType for {}", k.name));
            assert_eq!(ty.payload_is_scanned(), k.traced, "{}", k.name);
        }
    }

    #[test]
    fn raw_payload_types_are_not_scanned() {
        for ty in [ObjType::String, ObjType::Bytevector, ObjType::Flonum, ObjType::Bignum] {
            assert!(!ty.payload_is_scanned(), "{ty:?} holds raw bits");
        }
        for ty in [ObjType::Vector, ObjType::Closure, ObjType::Record, ObjType::Code] {
            assert!(ty.payload_is_scanned(), "{ty:?} holds references");
        }
    }
}
