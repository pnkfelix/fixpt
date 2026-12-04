//! The object layout, specified once.
//!
//! Everything about how a value and a heap object are laid out in words — the
//! tags, the header's bit fields, the kinds — is a table here, and nowhere else.
//! `value.rs` and `heap.rs` are written against these constants, and the FX-26
//! side's copy, `crates/fixpt-fx26/src/layout.fx`, is *generated* from the same
//! table by [`fx26_module`], with a test that the checked-in file is what the
//! generator produces. So the two languages cannot drift apart: changing the
//! layout means changing this file, regenerating, and committing both.
//!
//! The design is `docs/object-model.md`. The short version: a heap object is a
//! **bloblet** — a header, `F` tagged fields, and `B` bytes of untraced suffix —
//! and the collector needs only `F` and `B` to trace it, never its kind.

/// One of the eight 3-bit tags a word can carry.
#[derive(Copy, Clone, Debug)]
pub struct Tag {
    pub name: &'static str,
    pub bits: u64,
    pub meaning: &'static str,
}

pub const TAG_BITS: u32 = 3;
pub const TAG_MASK: u64 = (1 << TAG_BITS) - 1;

pub const TAGS: &[Tag] = &[
    Tag { name: "fixnum", bits: 0b000, meaning: "61-bit signed integer; also what a zeroed word is" },
    Tag { name: "pair", bits: 0b001, meaning: "index of a two-word car/cdr cell, which has no header" },
    Tag { name: "suffix-ref", bits: 0b010, meaning: "a pointer into a bloblet's binary suffix: owner in bits 3..37, byte offset in 37..64" },
    Tag { name: "immediate", bits: 0b011, meaning: "#f, #t, (), unit, eof, characters, …" },
    Tag { name: "bloblet", bits: 0b100, meaning: "index of the start of a bloblet's suffix" },
    Tag { name: "trailer", bits: 0b101, meaning: "the last field of a bloblet that has one; runtime-reserved payload" },
    Tag { name: "header", bits: 0b110, meaning: "never a value: starts an object" },
    Tag { name: "forward", bits: 0b111, meaning: "a forwarding pointer, only during a collection" },
];

/// Look up a tag's bits by name. Only for the table's own users; the hot paths
/// use the constants in `value.rs`.
pub const fn tag(name: &str) -> u64 {
    let mut i = 0;
    while i < TAGS.len() {
        if const_str_eq(TAGS[i].name, name) {
            return TAGS[i].bits;
        }
        i += 1;
    }
    panic!("no such tag")
}

/// A bit field of the header word.
#[derive(Copy, Clone, Debug)]
pub struct Field {
    pub name: &'static str,
    /// The lowest bit.
    pub lo: u32,
    pub width: u32,
    pub meaning: &'static str,
}

impl Field {
    pub const fn mask(&self) -> u64 {
        if self.width == 64 { u64::MAX } else { (1u64 << self.width) - 1 }
    }
    #[inline]
    pub const fn get(&self, w: u64) -> u64 {
        (w >> self.lo) & self.mask()
    }
    #[inline]
    pub const fn put(&self, w: u64, v: u64) -> u64 {
        (w & !(self.mask() << self.lo)) | ((v & self.mask()) << self.lo)
    }
    pub const fn max(&self) -> u64 {
        self.mask()
    }
}

pub const H_TAG: Field = Field { name: "tag", lo: 0, width: 3, meaning: "110, the header tag" };
pub const H_KIND: Field = Field { name: "kind", lo: 3, width: 8, meaning: "what the object is to the language" };
pub const H_LARGE: Field =
    Field { name: "large", lo: 11, width: 1, meaning: "F is too big for this word: it is in the next one" };
pub const H_FIELDS_FROZEN: Field =
    Field { name: "fields-frozen", lo: 12, width: 1, meaning: "the fields are immutable" };
pub const H_SUFFIX_FROZEN: Field =
    Field { name: "suffix-frozen", lo: 13, width: 1, meaning: "the suffix is immutable" };
pub const H_FIELDS: Field = Field { name: "fields", lo: 14, width: 18, meaning: "F, the number of tagged fields" };
pub const H_BYTES: Field = Field { name: "bytes", lo: 32, width: 32, meaning: "B, the suffix length in bytes" };

pub const HEADER_FIELDS: &[Field] =
    &[H_TAG, H_KIND, H_LARGE, H_FIELDS_FROZEN, H_SUFFIX_FROZEN, H_FIELDS, H_BYTES];

/// The second header word of a `large` object: header-tagged, so that neither
/// a linear scan nor a backward scan can mistake it for a field, with the kind
/// [`KIND_EXTENSION`] and the full field count above it.
pub const X_KIND: Field = H_KIND;
pub const X_FIELDS: Field =
    Field { name: "fields", lo: 11, width: 53, meaning: "F, for an object whose F does not fit the main header" };

/// The trailer's payload. The runtime's own: `docs/object-model.md` reserves
/// every bit of a trailer beyond its tag, and no program may read one. The
/// runtime stores the distance, in words, from the trailer back to the header.
pub const T_DISTANCE: Field =
    Field { name: "distance", lo: 3, width: 61, meaning: "words from the trailer back to the header" };

/// A kind: what an object is to the language. The collector never asks.
#[derive(Copy, Clone, Debug)]
pub struct Kind {
    pub name: &'static str,
    pub code: u8,
    /// How the older, header-pointed objects of this kind split their payload:
    /// all traced fields, or all raw suffix.
    pub traced: bool,
    /// Whether a field of one may come to refer to what moves once it is
    /// made (`TODO.md` §161): what its type says, a pair's or a `ref`'s, say.
    /// One whose kind says not, or whose fields are frozen, may go to an
    /// image's immutable static area, which no collection scans. A write
    /// there of an immediate (a register word's entry, a symbol's slot), or
    /// of a reference to what never moves (a cellular closure's word, in
    /// the code area, set once compiled), is no matter to a collector.
    pub settable: bool,
}

/// Whether a program may write the suffix of an object of kind `code` in
/// place, its fields aside: a string's characters (`string-set!`), a
/// bytevector's bytes (`bytevector-u8-set!`, and a table's index, which is
/// one). Such an object goes to an image's immutable half only with its
/// suffix frozen.
pub fn suffix_written(code: u8) -> bool {
    code == kind("string") || code == kind("bytevector")
}

/// Every kind. Codes 1–19 are the object types the system has always had;
/// `ObjType` in `value.rs` names the same codes. 255 marks a large header's
/// extension word, never an object.
pub const KINDS: &[Kind] = &[
    Kind { name: "string", code: 1, traced: false, settable: false },
    Kind { name: "symbol", code: 2, traced: true, settable: false },
    Kind { name: "vector", code: 3, traced: true, settable: true },
    Kind { name: "bytevector", code: 4, traced: false, settable: false },
    Kind { name: "flonum", code: 5, traced: false, settable: false },
    Kind { name: "bignum", code: 6, traced: false, settable: false },
    Kind { name: "ratnum", code: 7, traced: true, settable: false },
    Kind { name: "closure", code: 8, traced: true, settable: true },
    Kind { name: "code", code: 9, traced: true, settable: true },
    Kind { name: "box", code: 10, traced: true, settable: true },
    Kind { name: "record", code: 11, traced: true, settable: true },
    Kind { name: "record-type", code: 12, traced: true, settable: true },
    Kind { name: "port", code: 13, traced: true, settable: true },
    Kind { name: "continuation", code: 14, traced: true, settable: true },
    Kind { name: "values", code: 15, traced: true, settable: true },
    Kind { name: "promise", code: 16, traced: true, settable: true },
    Kind { name: "hash-table", code: 17, traced: true, settable: true },
    Kind { name: "environment", code: 18, traced: true, settable: true },
    Kind { name: "primitive", code: 19, traced: true, settable: true },
    // Bloblets proper, pointed at their suffix.
    Kind { name: "bloblet", code: 32, traced: true, settable: true },
    Kind { name: "cellular-code", code: 33, traced: true, settable: true },
    Kind { name: "compiled-code", code: 34, traced: true, settable: true },
    // The AST engine's environment frames: `layout::frame`.
    Kind { name: "env-frame", code: 35, traced: true, settable: true },
    // FX-26's immutable data, frozen once made: a sum's tag (a symbol) and
    // its value; a product's fields, in order.
    Kind { name: "sum", code: 36, traced: true, settable: false },
    Kind { name: "product", code: 37, traced: true, settable: false },
    // A closure made by cellular code: `layout::cellular::CLOSURE_WORD` and
    // `CLOSURE_FRAME`. Its own kind, so no engine takes it for one of its.
    Kind { name: "cellular-closure", code: 38, traced: true, settable: false },
    // A continuation captured by cellular code: `layout::cellular::CONT_*`.
    Kind { name: "cellular-continuation", code: 39, traced: true, settable: true },
    // Register code (PLAN.md 13h′): `layout::regcode`.
    Kind { name: "register-code", code: 40, traced: true, settable: false },
    // A closure of code in the native convention
    // (`docs/research/native-conventions.md`): `[free…][code][trailer]`, its
    // code bloblet (in the code area) at `CLOSURE_WORD`, where a cellular
    // closure has its word, and free value `i` at `CLOSURE_FREE0 + i`, as
    // there.
    Kind { name: "native-closure", code: 41, traced: true, settable: false },
    // A flat array (`flatarrayof`): its element's layout (`FLAT_*`) in field
    // 2, a fixnum; the elements raw in the suffix, 4 or 8 bytes each, which
    // no collection scans and no store marks.
    Kind { name: "flat-array", code: 42, traced: true, settable: true },
    // A table keyed by identity (`eqtable`, `fixpt_runtime::eqtable`): its
    // stamp, count and buckets in fields 1 to 3.
    Kind { name: "eqtable", code: 43, traced: true, settable: true },
    // A weak pair (`Heap::make_weak_pair`): field 2, its car, is not traced,
    // and a collection that finds its referent dead clears it to
    // `heap::WEAK_DEAD`; field 1, its cdr, is an ordinary field. The car is
    // the first field a scan meets (`main + 1`).
    Kind { name: "weak-pair", code: 44, traced: true, settable: true },
    // A frame of code in the native convention, flushed from its stack into
    // the heap (`fixpt-native`'s stack cache, `TODO.md` §91): laid out on
    // the stack as it is here, its header word below its link. Its fields:
    // the next frame out (or `#f`), its second word (a fixnum: where it
    // returns, or a control frame's), then its stack map or marker and its
    // values, the words its map leaves out 0; a trailer where it was copied
    // into the heap (none where it was flushed in place, on the stack); and
    // its raw words (`f64`s), its suffix.
    Kind { name: "native-frame", code: 45, traced: true, settable: true },
    // An I-cell (`(icell T R)`): field 2 whether it is full, field 3 its
    // value, field 4 the tasks waiting for it, a list of thunks (FX-26's
    // processes, `fixpt_runtime::sched`). Its own kind, so that a message
    // copied between processes shares it, as a capability, rather than
    // copying it.
    Kind { name: "icell", code: 46, traced: true, settable: true },
    // A process's mailbox (`(addr M R)`, `fixpt_runtime::sched`): fields 2
    // and 3 its messages, the oldest first then the newest first; field 4
    // the task waiting for one, a thunk, or `#f`.
    Kind { name: "mailbox", code: 47, traced: true, settable: true },
    // A keyword (FX-26's `#:name`): frozen, field 2 its name, a symbol;
    // interned (`Heap::make_keyword`), so one object for each name.
    Kind { name: "keyword", code: 48, traced: true, settable: false },
    // UTF-8 text (FX-26's `utf8`, `TODO.md` §306): frozen, no fields; its
    // suffix the text, valid UTF-8, its exact length the header's B
    // (`Heap::make_utf8`). Its count of characters is not kept (§310).
    Kind { name: "utf8", code: 49, traced: true, settable: false },
    // The same, all ASCII, so marked where it is made (`TODO.md` §310):
    // its count of characters its length in bytes.
    Kind { name: "utf8-ascii", code: 50, traced: true, settable: false },
    // A slice of a `utf8` (`TODO.md` §310): its values its owner, a whole
    // `utf8`, its start and end in the owner's suffix, and its count of
    // characters once known, written then (an immediate); a trailer
    // (`heap/utf8.rs`). Settable for that write: an image's immutable half
    // may be made read-only (`splice`), so a slice goes in the other.
    Kind { name: "utf8-slice", code: 51, traced: true, settable: true },
    // A slice of a bytevector and of a string (`TODO.md` §310): frozen,
    // its values its owner, a whole one, and its start and end in the
    // owner's elements; a trailer (`heap/views.rs`).
    Kind { name: "bytes-slice", code: 52, traced: true, settable: false },
    Kind { name: "str-slice", code: 53, traced: true, settable: false },
    // A mapping whose table lives in a file (`fixpt_runtime::mapfile`,
    // `TODO.md` §337, 5): frozen, values the file's bytes (a bytevector,
    // mapped), the description of its keys and values, and its count.
    Kind { name: "mapped-table", code: 54, traced: true, settable: false },
];

/// A flat array's element layouts: what `(flatlayout T)` is at run time.
pub const FLAT_I32: i64 = 0;
/// A flat array's length, as `blobref-index` is told it, when the array
/// runs to the end of its owner's suffix (`TODO.md` §77): its length is
/// what is left of the suffix, in elements, found when it is indexed.
/// Below 2^28, so that an array's operand (`array_operand`) stays a
/// fixnum; a literal length is below it.
pub const FLAT_TO_THE_END: i64 = 0x0fff_ffff;

/// A flat array's length `n` and element size, as one operand of the
/// primitives that index it and say its length (`%fx26-suffix-ref-index`,
/// `%fx26-suffix-ref-length`): `n << 32 | size`. Taken apart only by
/// [`array_operand_parts`]; the front end written in FX-26 says the same
/// (`parser-types.fx`, `k-array-operand`).
pub const fn array_operand(n: i64, size: i64) -> i64 {
    n << ARRAY_OPERAND_LENGTH_SHIFT | size
}

/// [`array_operand`]'s length and size.
pub const fn array_operand_parts(operand: i64) -> (i64, i64) {
    (operand >> ARRAY_OPERAND_LENGTH_SHIFT, operand & ((1 << ARRAY_OPERAND_SIZE_BITS) - 1))
}

/// Where in [`array_operand`] the length is, and how wide the size below
/// it: what machine code that takes one apart reads (`direct.rs`).
pub const ARRAY_OPERAND_LENGTH_SHIFT: u32 = 32;
pub const ARRAY_OPERAND_SIZE_BITS: u32 = 32;
pub const FLAT_U32: i64 = 1;
pub const FLAT_I64: i64 = 2;
pub const FLAT_U64: i64 = 3;
pub const FLAT_F32: i64 = 4;
pub const FLAT_F64: i64 = 5;

/// An element's size in bytes, by layout.
pub const fn flat_size(code: i64) -> usize {
    match code {
        FLAT_I32 | FLAT_U32 | FLAT_F32 => 4,
        _ => 8,
    }
}

pub const KIND_EXTENSION: u8 = 255;

/// Whether an object of kind `code` may have a field written with a
/// reference once it is made ([`Kind::settable`]); a kind there is not,
/// conservatively, may.
pub const fn settable(code: u8) -> bool {
    KIND_SETTABLE[code as usize]
}

const KIND_SETTABLE: [bool; 256] = {
    let mut t = [true; 256];
    let mut i = 0;
    while i < KINDS.len() {
        t[KINDS[i].code as usize] = KINDS[i].settable;
        i += 1;
    }
    t
};

/// A kind's code, by name.
pub const fn kind(name: &str) -> u8 {
    let mut i = 0;
    while i < KINDS.len() {
        if const_str_eq(KINDS[i].name, name) {
            return KINDS[i].code;
        }
        i += 1;
    }
    panic!("no such kind")
}

/// The stub that enters the native convention's `foreign` routine
/// (`docs/research/code-stubs.md`): the suffix of every bloblet in the code
/// area's stubbed part, so that native code calls any procedure as it calls
/// native code, `CLO` the callee and the count in its register already. A
/// tail jump through the state's field `foreign`, which `fixpt-native`'s
/// state has at `STATE_FOREIGN` (asserted there).
pub mod stub {
    pub const STATE_FOREIGN: usize = 288;

    /// x86_64: `jmp [r15 + foreign]`, then `int3`.
    pub const X86_64: [u8; 8] = {
        let d = (STATE_FOREIGN as u32).to_le_bytes();
        [0x41, 0xff, 0xa7, d[0], d[1], d[2], d[3], 0xcc]
    };

    /// arm64: `ldr x16, [x24, #foreign]; br x16`.
    pub const ARM64: [u8; 8] = {
        let ldr = (0xf940_0000 | ((STATE_FOREIGN as u32 / 8) << 10) | (24 << 5) | 16).to_le_bytes();
        let br = (0xd61f_0000u32 | (16 << 5)).to_le_bytes();
        [ldr[0], ldr[1], ldr[2], ldr[3], br[0], br[1], br[2], br[3]]
    };

    /// This machine's.
    pub const BYTES: [u8; 8] = if cfg!(target_arch = "aarch64") { ARM64 } else { X86_64 };
}

/// A closure (kind `closure`): its code and what it closed over. Laid out
/// `[extra…][code][stub][trailer]`, so that the code, read on every call,
/// and extra value `i`, read on every free-variable reference, are each at
/// a fixed offset from the suffix: one load, whatever the closure's size.
/// The AST engine's one extra value is the environment chain; the bytecode
/// engine's are the captured values. Field 2 is the heap's shared stub
/// (`Heap::foreign_stub`), what native code runs to call it, as it runs a
/// native closure's code there (`docs/research/code-stubs.md`).
pub mod closure {
    pub const CLOSURE_STUB: usize = 2;
    pub const CLOSURE_CODE: usize = 3;
    /// Extra value `i` is at `CLOSURE_EXTRA0 + i`.
    pub const CLOSURE_EXTRA0: usize = 4;
}

/// An AST-engine environment frame (kind `env-frame`), laid out like a
/// closure: `[slot…][parent][trailer]`, so a variable reference reads the
/// parent and a slot at fixed offsets, one load each.
pub mod frame {
    pub const FRAME_PARENT: usize = 2;
    /// Slot `i` is at `FRAME_SLOT0 + i`.
    pub const FRAME_SLOT0: usize = 3;
    pub const KIND: u8 = 35;
}

/// A slice of UTF-8 text (kind `utf8-slice`, `heap/utf8.rs`), its fields
/// by negative offset from its (empty) suffix, 1 its trailer: what native
/// code reads to read a slice in line (`TODO.md` §310). Its owner (a
/// bloblet: its bytes at `start` in its suffix); `start` and `end`,
/// fixnums, byte offsets into that suffix; its count of characters, a
/// fixnum, or `#f` while not known.
pub mod utf8_slice {
    pub const OWNER: usize = 2;
    pub const START: usize = 3;
    pub const END: usize = 4;
    pub const COUNT: usize = 5;
}

/// A slice of bytes or of a string (kinds `bytes-slice` and `str-slice`,
/// `heap/views.rs`), its fields so: its owner (a whole bytevector or
/// string); `start` and `end`, fixnums, counted in the owner's elements
/// (bytes, or characters). Read in line by native code (`TODO.md` §310).
pub mod view_slice {
    pub const OWNER: usize = 2;
    pub const START: usize = 3;
    pub const END: usize = 4;
}

/// The fields of a code bloblet (kind `code`), named by their negative offset
/// from the suffix, which is the code itself. Field 1 is the trailer, then
/// the metadata, then the code's **items**: item `i` is at offset
/// `CODE_ITEM0 + i`, a fixed distance from the code whatever the item count.
/// For interpreted code the items are its nodes; for compiled code, whose
/// instructions are the suffix, they are its constants. Either way the
/// engine reads one with one load.
pub mod code {
    /// Node offset, or bytecode entry offset (in 32-bit words).
    pub const CODE_ENTRY: usize = 2;
    /// Compiled code only: how many stack slots one activation needs.
    pub const CODE_FRAME: usize = 3;
    /// Compiled code only: how many values the closure captures.
    pub const CODE_FREE: usize = 4;
    pub const CODE_HAS_REST: usize = 5;
    pub const CODE_ARITY: usize = 6;
    pub const CODE_NAME: usize = 7;
    /// How many items follow.
    pub const CODE_ITEMS: usize = 8;
    /// Item 0; item `i` is at `CODE_ITEM0 + i`.
    pub const CODE_ITEM0: usize = 9;
    /// The fixed fields, the trailer not counted.
    pub const CODE_FIXED: usize = 7;

    pub const ALL: &[(&str, usize)] = &[
        ("entry", CODE_ENTRY),
        ("frame", CODE_FRAME),
        ("free", CODE_FREE),
        ("has-rest", CODE_HAS_REST),
        ("arity", CODE_ARITY),
        ("name", CODE_NAME),
        ("items", CODE_ITEMS),
        ("item0", CODE_ITEM0),
    ];
}

/// A cellular word (kind `cellular-code`): Forth's cellular code, as a
/// bloblet. Laid out `[cell…][twin][name][entry][trailer]`. `twin` is the
/// word's register code (PLAN.md, 13h′), or `#f`. `entry` is the fixnum
/// number of the routine that runs the word: `ROUTINE_DOCOL` for a word made
/// of cells, which runs them in increasing `k` from `WORD_CELL0`. A word
/// compiled to machine code has its code as its entry instead, as a
/// native procedure has (`docs/research/code-stubs.md`): a code bloblet in
/// the code area's native part, whose suffix is the code, run at the
/// bloblet's address in the area's execute view, and after it, at the
/// byte its field `COMPILED_RESUME` says, where the code resumes at each
/// cell (`Heap::make_word_code`). The word keeps its code alive; the
/// heap's collections keep it or let it go, as any code bloblet; and no
/// machine address is in either, so an image carries both as they are.
///
/// A cell is a fixnum, which names a primitive routine directly (token
/// threading, no word object needed), or a pointer to another word, which
/// runs that word's entry routine. A primitive that takes an operand, such
/// as `lit` or `branch`, takes it from the next cell.
///
/// The return stack holds pairs, the word and the fixnum `k` of the next
/// cell to run in it, so every entry is a Value and the stack is a root like
/// any other.
pub mod cellular {
    pub const KIND: u8 = 33;
    pub const WORD_ENTRY: usize = 2;
    pub const WORD_NAME: usize = 3;
    pub const WORD_TWIN: usize = 4;
    /// Cell `i` is at `WORD_CELL0 + i`.
    pub const WORD_CELL0: usize = 5;
    /// A compiled word's code bloblet's one field: where in its suffix its
    /// table of where to resume begins, in words, so that the fixnum's bits
    /// are the bytes (the table is word-aligned). The table has a word
    /// for each `k` of the word's fields, `8k` bytes in: 0 where its code
    /// does not resume, else 1 more than the byte of its code where it does.
    pub const COMPILED_RESUME: usize = 1;

    /// The routines, by number, with their stack effects. The first
    /// `PRIMITIVES` of them may appear as cells.
    pub const ROUTINES: &[(&str, &str)] = &[
        ("docol", "run a word's cells"),
        ("exit", "return to the calling word"),
        ("halt", "stop, leaving the data stack as the result"),
        ("lit", "( -- x ), x the next cell"),
        ("branch", "skip the next cell's fixnum of cells, counted after it"),
        ("0branch", "( flag -- ), branch if flag is #f"),
        ("execute", "( w -- ), run a word, or a primitive given as its fixnum"),
        ("dup", "( a -- a a )"),
        ("drop", "( a -- )"),
        ("swap", "( a b -- b a )"),
        ("over", "( a b -- a b a )"),
        ("+", "( a b -- a+b ), fixnums"),
        ("-", "( a b -- a-b ), fixnums"),
        ("<", "( a b -- a<b ), fixnums"),
        ("eq", "( a b -- flag ), the same Value"),
        ("field@", "( obj k -- x ), field k of a bloblet"),
        ("field!", "( x obj k -- ), field k of a bloblet"),
        ("cons", "( a b -- pair )"),
        ("car", "( pair -- a )"),
        ("cdr", "( pair -- b )"),
        // For FX-26 compiled to cellular code, after the MacScheme machine
        // (Larceny's `note13-malcode`): a call's arguments stay on the data
        // stack as its frame, found from a frame pointer; closures are flat,
        // their free values copied in; the closure running is a register,
        // as MacScheme's REG0. A return entry keeps the word, `k`, the frame
        // pointer and the closure.
        ("slot", "( -- x ), slot i of this frame; i the next cell"),
        ("slot!", "( x -- ), into slot i of this frame"),
        ("free", "( -- x ), free value i of the closure running"),
        ("global", "( -- x ), what the cell that is the next cell holds"),
        ("global!", "( x -- ), into the cell that is the next cell"),
        ("closure", "( v1 … vn -- c ), word w closed over the v's; w and n the next cells"),
        ("call", "( x1 … xn c -- r ), n the next cell: the x's become the callee's frame"),
        ("tailcall", "( x1 … xn c -- r ), the same, the x's replacing this frame"),
        ("return", "( … r -- r ), leave this frame, keeping r, and return"),
        ("prim", "( x1 … xn -- r ), the runtime's primitive p; p and n the next cells"),
        // Control, on the return stack: a prompt is two entries, where to
        // resume and a marker (tag, handler, data stack height); a mark is
        // one entry. A captured continuation copies the stacks above its
        // prompt (`CONT_*`).
        ("prompt", "( tag handler thunk -- r ), run the thunk under a prompt for tag"),
        ("abort", "( tag v -- ), to the nearest prompt for tag, whose handler gets v"),
        ("callcomp", "( proc tag -- r ), call proc with the continuation up to tag's prompt"),
        ("callcc", "( proc -- r ), call proc with the whole continuation"),
        ("withmark", "( key v thunk -- r ), run the thunk with key marked v"),
        ("firstmark", "( key default -- v ), the innermost mark for key"),
        ("currentmarks", "( key -- list ), every mark for key, innermost first"),
        ("marksof", "( k key -- list ), the marks for key in continuation k"),
        ("withmark-tail", "( key v thunk -- r ), withmark in tail position: the frame is left, and a mark for key on top replaced"),
        // Calls whose callee the checker typed as a subroutine, which is
        // then a closure: no test that it is one, no continuation's way,
        // and in tail position no stack-limit checks (a tail call grows
        // neither stack).
        ("tcall", "( x1 … xn c -- r ), call closure c; n the next cell"),
        ("ttailcall", "( x1 … xn c -- ), tail-call closure c; n the next cell"),
        // A continuation as a closure: the word `slot 0; free 0; resume`.
        ("resume", "( v k -- ), give continuation k the value v, in this frame's place"),
        // A procedure called before its definition ran. A checked program
        // cannot do that (a definition sees only those before it, and a
        // recursive one is a lambda); the trap guards against a compiler
        // that gets it wrong.
        ("undefined", "( -- ), trap: called before it was defined"),
        // Typed primitives: operations whose operands the checker has typed,
        // without the tests the types make needless. Overflow is still
        // checked; a machine that is an oracle may check the rest too.
        ("int-add", "( a b -- a+b ), ints: a bignum past a fixnum"),
        ("int-sub", "( a b -- a-b ), ints: a bignum past a fixnum"),
        ("int-less", "( a b -- a<b ), ints"),
        ("pair-car", "( pair -- a ), a pair"),
        ("pair-cdr", "( pair -- b ), a pair"),
        ("field", "( obj -- x ), field k of a bloblet that has it; k the next cell"),
        // A variadic procedure's (`vsubr`, `vlambda`): however many values
        // it was called with, the frame's count, as a list.
        ("rest", "( -- list ), this frame's values, from slot 0, as a list"),
        ("int-eq", "( a b -- a=b ), ints, fixnums or bignums"),
        // A closure that cellular code makes in a program whose convention
        // is native, where its type says `native` (`TODO.md` §97): what
        // `closure` makes, given to the runtime's `adapt`, a native closure
        // that calls it (`%fx26-convert`).
        ("nclosure", "( v1 … vn -- c ), word w closed over the v's, in the native convention; w and n the next cells"),
        // Likewise `callcomp` and `callcc` there: the continuation given in
        // the native convention, an adapter over the closure they give.
        ("ncallcomp", "( proc tag -- r ), callcomp, the continuation in the native convention"),
        ("ncallcc", "( proc -- r ), callcc, the continuation in the native convention"),
        // `callcomp`, the continuation one-shot: given a value a second
        // time, it fails (`call-with-oneshot-continuation`, `TODO.md` §98);
        // and that in the native convention.
        ("callone", "( proc tag -- r ), callcomp, the continuation resumed at most once"),
        ("ncallone", "( proc tag -- r ), callone, the continuation in the native convention"),
    ];
    pub const PRIMITIVES: usize = ROUTINES.len();

    /// How many cells after routine `name`'s cell are its operands, which
    /// are data, not code.
    pub const fn operands(name: &str) -> usize {
        let one: &[&str] = &["lit", "branch", "0branch", "slot", "slot!", "free", "global", "global!", "call", "tailcall", "tcall", "ttailcall", "field"];
        let two: &[&str] = &["closure", "prim", "nclosure"];
        let mut i = 0;
        while i < one.len() {
            if super::const_str_eq(one[i], name) {
                return 1;
            }
            i += 1;
        }
        let mut i = 0;
        while i < two.len() {
            if super::const_str_eq(two[i], name) {
                return 2;
            }
            i += 1;
        }
        0
    }

    /// A cellular closure's fields, `[free…][word][trailer]`: the word it
    /// runs, then free value `i` at `CLOSURE_FREE0 + i`, each one load.
    pub const CLOSURE_WORD: usize = 2;
    pub const CLOSURE_FREE0: usize = 3;
    /// A native procedure's code bloblet's field 2: the cellular word it
    /// was compiled from (`#f` if none), kept for showing it
    /// (`%disassemble`); field 1, `CODE_SELF`, is the bloblet itself.
    pub const CODE_SELF: usize = 1;
    pub const CODE_SOURCE: usize = 2;
    /// A global's cell, a plain bloblet: its value, its name (for showing),
    /// and how many times it has been written, a fixnum that every
    /// machine's `global!` and `setglbl` adds one to, and nothing else
    /// changes; what `global-guard` tests.
    pub const GLOBAL_VALUE: usize = 2;
    pub const GLOBAL_NAME: usize = 3;
    pub const GLOBAL_WRITES: usize = 4;
    pub const GLOBAL_FIELDS: usize = 3;

    /// A cellular continuation's fields: the data stack's values and the
    /// return stack's entries it took (vectors), where it was (word, `k`,
    /// frame pointer, closure), the data stack's height it started at,
    /// whether it is the whole continuation (`callcc`) or delimited, and how
    /// many regions were live when it was taken: reinstated whole, it ends
    /// any entered since, as an abort does; and which run of a machine took
    /// it (a fixnum, 0 for a run native code did not call): given a value
    /// in a run native code called, a whole continuation another run took
    /// is thrown past the native code, to that run; and the continuation of
    /// another machine's frames inside it, which it calls once its own are
    /// back, or `#f` (`fixpt_runtime::crossing`); and how many times it may
    /// be given a value (`Shots`, `TODO.md` §98).
    /// Field 2 is the heap's shared stub (`Heap::foreign_stub`), what native
    /// code runs to call one (`docs/research/code-stubs.md`).
    pub const CONT_STUB: usize = 2;
    pub const CONT_DS: usize = 3;
    pub const CONT_RS: usize = 4;
    pub const CONT_CUR: usize = 5;
    pub const CONT_K: usize = 6;
    pub const CONT_FP: usize = 7;
    pub const CONT_CLO: usize = 8;
    pub const CONT_BASE: usize = 9;
    pub const CONT_WHOLE: usize = 10;
    pub const CONT_REGIONS: usize = 11;
    pub const CONT_RUN: usize = 12;
    pub const CONT_INNER: usize = 13;
    pub const CONT_SHOTS: usize = 14;
    pub const CONT_FIELDS: usize = 13;

    pub const fn routine(name: &str) -> u64 {
        let mut i = 0;
        while i < ROUTINES.len() {
            if super::const_str_eq(ROUTINES[i].0, name) {
                return i as u64;
            }
            i += 1;
        }
        panic!("no such routine")
    }

    pub const ROUTINE_DOCOL: u64 = routine("docol");
}

/// Register code (kind `register-code`, PLAN.md 13h′): a procedure for the
/// MacScheme machine (Larceny Note 13), as a bloblet laid out as a cellular
/// word is, `[cell…][twin][name][entry][trailer]`, `twin` being the cellular
/// word it stands for. Its cells are instructions: an operation's number,
/// then its operands.
///
/// The machine has an accumulator, `RESULT`; `REG0`, the closure running;
/// general registers `REG1`…`REG{REGS}`, which hold the arguments on entry;
/// and a frame on the data stack, made by `save`, whose slots hold what must
/// outlive a call. Anything that may collect (the operations marked so)
/// may move every object, so across one only the frame keeps values: the
/// registers are dead after it, `RESULT` excepted.
pub mod regcode {
    /// The general registers. An operation on more values than there are
    /// (arguments, parameters, a closure's free values, a call-out's
    /// operands) has the first `REGS − 1` in REG1…REG7 and a list of the
    /// rest in REG8: Larceny's convention.
    pub const REGS: usize = 8;

    /// The operations: name, operand count, and what each does.
    pub const OPS: &[(&str, usize, &str)] = &[
        ("args", 1, "entered with n arguments in REG1…REGn; first, and only first (arities are static: nothing is checked)"),
        ("const", 1, "RESULT := x, the operand"),
        ("global", 1, "RESULT := the value in global cell g"),
        ("setglbl", 1, "global cell g := RESULT"),
        ("reg", 1, "RESULT := REGk"),
        ("setreg", 1, "REGk := RESULT"),
        ("movereg", 2, "REGk2 := REGk1"),
        ("lexical", 1, "RESULT := free value i of the closure running (REG0)"),
        ("save", 1, "push a frame of n slots, each #f"),
        ("pop", 1, "pop the frame of n slots"),
        ("stack", 1, "RESULT := frame slot n"),
        ("setstk", 1, "frame slot n := RESULT"),
        ("load", 2, "REGk := frame slot n"),
        ("store", 2, "frame slot n := REGk"),
        ("op1", 1, "RESULT := cellular routine r applied to RESULT"),
        ("op2", 2, "RESULT := cellular routine r applied to RESULT and REGk"),
        ("op2imm", 2, "RESULT := cellular routine r applied to RESULT and x"),
        ("field", 1, "RESULT := field k of the bloblet in RESULT"),
        ("setfield", 2, "field k of the bloblet in RESULT := REGj"),
        ("prim", 2, "RESULT := runtime primitive p applied to REG1…REGn; may collect"),
        ("lambda", 3, "RESULT := a closure of cellular word w over REG1…REGn, as stack routine r makes it (`closure`, or `nclosure` in a program whose convention is native); natively, a native closure; may collect"),
        ("invoke", 2, "call the procedure in RESULT with REG1…REGn, of convention c by its type (`CONVS`); RESULT := its value; may collect"),
        ("tailinvoke", 2, "the same in tail position, the frame popped: its value is this one's"),
        ("return", 0, "return RESULT, the frame popped"),
        ("branch", 1, "skip the operand's count of cells, counted after it"),
        ("branchf", 1, "the same if RESULT is #f"),
        ("cellular", 2, "cellular routine r with REG1…REGn as its data stack operands; RESULT := what it leaves; may collect"),
        ("invokeself", 1, "call the procedure running (REG0) with REG1…REGn, by its own entry; RESULT := its value; may collect"),
        ("global-guard", 3, "unless global cell g has been written n times (`cellular::GLOBAL_WRITES`), as when this code was compiled: what a fast version assumed of the global (a procedure inlined or specialized, a constant folded, a module's member folded through a `with`, `TODO.md` §42) it still holds; else skip the third operand's count of cells, counted after it; RESULT kept"),
        ("brancht", 1, "the same as branch if RESULT is not #f"),
        ("vargs", 0, "entered with any number of arguments, their count in a register (x9, natively), in REG1…REGn (past REGS, a list of the rest in the last); first, instead of args, and only first"),
        ("prim1", 1, "RESULT := runtime primitive p applied to RESULT: one that never collects (`fixpt_runtime::never_collects`), so that no register need be in the frame"),
        ("prim2", 2, "RESULT := such a primitive p applied to RESULT and REGk"),
        ("prim2imm", 2, "RESULT := such a primitive p applied to RESULT and x"),
        ("prim3imm", 3, "RESULT := such a primitive p applied to RESULT, x and REGk"),
        ("prim4imm", 4, "RESULT := such a primitive p applied to RESULT, x, REGj and REGk"),
    ];

    /// The conventions an `invoke`'s callee has, by its type (its second
    /// operand, `TODO.md` §97): how it is called.
    pub const CONVS: &[(&str, &str)] = &[
        ("fx", "any procedure: its kind looked at"),
        ("cellular", "a cellular closure: called as one, with no look"),
        ("native", "a native closure: natively, its code called, with no look; on a cellular machine, as fx, an adapter (`nclosure`) called through what it adapts"),
    ];

    pub const fn conv(name: &str) -> usize {
        let mut i = 0;
        while i < CONVS.len() {
            if super::const_str_eq(CONVS[i].0, name) {
                return i;
            }
            i += 1;
        }
        panic!("no such convention")
    }

    pub const fn op(name: &str) -> usize {
        let mut i = 0;
        while i < OPS.len() {
            if super::const_str_eq(OPS[i].0, name) {
                return i;
            }
            i += 1;
        }
        panic!("no such register operation")
    }
}

const fn const_str_eq(a: &str, b: &str) -> bool {
    let (a, b) = (a.as_bytes(), b.as_bytes());
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// The FX-26 module generated from this table: the same numbers, as FX-26
/// definitions, for FX-26 code that lays out or reads objects. Checked in as
/// `crates/fixpt-fx26/src/layout.fx`; a test there requires the file to be
/// exactly this.
/// `def` and its `comment`: on one line where it fits in 100 characters
/// (the `.fx` limit, `fixpt_tidy::fx_size`), else the comment above it,
/// its words wrapped.
fn commented(out: &mut String, def: &str, comment: &str) {
    if def.chars().count() + 4 + comment.chars().count() <= 100 {
        out.push_str(&format!("{def}  ; {comment}\n"));
        return;
    }
    let mut line = String::from(";;");
    for w in comment.split_whitespace() {
        if line.chars().count() + 1 + w.chars().count() > 100 {
            out.push_str(&line);
            out.push('\n');
            line = String::from(";;");
        }
        line.push(' ');
        line.push_str(w);
    }
    out.push_str(&format!("{line}\n{def}\n"));
}

/// The object layout as FX-26 definitions: `src/layout.fx` in `fixpt-fx26`,
/// a module file, which the conductor loads (`TODO.md` §68).
pub fn fx26_module() -> String {
    fx26_definitions()
}

/// The object layout's definitions.
fn fx26_definitions() -> String {
    let mut out = String::new();
    out.push_str(";;; The object layout, generated from `crates/fixpt-heap/src/layout.rs`.\n");
    out.push_str(";;; Do not edit: change the table there and regenerate, with\n");
    out.push_str(";;;   FIXPT_BLESS=1 cargo test -p fixpt-fx26 --test layout\n");
    out.push_str(";;; See `docs/object-model.md`. A module file, which the conductor loads.\n\n");
    out.push_str(";;; Tags: the low three bits of every word.\n");
    for t in TAGS {
        commented(&mut out, &format!("(define tag-{} int {})", t.name, t.bits), t.meaning);
    }
    out.push_str(&format!("(define tag-bits int {TAG_BITS})\n\n"));
    out.push_str(";;; The header word's bit fields: lowest bit, and width.\n");
    for f in HEADER_FIELDS {
        out.push_str(&format!("(define header-{}-lo int {})\n", f.name, f.lo));
        commented(&mut out, &format!("(define header-{}-width int {})", f.name, f.width), f.meaning);
    }
    out.push_str(&format!("(define extension-fields-lo int {})\n", X_FIELDS.lo));
    commented(&mut out, &format!("(define extension-fields-width int {})", X_FIELDS.width), X_FIELDS.meaning);
    out.push('\n');
    out.push_str(";;; Kinds.\n");
    for k in KINDS {
        out.push_str(&format!("(define kind-{} int {})\n", k.name, k.code));
    }
    out.push_str(&format!("(define kind-extension int {KIND_EXTENSION})\n\n"));
    out.push_str(";;; A closure's fields, and an environment frame's, by negative offset.\n");
    out.push_str(&format!("(define closure-code int {})\n", closure::CLOSURE_CODE));
    out.push_str(&format!("(define closure-extra0 int {})\n", closure::CLOSURE_EXTRA0));
    out.push_str(&format!("(define frame-parent int {})\n", frame::FRAME_PARENT));
    out.push_str(&format!("(define frame-slot0 int {})\n\n", frame::FRAME_SLOT0));
    out.push_str(";;; A `utf8` slice's fields, by negative offset. 1 is the trailer.\n");
    out.push_str(&format!("(define utf8-slice-owner int {})\n", utf8_slice::OWNER));
    out.push_str(&format!("(define utf8-slice-start int {})\n", utf8_slice::START));
    out.push_str(&format!("(define utf8-slice-end int {})\n", utf8_slice::END));
    out.push_str(&format!("(define utf8-slice-count int {})\n", utf8_slice::COUNT));
    out.push_str(&format!("(define view-slice-owner int {})\n", view_slice::OWNER));
    out.push_str(&format!("(define view-slice-start int {})\n", view_slice::START));
    out.push_str(&format!("(define view-slice-end int {})\n\n", view_slice::END));
    out.push_str(";;; A code bloblet's fields, by negative offset from its code. 1 is the trailer.\n");
    for (name, k) in code::ALL {
        out.push_str(&format!("(define code-{name} int {k})\n"));
    }
    out.push_str("\n;;; A cellular word's fields, by negative offset, and its routines by number.\n");
    out.push_str(&format!("(define word-entry int {})\n", cellular::WORD_ENTRY));
    out.push_str(&format!("(define word-name int {})\n", cellular::WORD_NAME));
    out.push_str(&format!("(define word-twin int {})\n", cellular::WORD_TWIN));
    out.push_str(&format!("(define word-cell0 int {})\n", cellular::WORD_CELL0));
    out.push_str(&format!("(define cellular-closure-word int {})\n", cellular::CLOSURE_WORD));
    out.push_str(&format!("(define cellular-closure-free0 int {})\n", cellular::CLOSURE_FREE0));
    out.push_str(&format!("(define global-value int {})\n", cellular::GLOBAL_VALUE));
    out.push_str(&format!("(define global-writes int {})\n", cellular::GLOBAL_WRITES));
    for (i, (name, effect)) in cellular::ROUTINES.iter().enumerate() {
        commented(&mut out, &format!("(define routine-{} int {i})", fx_name(name)), effect);
    }
    out.push_str("\n;;; Register code's instructions by number, and how many registers it has.\n");
    for (i, (name, n, meaning)) in regcode::OPS.iter().enumerate() {
        commented(&mut out, &format!("(define rop-{} int {i})", fx_name(name)), &format!("{n}: {meaning}"));
    }
    out.push_str(&format!("(define register-regs int {})\n", regcode::REGS));
    out.push_str("\n;;; The conventions of an `invoke`'s callee, by its type (its second operand).\n");
    for (i, (name, meaning)) in regcode::CONVS.iter().enumerate() {
        commented(&mut out, &format!("(define rconv-{name} int {i})"), meaning);
    }
    out
}

/// A routine's name as an FX-26 identifier.
fn fx_name(name: &str) -> String {
    match name {
        "+" => "add".into(),
        "-" => "sub".into(),
        "<" => "less".into(),
        "field@" => "field-ref".into(),
        "field!" => "field-set".into(),
        "0branch" => "zbranch".into(),
        n => n.into(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_header_fields_tile_the_word() {
        let mut covered = 0u64;
        for f in HEADER_FIELDS {
            let bits = f.mask() << f.lo;
            assert_eq!(covered & bits, 0, "{} overlaps", f.name);
            covered |= bits;
        }
        assert_eq!(covered, u64::MAX, "the header has unassigned bits");
    }

    #[test]
    fn tags_are_distinct_and_complete() {
        let mut seen = [false; 8];
        for t in TAGS {
            assert!(!seen[t.bits as usize], "tag {} reused", t.name);
            seen[t.bits as usize] = true;
        }
        assert!(seen.iter().all(|s| *s));
    }

    #[test]
    fn kinds_fit_and_are_distinct() {
        let mut seen = crate::HashSet::default();
        for k in KINDS {
            assert!((k.code as u64) <= H_KIND.max());
            assert_ne!(k.code, KIND_EXTENSION, "{} takes the extension code", k.name);
            assert!(seen.insert(k.code), "kind code {} reused", k.code);
        }
    }
}
