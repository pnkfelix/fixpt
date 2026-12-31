//! The initial environment.
//!
//! The memory operations have FX-87's types, from its standard environment
//! (`crates/fixpt-fx87/src/standard.fx`), less the trailing `@=` that FX-87
//! uses for the region of a variable's own binding, which the kernel does not
//! have. `cwcc` has the type PLDI '89 gives it (p. 4), binders written in
//! FX-87's parenthesised style.
//!
//! Lists are FX-87's: `(listof t r)` is `nil` or a pair whose tail is the
//! list again. `(pairof a b r)` is a pair, never `nil`; `(oneof nil (pairof a
//! b r))` is one that may be, which `null?` tests for, and the type the pair
//! operations take (`docs/fx26.md`, "Lists are FX-87's").
//!
//! The delimited-control operations are this project's (`docs/fx26.md`,
//! "Control, typed"). They keep SRFI 226's names where they mean the same
//! thing: `make-continuation-prompt-tag`, `abort-current-continuation`,
//! `call-with-composable-continuation` and `make-continuation-mark-key`;
//! `call-with-oneshot-continuation` is ours, as is the `oneshot` type.
//! `with-mark` takes a thunk where Scheme's `with-continuation-mark` is
//! syntax, and `first-mark`, `current-marks` and `marks-of` read marks.
//! Delimiting is the `prompt` form, not a constant: see `Checker`'s rule for
//! it.
//!
//! Characters, strings and comparisons are what the eager reader needs, with
//! Scheme's names. Strings are immutable here — nothing is given that could
//! change one — so making one is no effect. `datum` is a Scheme datum, as a
//! reader produces: opaque, built by the `datum-` operations and taken apart
//! by their inspectors, and immutable too, so building one is pure.

pub const ENTRIES: &[(&str, &str)] = &[
    ("new", "(poly ((r region)) (poly ((t type)) (subr (alloc r) (t) (ref t r))))"),
    ("get", "(poly ((r region)) (poly ((t type)) (subr (read r) ((ref t r)) t)))"),
    ("set", "(poly ((r region)) (poly ((t type)) (subr (write r) ((ref t r) t) unit)))"),
    ("cons", "(poly ((r region)) (poly ((t1 type) (t2 type)) (subr (alloc r) (t1 t2) (pairof t1 t2 r))))"),
    // `cons` in a region given as a value, which a `letrena` or `letreap`
    // binds: there, rather than in the heap.
    ("rcons", "(poly ((p place) (r region p)) (poly ((t1 type) (t2 type)) (subr (maxeff (alloc r) (alloc p)) ((place p) t1 t2) (pairof t1 t2 r))))"),
    ("rnew", "(poly ((p place) (r region p)) (poly ((t type)) (subr (maxeff (alloc r) (alloc p)) ((place p) t) (ref t r))))"),
    ("rmake-array", "(poly ((p place) (r region p)) (poly ((t type)) (subr (maxeff (alloc r) (alloc p)) ((place p) int t) (arrayof t r))))"),
    ("rmake-string", "(poly ((p place) (r region p)) (subr (maxeff (alloc r) (alloc p)) ((place p) int char) (stringof r)))"),
    ("rmake-icell", "(poly ((p place) (r region p)) (poly ((t sendable)) (subr (maxeff (alloc r) (alloc p)) ((place p)) (icell t r))))"),
    ("car", "(poly ((r region)) (poly ((t1 type) (t2 type)) (subr (read r) ((oneof nil (pairof t1 t2 r))) t1)))"),
    ("cdr", "(poly ((r region)) (poly ((t1 type) (t2 type)) (subr (read r) ((oneof nil (pairof t1 t2 r))) t2)))"),
    // The identity, which the native convention's compiler declines: a
    // procedure calling it runs as cellular code.
    ("stay-cellular", "(poly ((t type)) (subr pure (t) t))"),
    ("set-car!", "(poly ((r region)) (poly ((t1 type) (t2 type)) (subr (write r) ((oneof nil (pairof t1 t2 r)) t1) unit)))"),
    ("set-cdr!", "(poly ((r region)) (poly ((t1 type) (t2 type)) (subr (write r) ((oneof nil (pairof t1 t2 r)) t2) unit)))"),
    // The empty list, of any element type at any region: `(proj nil @r
    // int)`. (It was any pair type, FX-87's `null ≤ pairof`, which `proj`
    // needed the tail's type for, the list's own; until PLAN Q7's `null`
    // and unions, `nil` is a list.)
    ("nil", "(poly ((r region) (t type)) (listof t r))"),
    // The absent pair: `nil`, at any pair type, for "a pair, or none" (a
    // table's entry, say). `nil`'s type until 2026-09-29.
    ("no-pair", "(poly ((r region) (t1 type) (t2 type)) (oneof nil (pairof t1 t2 r)))"),
    // The shape predicates (`check::SHAPES`): of any value, whether it has
    // the shape, which narrows a union (`docs/research/logical-types.md`).
    ("null?", "(poly ((t type)) (subr pure (t) (bool (then (shape 0 nil) (= (length 0) (lit 0))) (else (not (shape 0 nil)) (<= (lit 1) (length 0))))))"),
    ("pair?", "(poly ((t type)) (subr pure (t) (bool (then (shape 0 pair)) (else (not (shape 0 pair))))))"),
    ("int?", "(poly ((t type)) (subr pure (t) (bool (then (shape 0 int)) (else (not (shape 0 int))))))"),
    ("char?", "(poly ((t type)) (subr pure (t) (bool (then (shape 0 char)) (else (not (shape 0 char))))))"),
    ("bool?", "(poly ((t type)) (subr pure (t) (bool (then (shape 0 bool)) (else (not (shape 0 bool))))))"),
    ("string?", "(poly ((t type)) (subr pure (t) (bool (then (shape 0 string)) (else (not (shape 0 string))))))"),
    ("f64?", "(poly ((t type)) (subr pure (t) (bool (then (shape 0 f64)) (else (not (shape 0 f64))))))"),
    // A loaded file's value read from its `.fasl` (`docs/research/fasl.md`):
    // what a load of it is checked as, at the type the `.fasl` says,
    // `(the T §fasl-value)`. Never compiled: the driver gives the load's
    // hidden global the value itself. Not a procedure, so that a type `T`
    // that is a dependent one's asks nothing of a call.
    ("§fasl-value", "(poly ((t type)) t)"),
    // And a maker's result, made with its effect, in a `lambda` of the
    // parameters as its source wrote them: `((the (subr E () R) §fasl-effects))`.
    ("§fasl-effects", "(poly ((e effect) (t type)) (subr e () t))"),
    ("vector?", "(poly ((t type)) (subr pure (t) (bool (then (shape 0 vector)) (else (not (shape 0 vector))))))"),
    ("bytevector?", "(poly ((t type)) (subr pure (t) (bool (then (shape 0 bytevector)) (else (not (shape 0 bytevector))))))"),
    ("symbol?", "(poly ((t type)) (subr pure (t) (bool (then (shape 0 symbol)) (else (not (shape 0 symbol))))))"),
    ("keyword?", "(poly ((t type)) (subr pure (t) (bool (then (shape 0 keyword)) (else (not (shape 0 keyword))))))"),
    ("procedure?", "(poly ((t type)) (subr pure (t) (bool (then (shape 0 procedure)) (else (not (shape 0 procedure))))))"),
    ("array?", "(poly ((t type)) (subr pure (t) (bool (then (shape 0 bloblet)) (else (not (shape 0 bloblet))))))"),
    ("f32?", "(poly ((t type)) (subr pure (t) (bool (then (shape 0 f32)) (else (not (shape 0 f32))))))"),
    ("ref?", "(poly ((t type)) (subr pure (t) (bool (then (shape 0 box)) (else (not (shape 0 box))))))"),
    ("sum?", "(poly ((t type)) (subr pure (t) (bool (then (shape 0 sum)) (else (not (shape 0 sum))))))"),
    ("product?", "(poly ((t type)) (subr pure (t) (bool (then (shape 0 product)) (else (not (shape 0 product))))))"),
    ("+", "(subr pure (int int) int)"),
    ("-", "(subr pure (int int) int)"),
    // A finite list's length, as a natural of its size.
    ("length", "(poly ((t type) (n size)) (subr pure ((nlist t n)) (nat n)))"),
    ("=", "(subr pure (int int) (bool (then (= 0 1)) (else (not (= 0 1)))))"),
    (
        "cwcc",
        "(poly ((r region)) (poly ((t type)) (poly ((e effect))
           (subr (maxeff (comefrom r) e)
                 ((subr e ((subr (goto r) (t) void)) t))
                 t))))",
    ),
    ("<", "(subr pure (int int) (bool (then (< 0 1)) (else (<= 1 0))))"),
    (">", "(subr pure (int int) (bool (then (< 1 0)) (else (<= 0 1))))"),
    ("<=", "(subr pure (int int) (bool (then (<= 0 1)) (else (< 1 0))))"),
    (">=", "(subr pure (int int) (bool (then (<= 1 0)) (else (< 0 1))))"),
    ("*", "(subr pure (int int) int)"),
    ("modulo", "(subr pure (int int) int)"),
    ("quotient", "(subr pure (int int) int)"),
    ("not", "(subr pure (bool) bool)"),
    ("char=?", "(subr pure (char char) bool)"),
    ("char-whitespace?", "(subr pure (char) bool)"),
    ("char-numeric?", "(subr pure (char) bool)"),
    ("char-alphabetic?", "(subr pure (char) bool)"),
    ("char-downcase", "(subr pure (char) char)"),
    ("char->integer", "(subr pure (char) int)"),
    ("integer->char", "(subr pure (int) char)"),
    ("char-in?", "(subr pure (char string) bool)"),
    ("string-append", "(vsubr pure string string)"),
    // Lengths never below 0: naturals.
    // Each of a string at any region, `(stringof r)`; `string` is
    // `(stringof const)`, at which a read is pure (the user's, 2026-10-28).
    ("string-length", "(poly ((r region)) (subr pure ((stringof r)) nat))"),
    ("string-ref", "(poly ((r region)) (subr (read r) ((stringof r) int) char))"),
    // Of a string view (`TODO.md` §310), a copy.
    ("substring", "(poly ((r region)) (subr (read r) ((strof r) int int) string))"),
    ("string=?", "(poly ((r1 region) (r2 region)) (subr (maxeff (read r1) (read r2)) ((stringof r1) (stringof r2)) bool))"),
    // A string made, written and copied at a region, as a bytevector is:
    // frozen (`letfreeze`), it is a `string`, nothing copied.
    ("make-string", "(poly ((r region)) (subr (alloc r) (int char) (stringof r)))"),
    ("string-set!", "(poly ((r region)) (subr (write r) ((stringof r) int char) unit))"),
    ("string-fill!", "(poly ((r region)) (subr (write r) ((stringof r) char) unit))"),
    ("string-copy", "(poly ((r1 region) (r2 region)) (subr (maxeff (read r1) (alloc r2)) ((stringof r1) int int) (stringof r2)))"),
    ("string-copy!", "(poly ((r1 region) (r2 region)) (subr (maxeff (read r1) (write r2)) ((stringof r2) int (stringof r1) int int) unit))"),
    // `f64`, IEEE binary64 (`docs/fx26.md`, "Floats").
    ("f64+", "(subr pure (f64 f64) f64)"),
    ("f64-", "(subr pure (f64 f64) f64)"),
    ("f64*", "(subr pure (f64 f64) f64)"),
    ("f64/", "(subr pure (f64 f64) f64)"),
    ("f64-min", "(subr pure (f64 f64) f64)"),
    ("f64-max", "(subr pure (f64 f64) f64)"),
    ("f64-atan2", "(subr pure (f64 f64) f64)"),
    ("f64-expt", "(subr pure (f64 f64) f64)"),
    // No propositions: with a NaN, `(not (< a b))` is not `(<= b a)`.
    ("f64<", "(subr pure (f64 f64) bool)"),
    ("f64<=", "(subr pure (f64 f64) bool)"),
    ("f64>", "(subr pure (f64 f64) bool)"),
    ("f64>=", "(subr pure (f64 f64) bool)"),
    ("f64=", "(subr pure (f64 f64) bool)"),
    ("f64-abs", "(subr pure (f64) f64)"),
    ("f64-neg", "(subr pure (f64) f64)"),
    ("f64-sqrt", "(subr pure (f64) f64)"),
    ("f64-floor", "(subr pure (f64) f64)"),
    ("f64-ceiling", "(subr pure (f64) f64)"),
    ("f64-truncate", "(subr pure (f64) f64)"),
    ("f64-round", "(subr pure (f64) f64)"),
    ("f64-exp", "(subr pure (f64) f64)"),
    ("f64-log", "(subr pure (f64) f64)"),
    ("f64-sin", "(subr pure (f64) f64)"),
    ("f64-cos", "(subr pure (f64) f64)"),
    ("f64-tan", "(subr pure (f64) f64)"),
    ("f64-asin", "(subr pure (f64) f64)"),
    ("f64-acos", "(subr pure (f64) f64)"),
    ("f64-atan", "(subr pure (f64) f64)"),
    ("f64-nan?", "(subr pure (f64) bool)"),
    ("f64-infinite?", "(subr pure (f64) bool)"),
    ("f64-finite?", "(subr pure (f64) bool)"),
    ("int->f64", "(subr pure (int) f64)"),
    ("f64->int", "(subr pure (f64) int)"),
    ("f64->string", "(subr pure (f64) string)"),
    ("string->f64", "(poly ((r region)) (subr (alloc r) (string) (listof f64 r)))"),
    // `f32`, IEEE binary32, an immediate (`docs/fx26.md`, "Floats").
    ("f32+", "(subr pure (f32 f32) f32)"),
    ("f32-", "(subr pure (f32 f32) f32)"),
    ("f32*", "(subr pure (f32 f32) f32)"),
    ("f32/", "(subr pure (f32 f32) f32)"),
    ("f32-min", "(subr pure (f32 f32) f32)"),
    ("f32-max", "(subr pure (f32 f32) f32)"),
    ("f32<", "(subr pure (f32 f32) bool)"),
    ("f32<=", "(subr pure (f32 f32) bool)"),
    ("f32>", "(subr pure (f32 f32) bool)"),
    ("f32>=", "(subr pure (f32 f32) bool)"),
    ("f32=", "(subr pure (f32 f32) bool)"),
    ("f32-abs", "(subr pure (f32) f32)"),
    ("f32-neg", "(subr pure (f32) f32)"),
    ("f32-sqrt", "(subr pure (f32) f32)"),
    ("f32-floor", "(subr pure (f32) f32)"),
    ("f32-ceiling", "(subr pure (f32) f32)"),
    ("f32-truncate", "(subr pure (f32) f32)"),
    ("f32-round", "(subr pure (f32) f32)"),
    ("f32-nan?", "(subr pure (f32) bool)"),
    ("f32-infinite?", "(subr pure (f32) bool)"),
    ("f32-finite?", "(subr pure (f32) bool)"),
    ("int->f32", "(subr pure (int) f32)"),
    ("f32->int", "(subr pure (f32) int)"),
    ("f32->string", "(subr pure (f32) string)"),
    ("f32->f64", "(subr pure (f32) f64)"),
    ("f64->f32", "(subr pure (f64) f32)"),
    // A float's bits, and back (`TODO.md` §77: what reading a suffix's bytes
    // as one, by hand, takes).
    ("f64->bits", "(subr pure (f64) u64)"),
    ("bits->f64", "(subr pure (u64) f64)"),
    ("f32->bits", "(subr pure (f32) u32)"),
    ("bits->f32", "(subr pure (u32) f32)"),
    // Flat arrays (Q6): made by a layout, the elements raw.
    ("make-flatarray", "(poly ((r region)) (poly ((t type)) (subr (alloc r) ((flatlayout t) int t) (flatarrayof t r))))"),
    ("flatarray-ref", "(poly ((r region)) (poly ((t type)) (subr (read r) ((flatarrayof t r) int) t)))"),
    ("flatarray-set!", "(poly ((r region)) (poly ((t type)) (subr (write r) ((flatarrayof t r) int t) unit)))"),
    ("flatarray-length", "(poly ((r region)) (poly ((t type)) (subr pure ((flatarrayof t r)) nat)))"),
    ("i32-flat", "(subr pure () (flatlayout i32))"),
    ("u32-flat", "(subr pure () (flatlayout u32))"),
    ("i64-flat", "(subr pure () (flatlayout i64))"),
    ("u64-flat", "(subr pure () (flatlayout u64))"),
    ("f32-flat", "(subr pure () (flatlayout f32))"),
    ("f64-flat", "(subr pure () (flatlayout f64))"),
    // The fixed-width integers (PLAN.md, Q2 b): wrapping arithmetic.
    // I/O (`TODO.md` §84): each with an effect of the fixed family; a
    // failure a value the program sees.
    ("write-out", "(subr (io stdout) (str) (sumof (done unit) (failed io-error)))"),
    ("write-err", "(subr (io stderr) (str) (sumof (done unit) (failed io-error)))"),
    ("exit", "(subr (io exit) (int) void)"),
    // Files: a path as the working directory resolves it; what is read made
    // at a region; a file replaced whole, atomically.
    // A line of the standard input, its ending left off; or its end.
    ("read-line", "(subr (io stdin) () (sumof (line string) (eof unit) (failed io-error)))"),
    // The standard input by bytes, and the terminal (`TODO.md` §95).
    ("read-byte", "(subr (io stdin) () (sumof (byte u8) (eof unit) (failed io-error)))"),
    (
        "read-bytes",
        "(poly ((r region)) (subr (maxeff (io stdin) (write r)) ((bytevectorof r) int int)
           (sumof (count int) (eof unit) (failed io-error))))",
    ),
    ("stdin-ready?", "(subr (io stdin-poll) () bool)"),
    ("terminal-raw", "(subr (io terminal) () (sumof (done unit) (not-a-terminal unit) (failed io-error)))"),
    ("terminal-restore", "(subr (io terminal) () (sumof (done unit) (not-a-terminal unit) (failed io-error)))"),
    (
        "terminal-size",
        "(subr (io terminal) () (sumof (size (productof (rows int) (columns int))) (not-a-terminal unit) (failed io-error)))",
    ),
    // Code a program makes (`TODO.md` §97, `docs/research/
    // declared-conventions.md`): a bloblet's copy in the code area, its
    // suffix machine code, sealed; a procedure of it, at the type `the`
    // gives; whether this machine runs native code at all.
    ("seal-code", "(poly ((a type)) (subr (io native) (a) a))"),
    ("native-procedure", "(poly ((a type) (t type)) (subr (io native) (a) t))"),
    ("native-code?", "(subr pure () bool)"),
    // The native convention's clauses, one to a string, as `define-convention`
    // compares them.
    ("native-convention", "(poly ((r region)) (subr (alloc r) () (listof string r)))"),
    ("native-conventions", "(poly ((r region)) (subr (alloc r) () (listof (listof string r) r)))"),
    // The clock: monotonic nanoseconds since the run began, and a sleep
    // until a time on it. The program's own arguments.
    ("clock", "(subr (io clock-read) () i64)"),
    ("sleep-until", "(subr (io clock) (i64) unit)"),
    ("args", "(poly ((r region)) (subr (maxeff (io args) (alloc r)) () (listof string r)))"),
    ("read-file", "(poly ((r region)) (subr (maxeff (io fs-read) (alloc r)) (string) (sumof (data (bytevectorof r)) (failed io-error))))"),
    // A file as frozen bytes, mapped: only the pages touched read
    // (`TODO.md` §337, 2).
    ("mmap-file", "(subr (io fs-read) (string) (sumof (data bytes) (full unit) (failed io-error)))"),
    // Files appended to, renamed, deleted; directories made (`TODO.md`
    // §337, 6).
    ("append-file", "(poly ((r region)) (subr (maxeff (io fs-write) (read r)) (string (bytesof r)) (sumof (done unit) (failed io-error))))"),
    ("rename-file", "(subr (io fs-write) (string string) (sumof (done unit) (failed io-error)))"),
    ("delete-file", "(subr (io fs-write) (string) (sumof (done unit) (gone unit) (failed io-error)))"),
    ("make-directory", "(subr (io fs-write) (string) (sumof (done unit) (exists unit) (failed io-error)))"),
    // Sockets (`TODO.md` §337, 7): Unix-domain, a read giving what has come
    // (at most 64 KiB), frozen; a direct read, accept or write waits as
    // `read-byte` does, a `pselect` arm its task alone.
    ("listen-local", "(subr (io socket) (string) (sumof (listening listener) (failed io-error)))"),
    ("connect-local", "(subr (io socket) (string) (sumof (connected socket) (failed io-error)))"),
    ("accept", "(subr (io socket) (listener) (sumof (connected socket) (failed io-error)))"),
    ("socket-read", "(subr (io socket) (socket) (sumof (data bytes) (eof unit) (failed io-error)))"),
    ("socket-read-exactly", "(subr (io socket) (socket int) (sumof (data bytes) (eof unit) (failed io-error)))"),
    ("socket-write", "(poly ((r region)) (subr (maxeff (io socket) (read r)) (socket (bytesof r)) (sumof (done unit) (failed io-error))))"),
    ("socket-close", "(subr (io socket) (socket) unit)"),
    ("listener-close", "(subr (io socket) (listener) unit)"),
    ("sockets-reclaim!", "(subr (io socket) () int)"),
    // Fingerprints, FNV-1a 64, kept on disk (`TODO.md` §337, 4): of bytes,
    // of a `utf8`'s, of a string's UTF-8, so the last two agree.
    ("bytes-fingerprint", "(poly ((r region)) (subr (read r) ((bytesof r)) i64))"),
    ("utf8-fingerprint", "(subr pure (utf8) i64)"),
    ("string-fingerprint", "(poly ((r region)) (subr (read r) ((strof r)) i64))"),
    // A procedural macro's transformer run, for the expander written in
    // FX-26 (`macros-procedural.fx`; `TODO.md` §228): FX-26 text in, `=` and
    // its last form's value or `!` and why not out. It only computes, and
    // gives the same for the same text.
    ("§macros:expand-procedural", "(subr spin (string) string)"),
    // A transformer called on a use's datum in the expansion's phase-1
    // namespace (`phase1.rs`): its style, text, the datum, the expansion, and
    // the phase-1 forms in force where it was defined.
    ("§macros:call-procedural", "(subr spin (int string datum string (listof string acyclic)) (sumof (ok datum) (failed string) (apart unit)))"),
    ("§macros:limit", "(subr spin (string) string)"),
    // A report of a clause's worlds (`macros-worlds.fx`).
    ("§macros:worlds", "(subr spin (string) unit)"),
    ("list-dir", "(poly ((r region)) (subr (maxeff (io fs-read) (alloc r)) (string) (sumof (names (listof string r)) (failed io-error))))"),
    // Heist's (`FIXPT-CHANGES.md` F3): the checker's type of the innermost
    // expression of a program text at a character (`typeat.rs`). Reading the
    // files it loads is its effect.
    ("type-at", "(subr (io fs-read) (string int) string)"),
    // `stage` (`docs/research/eval.md`), the form: `(tagcase ((proj %stage
    // E R) m code) …)`, `code` a datum, as a quote makes or a program
    // builds. Checked at each call, where `m`'s type is a module's
    // (`made_staged`): each checker gives the compilers `m`'s type, `E` and
    // `R`, printed, to give the checker that runs with `text`.
    // On the evaluator written in FX-26, which checks and runs it itself:
    // `stage`'s code wrapped, the type it is checked as, as a rep, its
    // holes filled, and the files it loads; or why not (`stage.rs`'s
    // `wrap_staged`).
    // Evidence of an effect, a region and a type (`docs/research/eval.md`,
    // "Evidence"): the forms `reify-effect`, `reify-region` and
    // `reify-type`, each called with the evidence `given` it, a product,
    // where what it is of is noted.
    ("§reify-effect", "(poly ((e effect)) (poly ((g type)) (subr pure (g) (effectrep e))))"),
    ("§reify-region", "(poly ((r region)) (poly ((g type)) (subr pure (g) (regionrep r))))"),
    ("§reify-type", "(poly ((t type)) (poly ((g type)) (subr pure (g) (typerep t))))"),
    // The same on the evaluator written in FX-26, which keeps evidence as
    // the text it is: what is noted (`fresh` or not, and what it is of),
    // given the names and their evidence.
    // A bound made of exact evidence: the same text, of at most what it is
    // of, covariant.
    ("effect-bound", "(poly ((e effect)) (subr pure ((effectrep e)) (effectbound e)))"),
    ("type-bound", "(poly ((t type)) (subr pure ((typerep t)) (typebound t)))"),
    // A `reify-…`'s rep, on the evaluator (`fixpt_runtime::evidence::reified_rep`),
    // empty if none.
    ("§reify-rep", "(poly ((r region)) (subr (maxeff (alloc r) (read r)) (string wcell string (listof (bytevectorof r) acyclic)) (bytevectorof r)))"),
    (
        "§stage-wrap",
        concat!(
            "(poly ((r region) (o region)) (subr (maxeff spin (io fs-read) (read r) (alloc o)) (string string wcell ",
            "(listof (bytevectorof r) acyclic)) (sumof (wrapped (productof (1 string) (2 int) (3 int) (4 (bytevectorof o)) ",
            "(5 (listof (productof (1 int) (2 int) (3 string) (4 string) (5 string) (6 string)) acyclic)))) ",
            "(failed stage-failure))))",
        ),
    ),
    // Sessions on the evaluator written in FX-26 (`fx-ast-eval`), which
    // keeps a session as an array of its own values and runs each step's
    // forms, given as text (`fixpt-fx26`'s `sessions.rs`, "evaluated"): a
    // form checked, given the module's type, the effect, the result type
    // and the code, written out; a pending definition readied, given the
    // decision's tag; whether one redefines. A session, made, and a
    // pending definition are the runtime's, never looked in.
    (
        "§session-eval-check",
        concat!(
            "(poly ((r region) (t type) (s region)) (subr (maxeff spin (io fs-read) (read s)) ((arrayof t r) string string ",
            "wcell (listof (bytevectorof s) acyclic)) (sumof (run int) (ok (sumof (definition (arrayof t r)))) (failed stage-failure))))",
        ),
    ),
    ("§session-eval-ready", "(poly ((r region)) (poly ((t type)) (subr (maxeff spin (io fs-read) (read r) (write r)) ((arrayof t r) (arrayof t r) string) (sumof (run int) (failed stage-failure)))))"),
    ("§session-eval-make", "(poly ((r region)) (poly ((t type)) (subr (alloc r) (t) (arrayof t r))))"),
    ("§session-eval-committed!", "(poly ((r region)) (poly ((t type)) (subr (maxeff (read r) (write r)) ((arrayof t r) (arrayof t r)) (sumof (defined string) (failed stage-failure)))))"),
    ("§session-eval-redefines", "(poly ((r region)) (poly ((t type)) (subr (read r) ((arrayof t r) (arrayof t r)) (sumof (fresh unit) (redefines session-redefinition)))))"),
    // Sessions (`docs/research/eval.md`, "Sessions"): a module's code's
    // definitions, which last. `session-check` is a form over
    // `§session-check`, checked at each call as `stage` is: an expression,
    // the procedure that evaluates it, or a definition, pending;
    // `session-commit!` one over `%session-ready`, the initializer the
    // program runs, then `%session-committed!`.
    // Where a path a staged `load-module` names is from, if relative; the
    // evaluator's (`fx-ast-eval`), whose own effects have no `stage`.
    ("stage-directory!", "(subr stage (string) unit)"),
    ("§stage-eval-directory!", "(subr (io fs-read) (string) unit)"),
    ("session-directory!", "(poly ((m type) (r region)) (subr (write r) ((sessionof m r) string) unit))"),
    ("§session-eval-directory!", "(poly ((r region)) (poly ((t type)) (subr (write r) ((arrayof t r) string) unit)))"),
    ("make-session", "(poly ((r region)) (poly ((m type)) (subr (alloc r) (m) (sessionof m r))))"),
    ("§session-check", "(poly ((e effect) (t type)) (poly ((m type) (r region) (g type)) (subr (maxeff stage spin (read r)) ((sessionof m r) datum g) (sumof (ok (sumof (expression (subr e () t)) (definition (pending e r)))) (failed stage-failure)))))"),
    ("session-redefines", "(poly ((m type) (r region) (e effect)) (subr (read r) ((sessionof m r) (pending e r)) (sumof (fresh unit) (redefines session-redefinition))))"),
    ("%session-ready", "(poly ((m type) (r region) (e effect)) (subr (read r) ((sessionof m r) (pending e r) session-decision) (sumof (go (subr (maxeff e (write r)) () unit)) (failed stage-failure))))"),
    ("%session-committed!", "(poly ((m type) (r region) (e effect)) (subr (maxeff (read r) (write r)) ((sessionof m r) (pending e r)) (sumof (defined string) (failed stage-failure))))"),
    ("%stage", "(poly ((e effect) (r type)) (poly ((m type) (g type)) (subr (maxeff stage spin) (m datum g) (sumof (ok (subr e () r)) (failed stage-failure)))))"),
    // Heist's (`FIXPT-CHANGES.md` F4): programs run beside this one, by
    // number. Started by name and arguments, in a directory (\"\": this
    // one's), standard output and error one stream; what it wrote since last
    // asked, never waiting; whether it runs, which it does until it has
    // exited and all it wrote is read; its input; a signal to its group.
    ("process-start", "(poly ((r region)) (subr (maxeff (io process-control) (read r)) ((listof string r) string) (sumof (started int) (failed io-error))))"),
    ("process-output", "(subr (io process-control) (int) string)"),
    ("process-status", "(subr (io process-control) (int) (sumof (running unit) (exited int) (signalled int) (unknown unit)))"),
    ("process-write", "(subr (io process) (int string) (sumof (done unit) (failed io-error)))"),
    ("process-close-input", "(subr (io process-control) (int) unit)"),
    ("process-signal", "(subr (io process-control) (int int) unit)"),
    // Heist's (`FIXPT-CHANGES.md` F6): how a process ended, waiting until it
    // has; a `pselect` arm `((process-exit p) how …)` waits for that and its
    // output all taken, one `((process-output p) text …)` for its output.
    ("process-exit", "(subr (io process) (int) (sumof (exited int) (signalled int) (unknown unit)))"),
    // The first process with news: output to take, or an end not yet seen
    // (`process-status` or `process-exit`); -1 if none. An arm
    // `((process-news) p …)` waits for one, whichever.
    ("process-news", "(subr (io process-control) () int)"),
    // Heist's (`FIXPT-CHANGES.md` F5): files, as SRFI 170 names them. What
    // a path is, a symbolic link not followed: its kind, its size in bytes,
    // when last modified (seconds since the epoch), its permission bits;
    // and a link's target.
    ("file-info", "(subr (io fs-read) (string) (sumof (info (productof (kind (sumof (file unit) (directory unit) (symlink unit) (other unit))) (size int) (modified int) (mode int))) (failed io-error)))"),
    ("read-symlink", "(subr (io fs-read) (string) (sumof (target string) (failed io-error)))"),
    ("get-environment-variable", "(subr (io env-read) (string) (sumof (value string) (unset unit) (not-text unit)))"),
    ("write-file", "(poly ((r region)) (subr (maxeff (io fs-write) (read r)) (string (bytesof r)) (sumof (done unit) (failed io-error))))"),
    ("write-file-unflushed", "(poly ((r region)) (subr (maxeff (io fs-write) (read r)) (string (bytesof r)) (sumof (done unit) (failed io-error))))"),
    // The heap dumped, and the procedure a resumed run starts by calling
    // (`fixpt resume`, `TODO.md` §189). It is not called here, so its
    // effect is none of this one's.
    // A type's rep, in its binary form, from the nodes the checker written
    // in FX-26 makes of it (`check-reps.fx`; `docs/research/heap-types.md`).
    (
        "rep-nodes",
        concat!(
            "(poly ((s region)) (subr (read s) ((bytevectorof s) (listof string acyclic)) (productof (1 (listof (productof (1 int) ",
            "(2 symbol) (3 bool) (4 (listof symbol acyclic)) (5 (listof (sumof (node int) (bound (productof (1 int) (2 int))) ",
            "(hole int) (const (productof (1 string) (2 int) (3 string))) (sym symbol) (int int) (flag bool)) acyclic))) ",
            "acyclic)) (2 (listof symbol acyclic)))))",
        ),
    ),
    (
        "rep-of-nodes",
        concat!(
            "(poly ((r region)) (subr (alloc r) ((listof (productof (1 int) (2 symbol) (3 bool) (4 (listof symbol acyclic)) ",
            "(5 (listof (sumof (node int) (bound (productof (1 int) (2 int))) (hole int) ",
            "(const (productof (1 string) (2 int) (3 string))) (sym symbol) (int int) (flag bool)) acyclic))) acyclic) ",
            "(listof symbol acyclic) int) (bytevectorof r)))",
        ),
    ),
    // A rep, as compiled code holds it: a `stage`'s (`k-staged-rep`).
    ("rep-cell", "(poly ((r region)) (subr (read r) ((bytevectorof r)) wcell))"),
    ("dump-heap!", "(poly ((e effect)) (subr (io fs-write) (string (subr e () int)) (sumof (done unit) (failed io-error))))"),
    // Bytevectors (`TODO.md` §84): made, read and written at a region, as
    // arrays are; R7RS's names. `bytevector-copy` takes a start and an end,
    // `bytevector-copy!` R7RS's `to at from start end`.
    ("make-bytevector", "(poly ((r region)) (subr (alloc r) (int u8) (bytevectorof r)))"),
    // One that never moves while it lives (`TODO.md` §336): for a buffer
    // something outside the heap holds by its address.
    ("make-pinned-bytevector", "(poly ((r region)) (subr (alloc r) (int u8) (bytevectorof r)))"),
    // Multi-byte integers in bytes (`TODO.md` §337, 1): R6RS's, the
    // endianness the symbol `little` or `big`.
    ("bytevector-u16-ref", "(poly ((r region)) (subr (read r) ((bytevectorof r) int symbol) int))"),
    ("bytevector-s16-ref", "(poly ((r region)) (subr (read r) ((bytevectorof r) int symbol) int))"),
    ("bytevector-u32-ref", "(poly ((r region)) (subr (read r) ((bytevectorof r) int symbol) int))"),
    ("bytevector-s32-ref", "(poly ((r region)) (subr (read r) ((bytevectorof r) int symbol) int))"),
    ("bytevector-u64-ref", "(poly ((r region)) (subr (read r) ((bytevectorof r) int symbol) int))"),
    ("bytevector-s64-ref", "(poly ((r region)) (subr (read r) ((bytevectorof r) int symbol) int))"),
    ("bytevector-u16-set!", "(poly ((r region)) (subr (write r) ((bytevectorof r) int int symbol) unit))"),
    ("bytevector-s16-set!", "(poly ((r region)) (subr (write r) ((bytevectorof r) int int symbol) unit))"),
    ("bytevector-u32-set!", "(poly ((r region)) (subr (write r) ((bytevectorof r) int int symbol) unit))"),
    ("bytevector-s32-set!", "(poly ((r region)) (subr (write r) ((bytevectorof r) int int symbol) unit))"),
    ("bytevector-u64-set!", "(poly ((r region)) (subr (write r) ((bytevectorof r) int int symbol) unit))"),
    ("bytevector-s64-set!", "(poly ((r region)) (subr (write r) ((bytevectorof r) int int symbol) unit))"),
    ("bytes-u16-ref", "(poly ((r region)) (subr (read r) ((bytesof r) int symbol) int))"),
    ("bytes-s16-ref", "(poly ((r region)) (subr (read r) ((bytesof r) int symbol) int))"),
    ("bytes-u32-ref", "(poly ((r region)) (subr (read r) ((bytesof r) int symbol) int))"),
    ("bytes-s32-ref", "(poly ((r region)) (subr (read r) ((bytesof r) int symbol) int))"),
    ("bytes-u64-ref", "(poly ((r region)) (subr (read r) ((bytesof r) int symbol) int))"),
    ("bytes-s64-ref", "(poly ((r region)) (subr (read r) ((bytesof r) int symbol) int))"),
    ("bytevector-length", "(poly ((r region)) (subr pure ((bytevectorof r)) nat))"),
    ("bytevector-u8-ref", "(poly ((r region)) (subr (read r) ((bytevectorof r) int) u8))"),
    ("bytevector-u8-set!", "(poly ((r region)) (subr (write r) ((bytevectorof r) int u8) unit))"),
    ("bytevector-copy", "(poly ((r1 region) (r2 region)) (subr (maxeff (read r1) (alloc r2)) ((bytesof r1) int int) (bytevectorof r2)))"),
    ("bytevector-copy!", "(poly ((r1 region) (r2 region)) (subr (maxeff (read r1) (write r2)) ((bytevectorof r2) int (bytesof r1) int int) unit))"),
    ("bytevector=?", "(poly ((r1 region) (r2 region)) (subr (maxeff (read r1) (read r2)) ((bytevectorof r1) (bytevectorof r2)) bool))"),
    // UTF-8 text, `utf8` (`TODO.md` §306): frozen, indexed by byte offset,
    // a character read where one starts (an error elsewhere), the offset
    // after it the next; a piece between two such offsets. A `string`'s
    // text as a `utf8`, and back, a copy each; bytes as UTF-8, validated
    // (not UTF-8: the offset they are valid up to), and a `utf8`'s bytes.
    ("utf8?", "(poly ((t type)) (subr pure (t) (bool (then (shape 0 utf8)) (else (not (shape 0 utf8))))))"),
    ("unit?", "(poly ((t type)) (subr pure (t) (bool (then (shape 0 unit)) (else (not (shape 0 unit))))))"),
    ("utf8-length", "(subr pure (utf8) nat)"),
    ("utf8-byte-length", "(subr pure (utf8) nat)"),
    ("utf8-ref", "(subr pure (utf8 int) char)"),
    ("utf8-next", "(subr pure (utf8 int) nat)"),
    ("utf8-substring", "(subr pure (utf8 int int) utf8)"),
    // A view of the piece, nothing copied (`TODO.md` §310).
    ("utf8-slice", "(subr pure (utf8 int int) utf8)"),
    // Views into bytes and into a string (`TODO.md` §310): a whole buffer
    // or a slice of one, read only, at its region; a slice of a piece,
    // nothing copied; a whole buffer copied of one.
    ("bytes-length", "(poly ((r region)) (subr pure ((bytesof r)) nat))"),
    ("bytes-u8-ref", "(poly ((r region)) (subr (read r) ((bytesof r) int) u8))"),
    ("bytes-slice", "(poly ((r region)) (subr pure ((bytesof r) int int) (bytesof r)))"),
    ("bytes=?", "(poly ((r1 region) (r2 region)) (subr (maxeff (read r1) (read r2)) ((bytesof r1) (bytesof r2)) bool))"),
    ("bytes->bytevector", "(poly ((r1 region) (r2 region)) (subr (maxeff (read r1) (alloc r2)) ((bytesof r1)) (bytevectorof r2)))"),
    ("str-length", "(poly ((r region)) (subr pure ((strof r)) nat))"),
    ("str-ref", "(poly ((r region)) (subr (read r) ((strof r) int) char))"),
    ("str-slice", "(poly ((r region)) (subr pure ((strof r) int int) (strof r)))"),
    ("str=?", "(poly ((r1 region) (r2 region)) (subr (maxeff (read r1) (read r2)) ((strof r1) (strof r2)) bool))"),
    ("str<?", "(poly ((r1 region) (r2 region)) (subr (maxeff (read r1) (read r2)) ((strof r1) (strof r2)) bool))"),
    ("str->string", "(poly ((r region)) (subr (read r) ((strof r)) string))"),
    // A `utf8` viewing frozen bytes, validated, nothing copied: of `bytes`
    // alone, frozen into the heap, since a `utf8` has no region.
    ("bytes-as-utf8", "(subr pure (bytes) (sumof (text utf8) (bad int)))"),
    ("utf8=?", "(subr pure (utf8 utf8) bool)"),
    ("string->utf8", "(poly ((s region)) (subr (read s) ((strof s)) utf8))"),
    ("utf8->string", "(subr pure (utf8) string)"),
    ("bytes->utf8", "(poly ((r region)) (subr (read r) ((bytesof r)) (sumof (text utf8) (bad int))))"),
    ("utf8->bytes", "(poly ((r region)) (subr (alloc r) (utf8) (bytevectorof r)))"),
    ("i8+", "(subr pure (i8 i8) i8)"),
    ("i8-", "(subr pure (i8 i8) i8)"),
    ("i8*", "(subr pure (i8 i8) i8)"),
    ("i8-quotient", "(subr pure (i8 i8) i8)"),
    ("i8-remainder", "(subr pure (i8 i8) i8)"),
    ("i8-and", "(subr pure (i8 i8) i8)"),
    ("i8-or", "(subr pure (i8 i8) i8)"),
    ("i8-xor", "(subr pure (i8 i8) i8)"),
    ("i8<", "(subr pure (i8 i8) (bool (then (< 0 1)) (else (<= 1 0))))"),
    ("i8<=", "(subr pure (i8 i8) (bool (then (<= 0 1)) (else (< 1 0))))"),
    ("i8>", "(subr pure (i8 i8) (bool (then (< 1 0)) (else (<= 0 1))))"),
    ("i8>=", "(subr pure (i8 i8) (bool (then (<= 1 0)) (else (< 0 1))))"),
    ("i8=", "(subr pure (i8 i8) (bool (then (= 0 1)) (else (not (= 0 1)))))"),
    ("i8-shl", "(subr pure (i8 int) i8)"),
    ("i8-shr", "(subr pure (i8 int) i8)"),
    ("i8-not", "(subr pure (i8) i8)"),
    ("int->i8", "(subr pure (int) i8)"),
    ("i8->int", "(subr pure (i8) int)"),
    ("u8+", "(subr pure (u8 u8) u8)"),
    ("u8-", "(subr pure (u8 u8) u8)"),
    ("u8*", "(subr pure (u8 u8) u8)"),
    ("u8-quotient", "(subr pure (u8 u8) u8)"),
    ("u8-remainder", "(subr pure (u8 u8) u8)"),
    ("u8-and", "(subr pure (u8 u8) u8)"),
    ("u8-or", "(subr pure (u8 u8) u8)"),
    ("u8-xor", "(subr pure (u8 u8) u8)"),
    ("u8<", "(subr pure (u8 u8) (bool (then (< 0 1)) (else (<= 1 0))))"),
    ("u8<=", "(subr pure (u8 u8) (bool (then (<= 0 1)) (else (< 1 0))))"),
    ("u8>", "(subr pure (u8 u8) (bool (then (< 1 0)) (else (<= 0 1))))"),
    ("u8>=", "(subr pure (u8 u8) (bool (then (<= 1 0)) (else (< 0 1))))"),
    ("u8=", "(subr pure (u8 u8) (bool (then (= 0 1)) (else (not (= 0 1)))))"),
    ("u8-shl", "(subr pure (u8 int) u8)"),
    ("u8-shr", "(subr pure (u8 int) u8)"),
    ("u8-not", "(subr pure (u8) u8)"),
    ("int->u8", "(subr pure (int) u8)"),
    ("u8->int", "(subr pure (u8) int)"),
    ("i32+", "(subr pure (i32 i32) i32)"),
    ("i32-", "(subr pure (i32 i32) i32)"),
    ("i32*", "(subr pure (i32 i32) i32)"),
    ("i32-quotient", "(subr pure (i32 i32) i32)"),
    ("i32-remainder", "(subr pure (i32 i32) i32)"),
    ("i32-and", "(subr pure (i32 i32) i32)"),
    ("i32-or", "(subr pure (i32 i32) i32)"),
    ("i32-xor", "(subr pure (i32 i32) i32)"),
    ("i32<", "(subr pure (i32 i32) (bool (then (< 0 1)) (else (<= 1 0))))"),
    ("i32<=", "(subr pure (i32 i32) (bool (then (<= 0 1)) (else (< 1 0))))"),
    ("i32>", "(subr pure (i32 i32) (bool (then (< 1 0)) (else (<= 0 1))))"),
    ("i32>=", "(subr pure (i32 i32) (bool (then (<= 1 0)) (else (< 0 1))))"),
    ("i32=", "(subr pure (i32 i32) (bool (then (= 0 1)) (else (not (= 0 1)))))"),
    ("i32-shl", "(subr pure (i32 int) i32)"),
    ("i32-shr", "(subr pure (i32 int) i32)"),
    ("i32-not", "(subr pure (i32) i32)"),
    ("int->i32", "(subr pure (int) i32)"),
    ("i32->int", "(subr pure (i32) int)"),
    ("u32+", "(subr pure (u32 u32) u32)"),
    ("u32-", "(subr pure (u32 u32) u32)"),
    ("u32*", "(subr pure (u32 u32) u32)"),
    ("u32-quotient", "(subr pure (u32 u32) u32)"),
    ("u32-remainder", "(subr pure (u32 u32) u32)"),
    ("u32-and", "(subr pure (u32 u32) u32)"),
    ("u32-or", "(subr pure (u32 u32) u32)"),
    ("u32-xor", "(subr pure (u32 u32) u32)"),
    ("u32<", "(subr pure (u32 u32) (bool (then (< 0 1)) (else (<= 1 0))))"),
    ("u32<=", "(subr pure (u32 u32) (bool (then (<= 0 1)) (else (< 1 0))))"),
    ("u32>", "(subr pure (u32 u32) (bool (then (< 1 0)) (else (<= 0 1))))"),
    ("u32>=", "(subr pure (u32 u32) (bool (then (<= 1 0)) (else (< 0 1))))"),
    ("u32=", "(subr pure (u32 u32) (bool (then (= 0 1)) (else (not (= 0 1)))))"),
    ("u32-shl", "(subr pure (u32 int) u32)"),
    ("u32-shr", "(subr pure (u32 int) u32)"),
    ("u32-not", "(subr pure (u32) u32)"),
    ("int->u32", "(subr pure (int) u32)"),
    ("u32->int", "(subr pure (u32) int)"),
    ("i64+", "(subr pure (i64 i64) i64)"),
    ("i64-", "(subr pure (i64 i64) i64)"),
    ("i64*", "(subr pure (i64 i64) i64)"),
    ("i64-quotient", "(subr pure (i64 i64) i64)"),
    ("i64-remainder", "(subr pure (i64 i64) i64)"),
    ("i64-and", "(subr pure (i64 i64) i64)"),
    ("i64-or", "(subr pure (i64 i64) i64)"),
    ("i64-xor", "(subr pure (i64 i64) i64)"),
    ("i64<", "(subr pure (i64 i64) (bool (then (< 0 1)) (else (<= 1 0))))"),
    ("i64<=", "(subr pure (i64 i64) (bool (then (<= 0 1)) (else (< 1 0))))"),
    ("i64>", "(subr pure (i64 i64) (bool (then (< 1 0)) (else (<= 0 1))))"),
    ("i64>=", "(subr pure (i64 i64) (bool (then (<= 1 0)) (else (< 0 1))))"),
    ("i64=", "(subr pure (i64 i64) (bool (then (= 0 1)) (else (not (= 0 1)))))"),
    ("i64-shl", "(subr pure (i64 int) i64)"),
    ("i64-shr", "(subr pure (i64 int) i64)"),
    ("i64-not", "(subr pure (i64) i64)"),
    ("int->i64", "(subr pure (int) i64)"),
    ("i64->int", "(subr pure (i64) int)"),
    ("u64+", "(subr pure (u64 u64) u64)"),
    ("u64-", "(subr pure (u64 u64) u64)"),
    ("u64*", "(subr pure (u64 u64) u64)"),
    ("u64-quotient", "(subr pure (u64 u64) u64)"),
    ("u64-remainder", "(subr pure (u64 u64) u64)"),
    ("u64-and", "(subr pure (u64 u64) u64)"),
    ("u64-or", "(subr pure (u64 u64) u64)"),
    ("u64-xor", "(subr pure (u64 u64) u64)"),
    ("u64<", "(subr pure (u64 u64) (bool (then (< 0 1)) (else (<= 1 0))))"),
    ("u64<=", "(subr pure (u64 u64) (bool (then (<= 0 1)) (else (< 1 0))))"),
    ("u64>", "(subr pure (u64 u64) (bool (then (< 1 0)) (else (<= 0 1))))"),
    ("u64>=", "(subr pure (u64 u64) (bool (then (<= 1 0)) (else (< 0 1))))"),
    ("u64=", "(subr pure (u64 u64) (bool (then (= 0 1)) (else (not (= 0 1)))))"),
    ("u64-shl", "(subr pure (u64 int) u64)"),
    ("u64-shr", "(subr pure (u64 int) u64)"),
    ("u64-not", "(subr pure (u64) u64)"),
    ("int->u64", "(subr pure (int) u64)"),
    ("u64->int", "(subr pure (u64) int)"),
    // Variadic procedures (`vsubr`, `vlambda`): FX-87's.
    // `(list x …)`: a fresh list of its arguments, at any region, as a
    // `cons` chain may be; a `vsubr` as a value.
    ("list", "(poly ((t type) (r region)) (vsubr (alloc r) t (listof t r)))"),
    ("§vlambda", "(poly ((e effect) (t type) (r type)) (subr pure ((subr e ((listof t acyclic)) r)) (vsubr e t r)))"),
    ("apply", "(poly ((e effect) (t type) (r type) (g region)) (subr (maxeff e (read g)) ((vsubr e t r) (listof t g)) r))"),
    ("string-compare", "(subr pure (string string) int)"),
    ("string-search", "(subr pure (string string int) int)"),
    ("symbol-compare", "(subr pure (symbol symbol) int)"),
    ("string-ci=?", "(subr pure (string string) bool)"),
    ("string-downcase", "(subr pure (string) string)"),
    ("char->string", "(subr pure (char) string)"),
    ("list->string", "(poly ((r region)) (subr (read r) ((listof char r)) string))"),
    ("string->list", "(poly ((r region) (s region)) (subr (maxeff (read s) (alloc r)) ((stringof s)) (listof char r)))"),
    // What the benchmark ports wrote for themselves (PLAN.md Q11).
    ("remainder", "(subr pure (int int) int)"),
    // Bits of an `int`, two's complement, a bignum's too (SRFI 151's
    // names): `arithmetic-shift` left by a positive count, right (floor)
    // by a negative one.
    ("bitwise-and", "(subr pure (int int) int)"),
    ("bitwise-ior", "(subr pure (int int) int)"),
    ("bitwise-xor", "(subr pure (int int) int)"),
    ("bitwise-not", "(subr pure (int) int)"),
    ("arithmetic-shift", "(subr pure (int int) int)"),
    ("zero?", "(subr pure (int) (bool (then (= 0 (lit 0))) (else (not (= 0 (lit 0))))))"),
    ("max", "(subr pure (int int) int)"),
    ("min", "(subr pure (int int) int)"),
    ("bool=?", "(subr pure (bool bool) bool)"),
    ("char<?", "(subr pure (char char) bool)"),
    ("char<=?", "(subr pure (char char) bool)"),
    ("char>?", "(subr pure (char char) bool)"),
    ("char>=?", "(subr pure (char char) bool)"),
    ("char-upcase", "(subr pure (char) char)"),
    ("string<?", "(subr pure (string string) bool)"),
    ("string<=?", "(subr pure (string string) bool)"),
    ("string>?", "(subr pure (string string) bool)"),
    ("string>=?", "(subr pure (string string) bool)"),
    // The run fails, saying why; it returns to no one.
    ("error", "(subr pure (string) void)"),
    // What a program says holds, and what a harness takes only where it
    // holds (`docs/research/specs-and-counterexamples.md` §4): each fails
    // where its argument is false, so that the code after runs only where
    // it is true. Proved where it is said: an `assert`'s argument a VC, by
    // its `requires`; an `assume`'s assumed after, by its `ensures`.
    ("assert", "(subr pure ((p : bool)) unit (requires p))"),
    ("assume", "(subr pure ((p : bool)) unit (ensures r p))"),
    ("append", "(poly ((r region)) (poly ((t type)) (vsubr (maxeff (read r) (alloc r)) (listof t r) (listof t r))))"),
    // A list's length at any region; a cycle is an error.
    ("list-length", "(poly ((r region)) (poly ((t type)) (subr (read r) ((listof t r)) nat)))"),
    ("array->list", "(poly ((r1 region) (r2 region)) (poly ((t type)) (subr (maxeff (read r1) (alloc r2)) ((arrayof t r1)) (listof t r2))))"),
    ("list->array", "(poly ((r1 region) (r2 region)) (poly ((t type)) (subr (maxeff (read r1) (alloc r2)) ((listof t r1)) (arrayof t r2))))"),
    ("reverse", "(poly ((r1 region) (r2 region)) (poly ((t type)) (subr (maxeff (read r1) (alloc r2)) ((listof t r1)) (listof t r2))))"),
    ("parse-number", "(poly ((r region)) (subr (alloc r) (string int) (listof datum r)))"),
    ("parse-nat", "(subr pure (string int) int)"),
    ("datum-list", "(poly ((r region)) (subr (read r) ((listof datum r)) datum))"),
    ("datum-dotted", "(poly ((r region)) (subr (read r) ((listof datum r) datum) datum))"),
    ("datum-list->vector", "(subr pure (datum) datum)"),
    // A vector datum's items, a list datum: `datum-list->vector`'s inverse.
    ("datum-vector->list", "(subr pure (datum) datum)"),
    ("datum-list->bytevector", "(subr pure (datum) datum)"),
    ("datum-byte?", "(subr pure (datum) bool)"),
    // A bytevector datum's length and bytes (`readings.fx`), from before a
    // `bytevector` was `(bytevectorof const)`, which `bytevector-length`
    // and `bytevector-u8-ref` read now too (`TODO.md` §310).
    ("datum-bytevector-length", "(subr pure (datum) int)"),
    ("datum-bytevector-ref", "(subr pure (datum int) int)"),
    // Whether a datum is a rational number, an integer, a finite float or a
    // ratio; and its numerator and denominator, in lowest terms.
    ("datum-rational?", "(subr pure (datum) bool)"),
    ("datum-numerator", "(subr pure (datum) int)"),
    ("datum-denominator", "(subr pure (datum) int)"),
    ("datum-proper-list?", "(subr pure (datum) bool)"),
    // `(acyclic e (x body) else)` is these two: whether data has no cycle,
    // and, of a variable just found to have none, its value at `finite`
    // where it was `const` (`docs/research/confirmation.md`, CF0).
    // Each walks data at a place, so reads it: pure at the heap, where
    // reading frozen data is, and naming the place otherwise (F13).
    ("acyclic?", "(poly ((p place) (t data p)) (subr (read (const p)) (t) (bool (then (acyclic 0)) (else))))"),
    ("certify-acyclic", "(poly ((p place) (t data p)) (subr pure (t) t))"),
    // `(confirm-nat e (n body) else)` is these two: whether an integer is no
    // less than 0, and, where `nat?` has just said so of a variable, its
    // value as a `nat`.
    ("nat?", "(subr pure (int) (bool (then (nat 0)) (else)))"),
    ("certify-nat", "(subr pure (int) nat)"),
    // `(confirm-length e n (x body) else)` is these two: whether a frozen
    // list is proper and has `n` elements; and, of a variable just found
    // so, its value as a `(nlist T n)` (`docs/research/sizes.md`).
    ("length-is?", "(poly ((p place) (l data p)) (subr (read (const p)) (l int) (bool (then (length 0 1)) (else))))"),
    ("certify-length", "(poly ((p place) (l data p)) (subr pure (l int) l))"),
    // Whether a datum is a fixnum: an `int`, so it narrows to one.
    ("datum-int?", "(subr pure (datum) (bool (then (shape 0 int)) (else)))"),
    ("int->string", "(subr pure (int) string)"),
    ("string->symbol", "(subr pure (string) symbol)"),
    // The front end's own (`TODO.md` §366), names no program's text can
    // write: a symbol of a text as it is held, the front end's own name if
    // it starts with `§`, and a symbol's text as it is held (a program's
    // name starting with `§` or `¤` behind `¤`; `fixpt_read::ordinary_text`).
    ("§string->symbol", "(subr pure (string) symbol)"),
    ("§symbol->string", "(subr pure (symbol) string)"),
    // A symbol equal to itself alone, its name `prefix` then the seed's
    // (`TODO.md` §292): its own effect, so no compiler makes two of one
    // call, or one of two.
    ("gensym", "(subr gensym (string symbol) symbol)"),
    // Whether a symbol is one `gensym` made: pure, as which it is never
    // changes (the user's, 2026-12-04).
    ("gensym?", "(subr pure (symbol) bool)"),
    ("symbol->string", "(subr pure (symbol) string)"),
    ("symbol=?", "(subr pure (symbol symbol) bool)"),
    // Keywords, `#:name` (`docs/fx26.md`, "Keywords"): the keyword of a
    // symbol's name, which `#:name` is of `'name`; a keyword's name.
    ("symbol->keyword", "(subr pure (symbol) keyword)"),
    ("keyword->symbol", "(subr pure (keyword) symbol)"),
    // A hash of a string's characters: the same string, the same hash.
    ("string-hash", "(subr pure (string) int)"),
    // A symbol's hash, kept with it when it was interned.
    ("symbol-name-hash", "(subr pure (symbol) int)"),
    // Arrays: bloblets whose fields are all one type, read by index.
    ("make-array", "(poly ((r region)) (poly ((t type)) (subr (alloc r) (int t) (arrayof t r))))"),
    ("array-ref", "(poly ((r region)) (poly ((t type)) (subr (read r) ((arrayof t r) int) t)))"),
    ("array-set!", "(poly ((r region)) (poly ((t type)) (subr (write r) ((arrayof t r) int t) unit)))"),
    // Its length, a `(nat n)` of an array's `n` (`TODO.md` §77, N5c).
    ("array-length", "(poly ((r region)) (poly ((t type) (n size)) (subr pure ((narrayof t n r)) (nat n))))"),
    // I-cells: written once, read after (docs/research/recursion-and-initialization.md).
    // A read waits for the write, so it is ordered after writes to the
    // region (`await`), but not after other reads.
    // An I-cell holds only what may cross into a process, whether or not
    // it ever does (kayak's docs/requests/fixpt-icell-sendable.md, the
    // user's, 2026-12-02): so no cell need be shared but of what is.
    ("make-icell", "(poly ((r region)) (poly ((t sendable)) (subr (alloc r) () (icell t r))))"),
    // A cell of anything, which never crosses: the scheduler's own (`par`,
    // `race`, `attempt`) and the evaluator's. Built in only.
    ("%processes:make-local-icell", "(poly ((r region)) (poly ((t type)) (subr (alloc r) () (icell t r))))"),
    // Every I-cell write of the task's seen by every task (`docs/fx26.md`,
    // "When a write is seen: `flush`"): its own effect, so no compiler
    // drops a call of it, or moves it before a write.
    ("flush", "(subr flush () unit)"),
    ("icell-put!", "(poly ((r region)) (poly ((t type)) (subr (init r) ((icell t r) t) unit)))"),
    ("icell-get", "(poly ((r region)) (poly ((t type)) (subr (await r) ((icell t r)) t)))"),
    // Identity (PLAN.md Q5, `docs/fx26.md`, "Identity"): whether two values
    // are the same object. Exact on mutable objects, which no compiler
    // copies or merges; on immutable data and procedures, which compilers
    // may share, copy or rebuild, `#t` means the two are equal and `#f`
    // says nothing (OCaml's `==`, R6RS's `eqv?` on procedures).
    // Identical values are equal; equal ones (two bignums) may not be
    // identical, so the else branch proves nothing.
    ("eq?", "(poly ((t type)) (subr pure (t t) (bool (then (= 0 1)) (else))))"),
    // `(identity-of T)` (`TODO.md` §317, §324) is no operation: a value
    // made of `T` where it is checked (`materialize.rs`, §360), an
    // `(identity T)`, which nothing else makes; and if a part of `T` is
    // compared by identity, making it writes that part's region, so that
    // no witness compares frozen data by identity, whose answers would
    // depend on what the compilers shared: the one place that is guarded,
    // so that a mapping's operations need not be.
    // `(place-of @c)`, read as `((proj §place-of @c))` (Kayak's,
    // 2026-12-08): a place's value, the heap's at run time, which may stand
    // for any place, since what is allocated in the heap never ends. The
    // parser gives it only a constant.
    ("§place-of", "(poly ((p place)) (subr pure () (place p)))"),
    // A blobref's bloblet and offset: standard procedures, once forms
    // (`TODO.md` §341, 3).
    // What `fx26:prelude.fx`'s members are, as their standard names see
    // them (`check::MODULE_BINDINGS`).
    (
        "%prelude:mapping-update!",
        "(poly ((r region)) (poly ((k type) (v type)) (poly ((e effect)) (subr (maxeff (read r) (write r) (alloc r) e) ((mapping k v r) k (subr e (v) v) v) unit))))",
    ),
    (
        "%prelude:session-commit!",
        "(poly ((m type) (r region) (e effect)) (subr (maxeff e (read r) (write r)) ((sessionof m r) (pending e r) session-decision) (sumof (defined string) (failed stage-failure))))",
    ),
    ("blobref-owner", "(poly ((b type) (f flat)) (subr pure ((blobref b f)) b))"),
    ("blobref-offset", "(poly ((b type) (f flat)) (subr pure ((blobref b f)) int))"),
    // `(data->bytes T x)` and `(bytes->data T b)` (`TODO.md` §337, 3), read
    // as `((proj %data->bytes T) d x)`, `d` a `(datarep T)` made where the
    // form is checked (`materialize.rs`, §360), which nothing else makes.
    // Frozen data, so pure: no part of `T` is mutable. `bad`, the offset of
    // the first byte found wrong.
    ("%data->bytes", "(poly ((t type)) (subr pure ((datarep t) t) (sumof (data bytes) (cyclic unit) (gensym unit))))"),
    ("%bytes->data", "(poly ((t type)) (poly ((r region)) (subr (read r) ((datarep t) (bytesof r)) (sumof (data t) (bad int)))))"),
    // A mapping whose table lives in a file (`TODO.md` §337, 5): `(mapping->file
    // K V m path)` and `(mmap-mapping-file K V path)`, read as `((proj
    // %mapping->file K V) d m path)`, `d` a `(datarep (pairof K V const))`
    // made where the form is checked, the pair of `K`'s and `V`'s data
    // descriptions (`keys.rs`). The mapping mapped is at `const`,
    // which nothing writes; `bad`, the offset of its header's byte found wrong.
    ("%mapping->file", "(poly ((k type) (v type)) (poly ((r region)) (subr (maxeff (io fs-write) (read r)) ((datarep (pairof k v const)) (mapping k v r) string) (sumof (done unit) (cyclic unit) (gensym unit) (failed io-error)))))"),
    ("%mmap-mapping-file", "(poly ((k type) (v type)) (subr (io fs-read) ((datarep (pairof k v const)) string) (sumof (data (mapping k v const)) (bad int) (full unit) (failed io-error))))"),
    // A mapping's store (the user's, 2026-12-07): a directory of layers,
    // `(mmap-mapping-store K V dir)` one mapping, `(mapping-store-add! K V
    // dir changes removed)` a layer added, `(mapping-store-merge! K V dir)`
    // all made one; read as the two above are. `bad`, the offset of the
    // field found wrong, in the manifest or a layer's header.
    ("%mmap-mapping-store", "(poly ((k type) (v type)) (subr (io fs-read) ((datarep (pairof k v const)) string) (sumof (data (mapping k v const)) (bad int) (full unit) (failed io-error))))"),
    (
        "%mapping-store-add!",
        concat!(
            "(poly ((k type) (v type)) (poly ((r region) (s region)) (subr (maxeff (io fs-read) (io fs-write) (read r) (read s)) ",
            "((datarep (pairof k v const)) string (mapping k v r) (listof k s)) (sumof (done unit) (cyclic unit) (gensym unit) (bad int) (failed io-error)))))"
        ),
    ),
    ("%mapping-store-merge!", "(poly ((k type) (v type)) (subr (maxeff (io fs-read) (io fs-write)) ((datarep (pairof k v const)) string) (sumof (done unit) (bad int) (failed io-error))))"),
    // Its transactions, optimistic (the user's, 2026-12-07): `(mapping-store-
    // commit! K V snapshot changes removed)`, a layer committed against the
    // snapshot an opening gave, `conflict` if the store moved since,
    // `unstored` if it is no store's; and a mapping's file's bytes published
    // on a store as made against a version, added or as a merge, checked
    // whole first: how the evaluator written in FX-26 writes a store.
    (
        "%mapping-store-commit!",
        concat!(
            "(poly ((k type) (v type)) (poly ((q region) (r region) (s region)) (subr (maxeff (io fs-read) (io fs-write) (read q) (read r) (read s)) ",
            "((datarep (pairof k v const)) (mapping k v q) (mapping k v r) (listof k s)) (sumof (done unit) (conflict unit) (cyclic unit) (gensym unit) (bad int) (unstored unit) (failed io-error)))))"
        ),
    ),
    ("%mapping-store-publish!", "(poly ((r region)) (subr (maxeff (io fs-read) (io fs-write) (read r)) (string (bytesof r) int bool) (sumof (done unit) (conflict unit) (bad int) (failed io-error))))"),
    // Two data at any regions, cyclic or not, the same tree (`TODO.md`
    // §321; `fixpt_runtime::equal::datum_equal`).
    ("equal?", "(poly ((r region) (s region)) (subr (maxeff (read r) (read s)) ((datumof r) (datumof s)) bool))"),
    // Two values one key as a table by `(identity-of T)` has them (`TODO.md`
    // §322): an atom by value, frozen data by structure, a mutable object
    // by identity. Pure: what is compared by identity is mutable, whose
    // identity never changes, and the rest is frozen.
    ("eqv-by?", "(poly ((k type)) (subr pure ((identity k) k k) bool))"),
    // `(eqv? a b)`, read as `(%eqv? w a b)`: the same, `w` the identity of
    // the type the call is instantiated at, made where the call tells it
    // (`materialize.rs`, §360), which runs as that description says
    // (`cellular::run_as`).
    ("%eqv?", "(poly ((k type)) (subr pure ((identity k) k k) bool))"),
    // Mappings (`TODO.md` §324): keys `k` compared as the witness says,
    // values `v`, the mapping at `r`. A lookup reads `r` alone: a mapping
    // whose keys' hashes hold an address relinks its entries after a
    // collection, at the first operation after, which changes no answer,
    // and no two operations run on one heap at once (each primitive is
    // given the heap `&mut`, and each process has its own).
    ("make-mapping", "(poly ((r region)) (poly ((k type) (v type)) (subr (alloc r) ((identity k)) (mapping k v r))))"),
    ("mapping-ref", "(poly ((r region)) (poly ((k type) (v type)) (subr (read r) ((mapping k v r) k v) v)))"),
    ("mapping-has?", "(poly ((r region)) (poly ((k type) (v type)) (subr (read r) ((mapping k v r) k) bool)))"),
    ("mapping-count", "(poly ((r region)) (poly ((k type) (v type)) (subr (read r) ((mapping k v r)) int)))"),
    ("mapping-set!", "(poly ((r region)) (poly ((k type) (v type)) (subr (maxeff (write r) (alloc r)) ((mapping k v r) k v) unit)))"),
    ("mapping-delete!", "(poly ((r region)) (poly ((k type) (v type)) (subr (write r) ((mapping k v r) k) unit)))"),
    // `key`'s value, or none (`TODO.md` §324): a sum, frozen, so making it
    // is pure; a `tagcase` on the call reads the entry in its place, and
    // allocates nothing (`lower.rs`, the compilers' `tagcase`).
    ("mapping-lookup", "(poly ((r region)) (poly ((k type) (v type)) (subr (read r) ((mapping k v r) k) (sumof (some v) (none unit)))))"),
    ("mapping-clear!", "(poly ((r region)) (poly ((k type) (v type)) (subr (write r) ((mapping k v r)) unit)))"),
    // What `(mapping-update! m k f d)` is made of (`TODO.md` §324), a form
    // both parsers read as `(let ((%mapping m) (%key k) (%update f)
    // (%default d)) (let ((%entry (%mapping-entry %mapping %key)))
    // (%mapping-entry-set! %mapping %entry %key (%update
    // (%mapping-entry-value %entry %default)))))`: the key's entry, or none,
    // found once; its value, or the default; and the new value written to
    // the entry if it is still the mapping's (found in its chain by its hash
    // kept, compared by identity), else set as a new key's. So whatever the
    // procedure does to the mapping, the key ends with its value; and
    // whatever a program does with these, a mapping's entries stay its own.
    ("%mapping-entry", "(poly ((r region)) (poly ((k type) (v type)) (subr (read r) ((mapping k v r) k) (mapping-entry k v r))))"),
    ("%mapping-entry-value", "(poly ((r region)) (poly ((k type) (v type)) (subr (read r) ((mapping-entry k v r) v) v)))"),
    (
        "%mapping-entry-set!",
        "(poly ((r region)) (poly ((k type) (v type)) (subr (maxeff (write r) (alloc r)) ((mapping k v r) (mapping-entry k v r) k v) unit)))",
    ),
    // A walk of a mapping's entries (`TODO.md` §324): made before the first,
    // each `mapping-walk-next!` moving it to the next and saying whether
    // there was one, the key and value read where it is. In the order the
    // keys were added for an ordered mapping; for another, the same for the
    // same operations, on every machine, a delete moving the last entry to
    // the place emptied. Each step fails once the mapping has gained, lost or
    // moved an entry since the walk began. What `fx26:mappings.fx`'s folds
    // are written with.
    ("mapping-walk", "(poly ((r region) (g region)) (poly ((k type) (v type)) (subr (maxeff (read r) (alloc g)) ((mapping k v r)) (mapping-walk k v r g))))"),
    ("mapping-walk-next!", "(poly ((r region) (g region)) (poly ((k type) (v type)) (subr (maxeff (read r) (read g) (write g)) ((mapping-walk k v r g)) bool)))"),
    ("mapping-walk-key", "(poly ((r region) (g region)) (poly ((k type) (v type)) (subr (maxeff (read r) (read g)) ((mapping-walk k v r g)) k)))"),
    ("mapping-walk-value", "(poly ((r region) (g region)) (poly ((k type) (v type)) (subr (maxeff (read r) (read g)) ((mapping-walk k v r g)) v)))"),
    // An ordered mapping, and it as a mapping, the same object, for every
    // other operation.
    ("make-ordered-mapping", "(poly ((r region)) (poly ((k type) (v type)) (subr (alloc r) ((identity k)) (ordered-mapping k v r))))"),
    ("ordered-mapping->mapping", "(poly ((r region)) (poly ((k type) (v type)) (subr pure ((ordered-mapping k v r)) (mapping k v r))))"),
    // Cellular code (`layout::cellular`), for the compiler written in
    // FX-26. A word is immutable once made, so making one is pure; a word
    // that is not one (`Heap::make_cellular_word`) is an error when run.
    ("make-word", "(poly ((r region)) (subr (read r) (symbol (listof wcell r)) tword))"),
    // A word's register code (PLAN.md 13h′) made from its cells, checked,
    // and set as the word's twin; it is given back.
    ("set-register-twin", "(poly ((r region)) (subr (read r) (tword (listof wcell r)) tword))"),
    // With where each expression's code starts: each cell and place in
    // turn (`Heap::register_places`).
    ("set-register-twin-at", "(poly ((r region)) (subr (read r) (tword (listof wcell r) (listof int r)) tword))"),
    // Where code a macro made comes from, one integer for both front ends:
    // a chain of places, innermost first (the template's place, the use
    // site, and out), as an id (`fixpt_heap::provenance`), its chain kept
    // for the readers of places, which no program reads.
    ("provenance-id", "(poly ((r region)) (subr (read r) ((listof int r)) int))"),
    // A word's cells, looked at, for the compiler to machine code: how many
    // fields it has, and field k if it is an int.
    ("tword-fields", "(subr pure (tword) int)"),
    // Any value's cellular code, shown, if it has some: for looking at what
    // the compiler made.
    ("disassemble", "(poly ((t type)) (subr pure (t) string))"),
    ("tword-int?", "(subr pure (tword int) bool)"),
    ("tword-int", "(subr pure (tword int) int)"),
    // Field k's bits, unsigned: a constant operand as an instruction has it.
    ("tword-bits", "(subr pure (tword int) int)"),
    ("wcell-routine", "(subr pure (int) wcell)"),
    ("wcell-int", "(subr pure (int) wcell)"),
    ("wcell-bool", "(subr pure (bool) wcell)"),
    ("wcell-string", "(subr pure (string) wcell)"),
    ("wcell-char", "(subr pure (char) wcell)"),
    ("wcell-f64", "(subr pure (f64) wcell)"),
    ("wcell-symbol", "(subr pure (symbol) wcell)"),
    ("wcell-unit", "(subr pure () wcell)"),
    ("wcell-word", "(subr pure (tword) wcell)"),
    ("wcell-global", "(subr pure (wglobal) wcell)"),
    ("wcell-self", "(subr pure () wcell)"),
    ("wcell-nil", "(subr pure () wcell)"),
    ("wcell-sum", "(subr pure (symbol wcell) wcell)"),
    // A pair of constants, made while compiling: a constant list's
    // (`TODO.md` §44).
    ("wcell-pair", "(subr pure (wcell wcell) wcell)"),
    // A constant datum, interned (`Heap::intern_datum`): a quote's.
    ("wcell-interned", "(subr pure (wcell) wcell)"),
    // A key description made its plan, a datum (`TODO.md` §325); anything
    // else as it is.
    ("§keys-plan", "(subr pure (datum) datum)"),
    // A datum as `write` writes it: the machines' writer, for the
    // evaluator's (`eval-values.fx`).
    ("§written", "(subr pure (datum) string)"),
    // A datum as a constant's cell, as it is: a quote's (TODO §229).
    ("wcell-datum", "(subr pure (datum) wcell)"),
    // A lambda-lifted procedure's closure, over nothing, its word to come;
    // and its word, once compiled.
    ("wcell-closure", "(subr pure () wcell)"),
    ("close-over-word!", "(subr pure (wcell tword) unit)"),
    ("wcell-product", "(poly ((r region)) (subr (read r) ((listof wcell r)) wcell))"),
    // A global's cell, new: its value is the compiled program's to change.
    ("make-global", "(subr pure (symbol) wglobal)"),
    // How many times a global has been written: what the compiler's guards
    // test it against (`layout::cellular::GLOBAL_WRITES`). Only a program
    // compiled changes it, as it runs, after it is compiled; so, to the
    // compiler, the same each time it asks.
    ("wglobal-writes", "(subr pure (wglobal) int)"),
    // A global's name, as it was made (`make-global`).
    ("wglobal-name", "(subr pure (wglobal) symbol)"),
    // Whether two globals are the one.
    ("wglobal=?", "(subr pure (wglobal wglobal) bool)"),
    // A runtime primitive's number, for `prim`, or -1.
    ("runtime-primitive", "(subr pure (string) int)"),
    ("runtime-primitive-arity", "(subr pure (string) int)"),
    (
        "make-continuation-prompt-tag",
        "(poly ((r region)) (poly ((a type) (h type) (d effect))
           (subr (alloc r) () (prompt-tag a h d r))))",
    ),
    (
        "abort-current-continuation",
        "(poly ((r region)) (poly ((a type) (h type) (d effect))
           (subr (goto r) ((prompt-tag a h d r) h) void)))",
    ),
    // An escape-only tag (`TODO.md` §89): made, and escaped to, as a
    // `prompt-tag` is, but never captured, so it bounds no body's effect.
    ("make-escape-tag", "(poly ((r region)) (poly ((a type) (h type)) (subr (alloc r) () (escape-tag a h r))))"),
    ("escape", "(poly ((r region)) (poly ((a type) (h type)) (subr (goto r) ((escape-tag a h r) h) void)))"),
    (
        "call-with-composable-continuation",
        "(poly ((r region)) (poly ((a type) (h type) (d effect) (t type) (e effect))
           (subr (maxeff (comefrom r) e)
                 ((subr e ((composable t a d r)) t) (prompt-tag a h d r))
                 t)))",
    ),
    // The same, the continuation resumed at most once: a second resume
    // fails (`TODO.md` §98, kayak's request).
    (
        "call-with-oneshot-continuation",
        "(poly ((r region)) (poly ((a type) (h type) (d effect) (t type) (e effect))
           (subr (maxeff (comefrom r) e)
                 ((subr e ((oneshot t a d r)) t) (prompt-tag a h d r))
                 t)))",
    ),
    ("make-continuation-mark-key", "(poly ((r region)) (poly ((t type)) (subr (alloc r) () (mark-key t r))))"),
    // What the scheduler of processes and `par` (`fx26:processes.fx`)
    // needs of the runtime, by an operation's number
    // (`fixpt_runtime::sched::op`): seen only by the modules built in
    // (`Checker::built_in_only`), since it says nothing of what the tasks
    // it is given do.
    // The scheduler's procedures (`fx26:processes.fx`) as the forms that
    // call them see them (`Checker::library_type`): `spawn`, `send`,
    // `receive`, `icell-get`, `icell-put!` and `par` (`docs/fx26.md`,
    // "Processes"). Named by no program (`check::BUILT_IN_ONLY`).
    (
        "%processes:spawn-process",
        "(poly ((m type) (a region) (e effect)) (subr (maxeff e (alloc a)) ((process m e)) (addr m a)))",
    ),
    // A monitored process (`docs/fx26.md`, "Monitors"): the body as
    // `spawn-process`'s, and a watcher's address and what makes its message
    // of a failure's; the checkers' rule is `spawn`'s, and more
    // (`synth_spawn_monitored`).
    (
        "%processes:spawn-monitored",
        "(poly ((m type) (a region) (e effect) (w type) (wr region))
           (subr (maxeff e (alloc a) (send wr)) ((addr w wr) (subr pure (string) w) (process m e)) (addr m a)))",
    ),
    ("%processes:send", "(poly ((m type) (r region)) (subr (send r) ((addr m r) m) unit))"),
    ("%processes:receive", "(poly ((m type) (r place)) (subr (maxeff (receive r) nondet) ((inbox m r)) m))"),
    // A process's own address, at its place: its mailbox, as others see it.
    ("%processes:self", "(poly ((m type) (r place)) (subr pure ((inbox m r)) (addr m r)))"),
    ("%processes:icell-get", "(poly ((r region)) (poly ((t type)) (subr (await r) ((icell t r)) t)))"),
    ("%processes:icell-put!", "(poly ((r region)) (poly ((t type)) (subr (init r) ((icell t r) t) unit)))"),
    (
        "%processes:par2",
        "(poly ((a type) (b type) (e1 effect) (e2 effect))
           (subr (maxeff e1 e2) ((subr e1 () a) (subr e2 () b)) (productof (1 a) (2 b))))",
    ),
    // `race`'s (`docs/fx26.md`, "`race`"), whose branches the checkers
    // check as their own rule says (`synth_race`).
    ("%processes:race2", "(poly ((a type) (e1 effect) (e2 effect)) (subr (maxeff e1 e2 nondet) ((subr e1 () a) (subr e2 () a)) a))"),
    // `attempt`'s (`synth_attempt`): its body cancellable, as a `race`
    // branch is.
    ("%processes:attempt1", "(poly ((a type) (e1 effect) (e2 effect)) (subr (maxeff e1 e2 nondet) ((subr e1 () a) (subr e2 (string) a)) a))"),
    // `attempt-within`'s (`TODO.md` §211, 1): as `attempt1`'s, a budget in
    // milliseconds first, and what to give should it be spent last.
    (
        "%processes:attempt-within1",
        "(poly ((a type) (e1 effect) (e2 effect) (e3 effect)) (subr (maxeff e1 e2 e3 nondet) (int (subr e1 () a) (subr e2 (string) a) (subr e3 () a)) a))",
    ),
    // `pselect`'s (`docs/fx26.md`, "`pselect`"): which of its events is
    // ready, waiting for one, a choice when more than one is.
    ("%processes:cell-event", "(poly ((r region)) (poly ((t type)) (subr pure ((icell t r)) (event (await r)))))"),
    ("%processes:mailbox-event", "(poly ((m type) (r place)) (subr pure ((inbox m r)) (event (receive r))))"),
    ("%processes:clock-event", "(subr pure (i64) (event (io clock)))"),
    ("%processes:stdin-event", "(subr pure (unit) (event (io stdin)))"),
    // Heist's F6: a process's output, and its end.
    ("%processes:process-output-event", "(subr pure (int) (event (io process)))"),
    ("%processes:process-exit-event", "(subr pure (int) (event (io process)))"),
    ("%processes:process-news-event", "(subr pure (unit) (event (io process)))"),
    // A socket's read, a listener's accept (`TODO.md` §337, 7).
    ("%processes:socket-read-event", "(subr pure (socket) (event (io socket)))"),
    ("%processes:accept-event", "(subr pure (listener) (event (io socket)))"),
    (
        "%processes:or-event",
        "(poly ((e1 effect) (e2 effect)) (subr pure ((event e1) (event e2)) (event (maxeff e1 e2))))",
    ),
    ("%processes:sync", "(poly ((e effect)) (subr (maxeff e nondet) ((event e)) int))"),
    (
        "%sched",
        "(poly ((a type) (b type) (c type))
           (subr (maxeff (read @sched) (write @sched) (alloc @sched)) (int a b) c))",
    ),
    (
        "with-mark",
        "(poly ((r region)) (poly ((t type) (a type) (e effect))
           (subr (maxeff (write r) e) ((mark-key t r) t (subr e () a)) a)))",
    ),
    ("first-mark", "(poly ((r region)) (poly ((t type)) (subr (read r) ((mark-key t r) t) t)))"),
    (
        "current-marks",
        "(poly ((r region) (l region)) (poly ((t type))
           (subr (maxeff (read r) (alloc l)) ((mark-key t r)) (listof t l))))",
    ),
    (
        "marks-of",
        "(poly ((q region) (r region) (l region)) (poly ((v type) (t type) (a type) (d effect))
           (subr (maxeff (read q) (alloc l)) ((composable t a d r) (mark-key v q)) (listof v l))))",
    ),
    // Syscalls (`docs/research/syscalls.md`): a required one's check, and a
    // call of one with `n` arguments, which only the definitions a
    // `define-syscall` or `define-optional-syscall` expands into name; each
    // given its label for messages, its host name and its type in canonical
    // form. Trusted, as `native-procedure` is: the declaration's type is the
    // call's. Whether a host name is there at a type. A declaration's run,
    // its name noted in the runtime's own table, and whether a name is
    // there (`syscall-available?`): `(io sys)`, as the runtime's state that
    // the declarations change, in the order they run.
    ("%syscall-require", "(subr (io sys) (string string string) unit)"),
    ("%syscall-available?", "(subr pure (string string) bool)"),
    ("%syscall-declare", "(subr (io sys) (string string string string) unit)"),
    ("%syscall-declared?", "(subr (io sys) (string) bool)"),
    ("%syscall0", "(poly ((e effect) (t type)) (subr e (string string string) t))"),
    ("%syscall1", "(poly ((e effect) (a1 type) (t type)) (subr e (string string string a1) t))"),
    ("%syscall2", "(poly ((e effect) (a1 type) (a2 type) (t type)) (subr e (string string string a1 a2) t))"),
    ("%syscall3", "(poly ((e effect) (a1 type) (a2 type) (a3 type) (t type)) (subr e (string string string a1 a2 a3) t))"),
    ("%syscall4", "(poly ((e effect) (a1 type) (a2 type) (a3 type) (a4 type) (t type)) (subr e (string string string a1 a2 a3 a4) t))"),
    ("%syscall5", "(poly ((e effect) (a1 type) (a2 type) (a3 type) (a4 type) (a5 type) (t type)) (subr e (string string string a1 a2 a3 a4 a5) t))"),
    ("%syscall6", "(poly ((e effect) (a1 type) (a2 type) (a3 type) (a4 type) (a5 type) (a6 type) (t type)) (subr e (string string string a1 a2 a3 a4 a5 a6) t))"),
    // `(display e)` and `(write e)` (`TODO.md` §357) are forms, no
    // operations: `e` printed on the standard output by its type where the
    // call is checked, read as `(display/type (%materialize rep _) e)`, the
    // rep made of the type the call tells it (§360), reading each region
    // printing it reads; a failed write ends the run.
    // A rep (`TODO.md` §357): `(rep-of T)`, a value made of `T` where it
    // is checked (`materialize.rs`, §360), a `(rep T E)`, `E` the reads of
    // `T`'s regions, which nothing else makes. `display/type` and
    // `write/type` print by a rep, as `display` and `write` run.
    ("display/type", "(poly ((t type) (e effect)) (subr (maxeff (io stdout) e) ((rep t e) t) unit))"),
    ("write/type", "(poly ((t type) (e effect)) (subr (maxeff (io stdout) e) ((rep t e) t) unit))"),
    // `(rep-named s r)` (`TODO.md` §359): `r`, printing `#<s …>` around
    // what it prints; `s` a string, a value, which no hygiene renames. So
    // a module exports its abstract type's rep, `(rep-named "counter"
    // (rep-of t))`, for code that knows `t` only abstractly.
    ("rep-named", "(poly ((t type) (e effect)) (subr pure (string (rep t e)) (rep t e)))"),
];

/// The initial environment as text, for the checker written in FX-26:
/// the standard generative types' declarations (`check::VSUBR`,
/// `FLATLAYOUT`, `FLATARRAYOF`, `IDENTITY`, `MAPPING`, `BLOBREF`, `FLAT_ARRAYOF`, `FLAT_KEYED`, `BYTEVECTOROF`, `ESCAPE_TAG`, `ADDR`, `INBOX`, `PROCESS`, `EVENT`, `STRINGOF`: 0 to 14), `datum`'s
/// and `io-error`'s (`check::STANDARD_TYPES`), then `(name type)` for each
/// binding.
pub fn standard_text() -> String {
    let decl: String = [
        crate::check::VSUBR,
        crate::check::FLATLAYOUT,
        crate::check::FLATARRAYOF,
        crate::check::IDENTITY,
        crate::check::MAPPING,
        crate::check::BLOBREF,
        crate::check::FLAT_ARRAYOF,
        crate::check::FLAT_KEYED,
        crate::check::BYTEVECTOROF,
        crate::check::ESCAPE_TAG,
        crate::check::ADDR,
        crate::check::INBOX,
        crate::check::PROCESS,
        crate::check::EVENT,
        crate::check::STRINGOF,
        crate::check::SESSIONOF,
        crate::check::PENDING,
        crate::check::EFFECTREP,
        crate::check::REGIONREP,
        crate::check::TYPEREP,
        crate::check::EFFECTBOUND,
        crate::check::TYPEBOUND,
        crate::check::BYTESOF,
        crate::check::STROF,
        crate::check::MAPPING_ENTRY,
        crate::check::MAPPING_WALK,
        crate::check::ORDERED_MAPPING,
        crate::check::SOCKET,
        crate::check::LISTENER,
        crate::check::REP,
        crate::check::DATAREP,
    ]
        .iter()
        // Its conversions named as they were (`docs/research/generative-types.md`
        // §7): the type's name, a declaration's first word.
        .map(|d| {
            let n = d.trim_start_matches('(').split_whitespace().next().expect("a name");
            format!("(define-generative {d} #:seal up-{n} #:unseal down-{n})\n")
        })
        .collect::<String>()
        + &crate::check::STANDARD_TYPES.iter().map(|(n, t)| format!("(define-type {n} {t})\n")).collect::<String>()
        + &crate::check::STANDARD_FAMILIES.iter().map(|(n, ps, t)| format!("(define-type ({n} {}) {t})\n", &ps[1..ps.len() - 1])).collect::<String>();
    decl + &ENTRIES.iter().map(|(n, t)| format!("({n} {t})\n")).collect::<String>()
}
