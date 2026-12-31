;;; FX-26's standard core of a native convention, by target (`docs/fx26.md`, "A convention's
;;; core"): the clauses of the roles the language fixes, as fixpt's tables make them
;;; (`fixpt_runtime`'s `native-*.conv`), each split to fit. Generated, not written:
;;; `FIXPT_BLESS=1 cargo test -p fixpt-fx26 --test layout`. A module file of no state, which
;;; `convention.fx` loads.

(define cv-standard-cores (listof (listof string acyclic) acyclic)
  (list
   (list
    "(target arm64)"
    (string-append
     "(values (tags (fixnum 0) (pair 1) (suffix-ref 2) (immediate 3) (bloblet 4) (trai"
     "ler 5) (header 6) (forward 7)) (fixnum (shift 3) (bits 61)) (immediates (false 3"
     ") (true 11) (null 19) (unit 27) (eof 35) (unspecified 43) (default 51) (unbound "
     "59)) (character (subtag 8) (payload-shift 8)) (pair (car -1) (cdr 7)) (bloblet ("
     "reference suffix 4) (field-k-before-suffix 8)) (header (tag 0 3) (kind 3 8) (lar"
     "ge 11 1) (fields-frozen 12 1) (suffix-frozen 13 1) (fields 14 18) (bytes 32 32))"
     " (kinds (string 1) (symbol 2) (vector 3) (bytevector 4) (flonum 5) (bignum 6) (r"
     "atnum 7) (closure 8) (code 9) (box 10) (record 11) (record-type 12) (port 13) (c"
     "ontinuation 14) (values 15) (promise 16) (hash-table 17) (environment 18) (primi"
     "tive 19) (bloblet 32) (cellular-code 33) (compiled-code 34) (env-frame 35) (sum "
     "36) (product 37) (cellular-closure 38) (cellular-continuation 39) (register-code"
     " 40) (native-closure 41) (flat-array 42) (eqtable 43) (weak-pair 44) (native-fra"
     "me 45) (icell 46) (mailbox 47) (keyword 48) (utf8 49) (utf8-ascii 50) (utf8-slic"
     "e 51) (bytes-slice 52) (str-slice 53) (mapped-table 54)))")
    "(closures (kind 41) (code-field 2) (first-free-field 3) (code-always-runs))"
    "(code (runs-at reference plus x26) (field-k-before-code 8))"
    (string-append
     "(frames (align 16) (header x29 -8) (link x29 0) (return x29 8) (map x29 16 (live"
     "-slots-below 48) (fields-above 48 link return map values) (all-live negative)) ("
     "values-from x29 24) (raw-after-values) (keeps-its-code) (map-stored-before calls"
     " routines-that-collect) (made sub sp stp x29 x30 add x29 sp 8) (stub 32))")
    "(fuel (register x28) (subtract 1) (on entry back-edge) (borrow poll))")
   (list
    "(target x86_64)"
    (string-append
     "(values (tags (fixnum 0) (pair 1) (suffix-ref 2) (immediate 3) (bloblet 4) (trai"
     "ler 5) (header 6) (forward 7)) (fixnum (shift 3) (bits 61)) (immediates (false 3"
     ") (true 11) (null 19) (unit 27) (eof 35) (unspecified 43) (default 51) (unbound "
     "59)) (character (subtag 8) (payload-shift 8)) (pair (car -1) (cdr 7)) (bloblet ("
     "reference suffix 4) (field-k-before-suffix 8)) (header (tag 0 3) (kind 3 8) (lar"
     "ge 11 1) (fields-frozen 12 1) (suffix-frozen 13 1) (fields 14 18) (bytes 32 32))"
     " (kinds (string 1) (symbol 2) (vector 3) (bytevector 4) (flonum 5) (bignum 6) (r"
     "atnum 7) (closure 8) (code 9) (box 10) (record 11) (record-type 12) (port 13) (c"
     "ontinuation 14) (values 15) (promise 16) (hash-table 17) (environment 18) (primi"
     "tive 19) (bloblet 32) (cellular-code 33) (compiled-code 34) (env-frame 35) (sum "
     "36) (product 37) (cellular-closure 38) (cellular-continuation 39) (register-code"
     " 40) (native-closure 41) (flat-array 42) (eqtable 43) (weak-pair 44) (native-fra"
     "me 45) (icell 46) (mailbox 47) (keyword 48) (utf8 49) (utf8-ascii 50) (utf8-slic"
     "e 51) (bytes-slice 52) (str-slice 53) (mapped-table 54)))")
    "(closures (kind 41) (code-field 2) (first-free-field 3) (code-always-runs))"
    "(code (runs-at reference plus (state delta)) (field-k-before-code 8))"
    (string-append
     "(frames (align 16) (header rbp -8) (link rbp 0) (return rbp 8) (map rbp 16 (live"
     "-slots-below 48) (fields-above 48 link return map values) (all-live negative)) ("
     "values-from rbp 24) (raw-after-values) (keeps-its-code) (map-stored-before calls"
     " routines-that-collect) (made pop return sub rsp store rbp rsp 8 store return rs"
     "p 16 lea rbp rsp 8) (stub 32))")
    "(fuel (state fuel) (subtract 1) (on entry back-edge) (borrow poll))")))
