;;; FX-26's standard core of a native convention, by target (`docs/fx26.md`, "A convention's
;;; core"): the clauses of the roles the language fixes, as fixpt's tables make them
;;; (`fixpt_runtime`'s `native-*.conv`), each split to fit. Generated, not written:
;;; `FIXPT_BLESS=1 cargo test -p fixpt-fx26 --test layout`. A module file of no state, which
;;; `convention.fx` loads.

(define cv-standard-cores (listof (listof string acyclic) acyclic)
  (list