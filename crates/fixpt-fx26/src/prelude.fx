;; Standard procedures written in FX-26 (`TODO.md` §341, 3), once forms:
;; each the value of its standard name, a member of this file's load,
;; which a free reference to the name is (`check.rs`'s `MODULE_BINDINGS`),
;; typed as its `%prelude:` standard binding says (`library_type`).
;;
;; - `mapping-update!`: `key`'s value in `m`, or `default`, given to `f`,
;;   and what it gives written as `key`'s, the key hashed once (§324).
;; - `session-commit!`: a session's pending definition's initializer run,
;;   then what it made recorded, or why not (`docs/research/eval.md`).
(define mapping-update!
  (poly ((r region))
    (poly ((k type) (v type))
      (poly ((e effect))
        (subr (maxeff (read r) (write r) (alloc r) e) ((mapping k v r) k (subr e (v) v) v) unit))))
  (plambda ((r region))
    (plambda ((k type) (v type))
      (plambda ((e effect))
        (lambda (m key f default)
          (let ((entry (%mapping-entry m key)))
            (%mapping-entry-set! m entry key (f (%mapping-entry-value entry default)))))))))
(define session-commit!
  (poly ((m type) (r region) (e effect))
    (subr (maxeff e (read r) (write r)) ((sessionof m r) (pending e r) session-decision)
          (sumof (defined string) (failed stage-failure))))
  (plambda ((m type) (r region) (e effect))
    (lambda (s p d)
      (tagcase (%session-ready s p d)
        (go run (begin (run) (%session-committed! s p)))
        (failed why (sum failed why))))))
