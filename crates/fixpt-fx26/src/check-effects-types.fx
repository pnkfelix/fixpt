;;; The signature of `check-effects.fx`, its `check-effects-module`,
;;; as its clients use it (`TODO.md` §68): a module file of no state.

;;; ------------------------------------------------------------ signatures

;; What its clients use of it (`check-program.fx`).
;; The types it names, from the files that define them.
(hide (define check-types-types (load-module "fx26:check-types-types.fx")))
(import check-types-types (type k-atom k-eff k-region k-regions))
;; The types it names, from the files that define them.
(define-type k-conv (select check-types-types k-conv))
(define-type check-effects-sig
  (moduleof (val k-marked-regions (ref bool @t))
            (val k-marked-open (ref bool @t))
            (val check-marked-open! (subr (maxeff (read @globals) (write @t)) (bool) unit))
            (val k-region-kind (subr (maxeff (read @globals) spin) (k-region) int))
            (val k-constant
                 (subr (maxeff (read @globals) (read @t) (write @t) spin) (symbol) k-region))
            (val k-atom-region (subr (maxeff (read @globals) spin) (k-atom) k-region))
            (val k-one (subr (alloc @t) (k-atom) k-eff))
            (val k-insert
                 (subr (maxeff (alloc @t) (read @globals) (read @t) spin)
                       (k-atom k-eff)
                       k-eff))
            (val k-union
                 (subr (maxeff (alloc @t) (read @globals) (read @t) spin)
                       (k-eff k-eff)
                       k-eff))
            (val k-absorbed
                 (subr (maxeff (alloc @t) (read @globals) (read @t) spin) (k-eff) k-eff))
            (val k-region=? (subr (maxeff (read @globals) spin) (k-region k-region) bool))
            (val k-atom=? (subr (maxeff (read @globals) spin) (k-atom k-atom) bool))
            (val k-eff=? (subr (maxeff (read @globals) (read @t) spin) (k-eff k-eff) bool))
            (val k-atom-rank (subr pure (k-atom) int))
            (val k-contains?
                 (subr (maxeff (read @globals) (read @t) spin) (k-eff k-atom) bool))
            (val k-dropped-waits
                 (subr (maxeff (alloc @t) (read @globals) (read @t) spin) (k-eff k-eff) k-eff))
            (val k-waits-dropped
                 (subr (maxeff (alloc @t) (read @globals) (read @t) spin) (k-eff k-eff) k-eff))
            (val k-effect-le?
                 (subr (maxeff (alloc @t) (read @globals) (read @t) spin) (k-eff k-eff) bool))
            (val k-atom-le?
                 (subr (maxeff (alloc @t) (read @globals) (read @t) spin) (k-eff k-atom) bool))
            (val k-covered?
                 (subr (maxeff (read @globals) (read @t) spin) (k-eff k-atom) bool))
            (val k-within?
                 (subr (maxeff (read @globals) (read @t) spin) (k-eff k-eff) bool))
            (val k-has-region? (subr (maxeff (read @globals) spin) (k-atom) bool))
            (val k-atom-with (subr (maxeff (read @globals) spin) (k-atom k-region) k-atom))
            (val k-atom-var (subr pure (k-atom) int))
            (val k-conv-code (subr pure (k-conv) int))
            (val k-regions-distinct?
                 (subr (maxeff (read @globals) (read @t) spin) (k-region k-region) bool))
            (val k-open-regions
                 (subr (maxeff (alloc @t) (read @globals) (read @t) spin) (k-regions) k-regions))
            (val k-kills?
                 (subr (maxeff (read @globals) (read @t) spin) (k-eff k-regions) bool))))
