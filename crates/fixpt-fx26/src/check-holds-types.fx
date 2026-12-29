;;; The types of `check-holds.fx`, its `check-holds-module`: a module file of no
;;; state, which it loads, and so may its clients (`TODO.md` §68); its
;;; items in the order they were there.

;; The types these use, from the files that define them.
(hide (define check-types-types (load-module "fx26:check-types-types.fx")))
(define-type k-region (select check-types-types k-region))
(hide (define table-types (load-module "fx26:table-types.fx")))
(define-type table (select table-types table))
;; Regions storage is kept in, for `k-knot-in`.
(define-type k-kept (listof k-region acyclic))
(define-type k-knot (listof (pairof k-region int @t) acyclic))
;; The types a search for a knot has met, each with what it found kept.
(define-type k-kept-seen (listof (pairof int k-kept @t) acyclic))
;; A walk's types met (`k-new-seen`): its level in the stack of marks, and
;; its epoch, which a type met is marked with there.
(define-type k-seen (tupleof int int))
;; By type: the kept sets met at it, as the Rust checker's set of pairs;
;; kept at the walk's level beside its marks.
(define-type k-kseen k-seen)

;; Hidden loops: what an atom may not be; a procedure with one that is, and
;; the atom; what each abstract type defined with another is; what a hidden
;; type hides (the atom, if it is what it reads); and what of a `poly`'s
;; type says how its body could tie a knot (`k-face-of`).
(define-type k-atom (select check-types-types k-atom))
(define-type k-eff (select check-types-types k-eff))
(define-type k-regions (select check-types-types k-regions))
(define-type k-ids (select check-types-types k-ids))
(define-effect kreads (select check-types-types kreads))
(define-type k-bad (subr kreads (k-atom) bool))
(define-type k-bads (listof (tupleof k-atom int) acyclic))
(define-type k-owns (listof (tupleof int int) acyclic))
(define-type k-hidden (listof (tupleof k-eff int) acyclic))
(define-type k-face
  (tupleof (ref k-regions @t) (ref k-regions @t) (ref k-ids @t) (ref bool @t)))

;;; ------------------------------------------------------------ signatures

;; What its clients use of it (`check-rules.fx`).
;; The types it names, from the files that define them.
(import check-types-types (type k-descs k-items k-map))
;; The types it names, from the files that define them.
(import check-types-types (type k-desc))
(define-type check-holds-sig
  (moduleof (val k-no-knot
                 (subr (maxeff (alloc @t)
                               (goto @z)
                               (read @globals)
                               (read @s)
                               (read @t)
                               (write @t)
                               spin)
                       (int int int)
                       unit))
            (val k-no-hidden-knot
                 (subr (maxeff (alloc @t) (goto @z) (read @globals) (read @s) (read @t) spin
                               (write @t))
                       (int k-map int int)
                       unit))
            (val k-hideable
                 (subr (maxeff (alloc @t) (goto @z) (read @globals) (read @s) (read @t) spin
                               (write @t))
                       (symbol int k-items int int)
                       int))
            (val k-hides-loop?
                 (subr (maxeff (alloc @t) (read @globals) spin (read @t) (write @t)) (int) bool))
            (val k-hidden-delta
                 (subr (maxeff (alloc @t) (read @globals) (read @s) spin (read @t) (write @t))
                       (int int)
                       string))
            (val k-within-itself?
                 (subr (maxeff (alloc @t) (read @globals) spin (read @t) (write @t)) (int) bool))
            (val k-storage-regions
                 (subr (maxeff (alloc @t) (read @globals) spin (read @t) (write @t))
                       (int k-descs)
                       k-regions))
            (val k-id-hash (subr pure (int) int))
            (val k-id=? (subr pure (int int) bool))
            (val k-ds-types
                 (subr (maxeff (alloc @t) (read @globals) (read @t) spin) (k-descs) k-ids))
            (val k-new-seen
                 (subr (maxeff (alloc @t) (read @globals) spin (read @t) (write @t)) () k-seen))
            (val k-seen?
                 (subr (maxeff (alloc @t) (read @globals) spin (read @t) (write @t))
                       (k-seen int)
                       bool))
            (val k-seen-done! (subr (maxeff (read @t) (write @t)) (k-seen) unit))
            (val k-fun-kind
                 (subr (maxeff (alloc @t) (read @globals) (read @t) (write @t) spin)
                       (int)
                       int))
            (val k-d-types (subr (maxeff (read @globals) (read @t) spin) (k-desc) k-ids))
            (val k-frozen? (subr pure (k-region) bool))
            (val k-flip (subr pure (int) int))
            (val k-reg-is? (subr pure (k-region int) bool))
            (val k-eff-var? (subr (maxeff (read @globals) spin (read @t)) (k-eff int) bool))
            (val k-eff-region-var?
                 (subr (maxeff (read @globals) spin (read @t)) (k-eff int) bool))
            (val k-d-regions
                 (subr (maxeff (read @globals) (read @t) spin) (k-desc) k-regions))
            (val k-d-effects
                 (subr (maxeff (read @globals) (read @t) spin)
                       (k-desc)
                       (listof k-eff acyclic)))
            (val k-eff-app-var?
                 (subr (maxeff (read @globals) (read @t) spin) (k-eff int) bool))
            (val k-regions-name? (subr (maxeff (read @globals) spin) (k-regions int) bool))
            (val k-effs-name?
                 (subr (maxeff (read @globals) spin (read @t)) ((listof k-eff acyclic) int) bool))))
