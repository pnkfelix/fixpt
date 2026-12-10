;; => (22 46)
;; A top-level `(include m)` of a `module` that gives macros brings them by
;; their names (`TODO.md` §341, 5, C); the module's names they write are
;; `m`'s, whatever `m` is defined as when they run, as any use of `m` is.
(define m (module (define k int 10) (define-syntax twice (syntax-rules ((_ e) (* 2 (+ e k)))))))
(include m)
(define a int (twice 1))
(define m (module (define k int 20)))
(list a (twice 3))
