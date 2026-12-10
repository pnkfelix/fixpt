;; => 26
;; A `module`'s `define-syntax` in a module within another's items (`TODO.md` §341, C's rest,
;; step 2): opened through the outer module, its template's `k` the inner one's, reached through
;; the path `m`, which the `with` of `o` binds.
(define o (module (define m (module (define k int 10)
                                    (define-syntax twice (syntax-rules ((_ e) (* 2 (+ e k)))))))))
(with o (with m (twice 3)))
