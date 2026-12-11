;; => 8
;; A `module`'s macro used where its module is opened by an expression no name holds (`TODO.md`
;; §341, C's rest): its template's `k` is reached through the name the parser binds the module to,
;; `%opened:place`, which no program writes.
(define mk (lambda ((a int))
  (module (define k int a) (define-syntax twice (syntax-rules ((_ e) (* 2 (+ e k))))))))
(with (mk 3) (twice 1))
