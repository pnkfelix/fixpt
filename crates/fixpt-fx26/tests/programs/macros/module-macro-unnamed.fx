;; ! `k`, which a macro of a `module` names, where the module is opened by an expression no name holds: not yet, bind the module to a name and open that
;; A `module`'s macro used where its module is opened by an expression no name holds (`TODO.md`
;; §341, C's rest, step 2): its template's `k` is reached through the path the use came by, and
;; `(mk 3)` is none.
(define mk (lambda ((a int))
  (module (define k int a) (define-syntax twice (syntax-rules ((_ e) (* 2 (+ e k))))))))
(with (mk 3) (twice 1))
