;; ! `a` is placed where its syntax type is not one the form takes there
;; No narrowing where the clause before matches a binder only when the
;; second part is `()`: a use `(g (unquote q) 3)` reaches the second
;; clause, and its `a` may be a binder.
(define-syntax unquote (trailmark))
(define-syntax g
  (macro/addressed ((oneof (export symbol (rho))
                           (export ((trailmark unquote) bvar) (rho ((path #:d #:a) var))))
                    (oneof () integer))
                   expr)
  (syntax-rules #:trailmarks (unquote) ((_ (unquote x) ()) 1) ((_ a n) 'a)))
(g a ())
