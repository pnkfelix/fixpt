;; => (1 a)
;; A clause's pattern variable narrowed by the clause before it, which
;; matches every use whose first part is a binder: the second clause's `a`
;; is a symbol, placed under `quote`.
(define-syntax unquote (trailmark))
(define-syntax g
  (macro/addressed ((oneof (export symbol (rho))
                           (export ((trailmark unquote) bvar) (rho ((path #:d #:a) var))))
                    (oneof () integer))
                   expr)
  (syntax-rules #:trailmarks (unquote) ((_ (unquote x) n) 1) ((_ a n) 'a)))
(list (the datum (g (unquote q) 3)) (the datum (g a ())))
