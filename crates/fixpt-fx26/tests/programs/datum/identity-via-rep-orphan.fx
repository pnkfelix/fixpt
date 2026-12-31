;; ! `%keys-t` says how `t` compares: this module type has no abstract type `t` before it
;; Refused (`TODO.md` §366): how a module's abstract type `t` compares,
;; `(desc %keys-t R)`, is said by a module type that has its `t`. Accepted
;; before: so sealed, it was included beside another `t`, over `string`,
;; which then compared as an `int` would (`(0 0)` for `(10 0)`).
(define a (module (define-generative t int #:seal up #:unseal down #:identity-via-rep)))
(define a2 (the (moduleof (desc %keys-t int)) a))
(define b (module (include a2)
                  (define-generative t string #:seal up #:unseal down)
                  (define mk (subr pure (string) t) (lambda (n) (up n)))))
(define ts (the (mapping (select b t) int @t) (make-mapping (identity-of (select b t)))))
(mapping-set! ts ((with b mk) "abc") 10)
(list (mapping-ref ts ((with b mk) "abc") 0) (mapping-ref ts ((with b mk) "xyz") 0) )
