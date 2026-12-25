;; ! `identity-of`: no table compares keys of type `b..t`, a type variable
;; Refused (`TODO.md` §366): an abstract type hidden takes how it compares,
;; `%keys-t`, with it. Accepted before: kept, it was included beside
;; another `t`, over `string`, which then compared as an `int` would
;; (`(0 0)` for `(10 0)`).
(define a2 (module (hide (define-generative t int #:seal up #:unseal down #:identity-via-rep))))
(define b (module (include a2)
                  (define-generative t string #:seal up #:unseal down)
                  (define mk (subr pure (string) t) (lambda (n) (up n)))))
(define ts (the (mapping (select b t) int @t) (make-mapping (identity-of (select b t)))))
(mapping-set! ts ((with b mk) "abc") 10)
(list (mapping-ref ts ((with b mk) "abc") 0) (mapping-ref ts ((with b mk) "xyz") 0))
