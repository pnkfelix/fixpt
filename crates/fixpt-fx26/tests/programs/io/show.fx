;; `#:show "text"` (`TODO.md` §359): what a value of a type known only as it
;; prints, given where the type is made: a `poly`'s binder, a sealed
;; module's `abs`, a module's `define-generative` (its sealing restating it),
;; a top-level `define-generative`; without it, as before.
(define* show-one (poly ((t type #:show "elem")) (subr (io stdout) (t) unit))
  (lambda (x) (display x)))
(define sealed (the (moduleof (abs t type #:show "counter") (val mk (subr pure (int) t)))
                    (module (define-type t int) (define mk (subr pure (int) t) (lambda (n) n)))))
(define gen (module (define-generative cnt int #:seal up #:unseal down #:show "a \"cnt\"")
                    (define zero cnt (up 0))))
(define again (the (moduleof (abs cnt type #:show "a \"cnt\"") (val zero cnt)) gen))
(define-generative g int #:seal up-g #:unseal down-g #:show "gee")
(define-generative h int #:seal up-h #:unseal down-h)
(define main
  (lambda ()
    (begin (show-one 5) (display " ") (display ((with sealed mk) 7)) (display " ")
           (display (with gen zero)) (display " ") (display (with again zero)) (display " ")
           (display (up-g 1)) (display " ") (display (up-h 1)) (display " ")
           (write/type (rep-of (listof g acyclic)) (list (up-g 1))) (display "\n") 0)))
