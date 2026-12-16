;; `display` and `write` (`TODO.md` §357): each value printed by its type
;; where the call is checked, on every machine alike.
(define nl (subr (io stdout) () unit) (lambda () (display "\n")))
(define show (subr (io stdout) (string int) unit)
  (lambda (s n) (begin (display s) (write s) (write n) (display "\n"))))
(show "a\"b" 5)
(begin (display #\a) (write #\a) (nl))
(begin (display '(1 "two" #:three |a b|)) (nl))
(begin (write '(1 "two" #:three |a b|)) (nl))
(begin (write (sum #:done 5)) (nl))
(begin (write (product (#:x 1) (#:y "a"))) (display (product (#:x 1) (#:y "a"))) (nl))
(begin (write (tuple 1 #\a 2.5)) (nl))
(begin (write (list (sum #:ok 1) (sum #:err "no"))) (nl))
(begin (write (lambda ((x int)) x)) (nl))
(define cell (ref int @db) (rnew (place-of @db) 7))
(begin (write cell) (write (make-array 3 #t)) (nl))
;; A value of a type variable: `#<?>`, whatever the variable is named.
(define first-shown (poly ((a type)) (subr (io stdout) ((listof a acyclic)) unit))
  (lambda (xs) (if (null? xs) #u (write (car xs)))))
(begin (first-shown (list 1 2 3)) (nl))
;; A module's abstract type, outside it: by the label it declares.
(define m (the (moduleof (abs t type) (val mk (subr pure (int) t)))
               (module (define-type t int) (define mk (subr pure (int) t) (lambda (n) n)))))
(begin (write ((with m mk) 3)) (nl))
