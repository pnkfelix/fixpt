;; => 5
;; `functor-max.fx`'s dependent procedure, a `lambda` called where it is
;; written: called as a procedure, not made a `let` of its parameters, so
;; that the cells' verifier instantiates its later parameters' types from
;; its first argument's module, as for any call (`TODO.md` §220).
(define-type ordered (moduleof (abs t type) (val less (subr pure (t t) bool))))
(define int-order
  (module (define-type t int)
          (define less (subr pure (t t) bool) (lambda (a b) (< a b)))))
((lambda ((o ordered) (a (select o t)) (b (select o t))) (if ((with o less) a b) b a))
 int-order 3 5)
