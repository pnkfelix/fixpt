;;; A witness that two types are equal, as FX-26 says it today: it takes an
;;; `(f a)` to an `(f b)` for any `f` (Leibniz). What makes one for two types
;;; not known to be equal, `same-type`, would be a primitive and is not here.
(define-type (same (a type) (b type))
  (productof (#:to (poly ((f (=> (type) type))) (subr pure ((f a)) (f b))))))
(define refl (poly ((a type)) (subr pure () (same a a)))
  (plambda ((a type)) (lambda () (product (#:to (plambda ((f (=> (type) type))) (lambda (x) x)))))))
;; Its use: `f` the type itself.
(define cast (poly ((a type) (b type)) (subr pure ((same a b) a) b))
  (plambda ((a type) (b type)) (lambda (w x) ((proj (extract w #:to) (dlambda ((t type)) t)) x))))
;; If a = b, then (listof a) = (listof b).
(define in-list
  (poly ((a type) (b type))
    (subr pure ((same a b)) (same (listof a acyclic) (listof b acyclic))))
  (plambda ((a type) (b type))
    (lambda (w) (product (#:to (plambda ((f (=> (type) type)))
      (lambda (x) ((proj (extract w #:to) (dlambda ((t type)) (f (listof t acyclic)))) x))))))))
;; If a = b, then b = a: `f` is "equal to a".
(define flip (poly ((a type) (b type)) (subr (read (globals refl)) ((same a b)) (same b a)))
  (plambda ((a type) (b type))
    (lambda (w) ((proj (extract w #:to) (dlambda ((t type)) (same t a))) ((proj refl a))))))
((proj cast int int) ((proj refl int)) 7)
((proj cast (listof int acyclic) (listof int acyclic))
 ((proj in-list int int) ((proj flip int int) ((proj refl int))))
 (cons 1 nil))
