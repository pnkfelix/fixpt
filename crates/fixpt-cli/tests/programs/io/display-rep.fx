;; Reps (TODO.md §357): `(rep-of T)` a description of how `T` is printed, a
;; value, which `display/type` and `write/type` print by, here through a
;; polymorphic procedure; a type variable's, `#<?>`; `display/type` given
;; as a value. A rep of a box says the read printing through it does.
(define-datatype shape (circle int) (rect int int))
(define* show-all (poly ((t type) (e effect))
                    (subr (maxeff (io stdout) e spin) ((rep t e) (listof t acyclic)) unit))
  (lambda (r xs)
    (if (null? xs)
        #u
        (begin (display/type r (car xs)) (display "\n") (show-all r (cdr xs))))))
(define* opaque (poly ((t type)) (subr (io stdout) (t) unit))
  (lambda (x) (display/type (rep-of t) x)))
(define cell (the (ref int @t) (new 5)))
(define main
  (lambda ()
    (let ((shown (proj display/type int pure)))
      (begin
        (show-all (rep-of shape) (list (circle 1) (rect 2 3)))
        (show-all (rep-of string) (list "a" "b"))
        (write/type (rep-of (listof string acyclic)) (list "x" "y"))
        (write/type (rep-of (ref int @t)) cell)
        (opaque 5)
        (shown (rep-of int) 9)
        (display "\n")
        0))))
