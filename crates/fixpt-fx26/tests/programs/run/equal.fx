;;; `equal?` (`TODO.md` §321): two data at any regions, cyclic or not, the
;;; same tree. Each value below is a list of what pairs of data compare.
;; Atoms: a string made again, a bignum, floats by their bits (so `0.0` and
;; `-0.0` are two, and a NaN is itself), `utf8`, a bytevector, a vector.
(define big (* 1125899906842624 1125899906842624))
(define nan (f64/ 0.0 0.0))
(list (equal? "ab" (string-append "a" "b")) (equal? big (* 1125899906842624 1125899906842624))
      (equal? 2.5 (f64/ 5.0 2.0)) (equal? 0.0 (f64-neg 0.0)) (equal? nan nan) (equal? 1 1.0)
      (equal? #utf8"é" (string->utf8 "é")) (equal? (datum-list->bytevector '(1 2)) #u8(1 2))
      (equal? (datum-list->vector '(1 "a"))
              (datum-list->vector (list (the datum 1) (the datum (string-append "a")))))
      (equal? 'a "a")
      (equal? '(1 (2 "x") . 3)
              (cons (the datum 1)
                    (cons (the datum (list (the datum 2) (the datum "x"))) (the datum 3))))
      (equal? '(1 2) '(1 2 3)))
;; Frozen cycles: one ring of 1 2 is another; a ring of 1 2 1 2 is too, the
;; same tree unfolded; a ring of 1 3 is not; nor a list of 1 2.
(define ring (subr pure (int int) (listof int const))
  (lambda (a b)
    (letfreeze r
      (let ((ys (the (listof int r) (list a b))))
        (begin (set-cdr! (cdr ys) ys) ys)))))
(define ring4 (subr pure (int int) (listof int const))
  (lambda (a b)
    (letfreeze r
      (let ((ys (the (listof int r) (list a b a b))))
        (begin (set-cdr! (cdr (cdr (cdr ys))) ys) ys)))))
(define ring1 (subr pure (int) (listof int const))
  (lambda (a)
    (letfreeze r (let ((ys (the (listof int r) (list a)))) (begin (set-cdr! ys ys) ys)))))
(list (equal? (ring 1 2) (ring 1 2)) (equal? (ring 1 2) (ring4 1 2))
      (equal? (ring 1 2) (ring 1 3)) (equal? (ring 1 2) '(1 2)))
;; Mutable cycles, at a region the program writes, and against frozen ones.
(define-type dk (datumof @k))
(define loop (subr (maxeff (alloc @k) (write @k)) (dk) (pairof dk dk @k))
  (lambda (x) (let ((p (the (pairof dk dk @k) (cons x (the dk nil))))) (begin (set-cdr! p p) p))))
(define p (loop 1))
(define q (the (pairof dk dk @k) (cons (the dk 1) (the dk (loop 1)))))
(list (equal? p q) (equal? p (ring1 1)) (equal? p (loop 2)) (equal? p p))
;; A long list: no stack.
(define* long (subr spin (int (listof int acyclic)) (listof int acyclic))
  (lambda (n acc) (if (= n 0) acc (long (- n 1) (cons n acc)))))
(list (equal? (long 200000 nil) (long 200000 nil)) (equal? (long 200000 nil) (long 199999 nil)))
