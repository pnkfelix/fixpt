;;; A module's member called by another, inlined unguarded (`TODO.md`
;;; §326): small, naming only globals and standard operations, so its body
;;; means the same wherever it is put; and never redefined, so a call of it
;;; is of that lambda. Not where a name bound on the way hides the member:
;;; a parameter, a `let`, a `letrec`, a `tagcase` arm, a `with` of a module inside.
(define m
  (module
    (define bump (subr pure (int) int) (lambda (x) (+ x 1)))
    (define twice (subr pure (int) int) (lambda (x) (* x 2)))
    ;; A loop calling both: no call left in it.
    (define* run (subr spin (int int) int)
      (lambda (i acc) (if (= i 0) acc (run (- i 1) (bump (twice acc))))))
    ;; Each `bump` below is not the member.
    (define by-parameter (subr pure ((subr pure (int) int) int) int)
      (lambda (bump x) (bump x)))
    (define by-let (subr pure (int) int)
      (lambda (x) (let ((bump (lambda ((y int)) (* y 10)))) (bump x))))
    (define by-letrec (subr pure (int) int)
      (lambda (x)
        (letrec ((bump (subr pure (int) int) (lambda (y) (* y 100)))) (bump x))))
    (define-datatype box (holds (subr pure (int) int)))
    (define by-arm (subr pure (box int) int)
      (lambda (b x) (tagcase b (holds (bump) (bump x)))))
    (define by-module (subr pure (int) int)
      (lambda (x)
        (let ((inner (module (define bump (subr pure (int) int) (lambda (y) (- y 1))))))
          (with inner (bump x)))))
    ;; A member calling the member inside a lambda of its own.
    (define nested (subr pure (int) int)
      (lambda (x) ((lambda ((y int)) (bump (twice y))) x)))))
(list ((with m run) 10 1)
      ((with m by-parameter) (lambda ((y int)) (- y 5)) 7)
      ((with m by-let) 7) ((with m by-letrec) 7)
      ((with m by-arm) ((with m holds) (lambda ((y int)) (* y 3))) 7)
      ((with m by-module) 7) ((with m nested) 7))
