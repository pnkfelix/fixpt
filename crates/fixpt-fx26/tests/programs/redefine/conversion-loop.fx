;;; `loop` ends only as `down` is the identity; `down` defined again, at the
;;; same type, `loop` is checked again, and is broken: it does not say
;;; `spin`.
(define-type ints (listof int acyclic))
(define-generative g ints #:seal up #:unseal down)
(define loop (subr (read (globals up down)) (g) int)
  (letrec ((f (subr (read (globals up down)) (g) int)
             (lambda (x) (let ((y (down x))) (if (null? y) 0 (f (up (cdr y))))))))
    f))
(define down (subr pure (g) ints) (lambda (x) (cons 1 (cons 1 nil))))
(loop (up nil))
