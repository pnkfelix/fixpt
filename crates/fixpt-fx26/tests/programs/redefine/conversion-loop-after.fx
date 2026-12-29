;;; `down` is no conversion once defined again, though its type is the same:
;;; `loop` may not end, and must say `spin`.
(define-type ints (listof int acyclic))
(define-generative g ints #:seal up #:unseal down)
(define down (subr pure (g) ints) (lambda (x) (cons 1 (cons 1 nil))))
(define loop (subr (read (globals up down)) (g) int)
  (letrec ((f (subr (read (globals up down)) (g) int)
             (lambda (x) (let ((y (down x))) (if (null? y) 0 (f (up (cdr y))))))))
    f))
(loop (up nil))
