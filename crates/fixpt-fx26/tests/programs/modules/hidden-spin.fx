;; => 5
;; A type hidden may read where it is kept if it says `spin`, and then what
;; calls it says so too; and one that reads nothing need say nothing
;; (`docs/research/hidden-loops.md`, §5.1).
(define-type reader (subr (maxeff (read @c) spin) () int))
(define m
  (module
    (define-generative k reader #:seal up #:unseal down)
    (define mk (subr pure (reader) k) (lambda (f) (up f)))
    (define run (subr (maxeff (read @c) spin) (k) int) (lambda (x) ((down x))))))
(define n
  (moduleof (abs k type)
            (val up (subr pure ((subr pure (int) int)) k))
            (val run (subr pure (k int) int)))
  (module
    (define-type k (subr pure (int) int))
    (define up (subr pure (k) k) (lambda (f) f))
    (define run (subr pure (k int) int) (lambda (f x) (f x)))))
(+ (with m
     (let* ((run1 run) (r (the (ref k @c) (new (mk (lambda () 1))))))
       (begin (set r (mk (lambda () 2))) (run1 (get r)))))
   (with n (run (up (lambda (x) (+ x 1))) 2)))
