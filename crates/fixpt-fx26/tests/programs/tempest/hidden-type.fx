; Rejected: nor use one a module's type hides: the module's own code names it.
(define m
  (the (moduleof (abs t type) (val c t) (val rd (subr (read @tempest) (t) int)))
       (module
         (define-type t (ref int @tempest))
         (define c t (new 0))
         (define rd (subr (read @tempest) (t) int) (lambda (x) (get x))))))
1
