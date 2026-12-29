; Rejected: in a module, a walk that rebuilds what it was given.
(define m (module
  (define-datatypes #:generative (tree (leaf int) (node forest))
                                  (forest (fnil) (fcons tree forest)))
  (define walk (subr pure (tree) int) (letrec
    ((w (subr pure (tree) int) (lambda (t) (tagcase t (leaf (n) n) (node (f) (ws f)))))
     (ws (subr pure (forest) int) (lambda (f) (w (node f))))) w))))
