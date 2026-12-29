; Rejected: a walk that does not go down does not say it may not end.
(define-datatypes #:generative
  (tree (leaf int) (node forest))
  (forest (fnil) (fcons tree forest)))
(define walk-it (subr pure (tree) int)
  (letrec
      ((walk (subr pure (tree) int) (lambda (t) (tagcase t (leaf (n) n) (node (f) (walks f)))))
       (walks (subr pure (forest) int) (lambda (f) (walk (node f)))))
    walk))
