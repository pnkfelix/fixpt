; Rejected: a template's, not yet.
(define-syntax define-counted
  (macro (_ dvar bvar bvar) defn)
  (syntax-rules
    ((_ n up down)
     (define-generative n int #:seal up #:unseal down #:invariant (x (<= 0 x)) #:witness 3))))
(define-counted t up down)
