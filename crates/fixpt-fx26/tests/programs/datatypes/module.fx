; Accepted: a group in a module, walked inside it; outside, the types are
; abstract, made by the constructors the module gives.
(define m
  (module
    (define-datatypes #:generative
      (tree (leaf int) (node forest))
      (forest (fnil) (fcons tree forest)))
    (define-rec
      (sum-tree (subr pure (tree) int)
        (lambda (t) (tagcase t (leaf (n) n) (node (f) (sum-forest f)))))
      (sum-forest (subr pure (forest) int)
        (lambda (f) (tagcase f (fnil () 0)
                      (fcons (t more) (+ (sum-tree t) (sum-forest more)))))))))
(with m (sum-tree (node (fcons (leaf 1) (fcons (leaf 41) (fnil))))))
