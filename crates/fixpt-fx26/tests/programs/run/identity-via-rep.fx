;;; `#:identity-via-rep` (`TODO.md` §324): a generative type whose values
;;; compare as its representation's do, as a mapping's keys and by `eqv?`,
;;; wherever the type is seen. At top level, and through a signature that
;;; says so (a file's module: `fixpt-cli/tests/programs/identity-via-rep`).
(define-generative var int #:seal as-var #:unseal var-number #:identity-via-rep)
(define vars (the (mapping var symbol @t) (make-mapping (identity-of var))))
(mapping-set! vars (as-var 3) 'x)
(list (mapping-ref vars (as-var 3) 'none) (mapping-ref vars (as-var 4) 'none))
(define m (the (moduleof (abs t type) (desc %keys-t int) (val t-of (subr pure (int) t)))
               (module (define-generative t int #:seal up #:unseal down #:identity-via-rep)
                       (define t-of (subr pure (int) t) (lambda (n) (up n))))))
(define ts (the (mapping (select m t) int @t) (make-mapping (identity-of (select m t)))))
(mapping-set! ts ((with m t-of) 4) 40)
(mapping-ref ts ((with m t-of) 4) 0)
