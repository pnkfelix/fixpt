;; => 7
;; A dependent procedure, bound by `define`, given a global's module of an
;; abstract type, reshaped to its parameter's type: the cells' verifier takes
;; the reshaped module's abstract type as the global's, by name, as a member
;; read from the global has it (`TODO.md` §220).
(define c
  (module (define-generative t int #:seal up-t #:unseal down-t)
          (define seven t (up-t 7))
          (define value (subr pure (t) int) (lambda (x) (down-t x)))))
(define f (lambda ((m (moduleof (abs t type) (val seven t))) (x (select m t))) x))
(with c (value (f c seven)))
