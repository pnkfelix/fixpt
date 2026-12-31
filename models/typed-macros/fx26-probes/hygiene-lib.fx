;; EMBEDDING.md, "Herman and Wand, in FX-26 as it is": the term types as
;; an FX-26 library, no extension.  Worlds are phantom `type`s; inclusion
;; is `weaken`, given the binder that links two worlds; refinement is a
;; coercion the library hands an arm.  Sealing is by convention here (one
;; file, the conversions in reach); a module would keep them inside.
;; Included by the probes that follow (`fixpt check FILE` reads one file,
;; so each repeats it: see `hygiene-my-or.fx`).

;; Object code, and its interpreter.
(define-datatype term (lit int) (var symbol) (bind symbol term term) (ifz term term term)
  (plus term term))
(define-type env-of (subr pure (symbol) int))
(define run-term (subr pure (term env-of) int)
  (letrec ((go (subr pure (term env-of) int)
             (lambda (t env)
               (tagcase t
                 (lit (n) n)
                 (var (x) (env x))
                 (bind (x i b)
                   (let ((v (go i env)))
                     (go b (lambda ((y symbol)) (if (symbol=? y x) v (env y))))))
                 (ifz (c a b) (if (= (go c env) 0) (go b env) (go a env)))
                 (plus (a b) (+ (go a env) (go b env)))))))
    go))

;; Code of a world; a binder from one world to the next.
(define-generative (code (w type)) term #:seal up-code #:unseal down-code)
(define-generative (binder (a type) (b type)) symbol #:seal up-binder #:unseal down-binder)

(define* c-lit (poly ((w type)) (subr pure (int) (code w)))
  (plambda ((w type)) (lambda (n) ((proj up-code w) (lit n)))))
(define* c-ref (poly ((a type) (b type)) (subr pure ((binder a b)) (code b)))
  (plambda ((a type) (b type)) (lambda (x) ((proj up-code b) (var ((proj down-binder a b) x))))))
(define* c-let (poly ((a type) (b type)) (subr pure ((binder a b) (code a) (code b)) (code a)))
  (plambda ((a type) (b type))
    (lambda (x i body)
      ((proj up-code a)
       (bind ((proj down-binder a b) x) ((proj down-code a) i) ((proj down-code b) body))))))
(define* c-ifz (poly ((w type)) (subr pure ((code w) (code w) (code w)) (code w)))
  (plambda ((w type))
    (lambda (c a b)
      ((proj up-code w)
       (ifz ((proj down-code w) c) ((proj down-code w) a) ((proj down-code w) b))))))
;; Inclusion: code of `a` is code of `b`, given the binder from `a` to `b`.
(define* weaken (poly ((a type) (b type)) (subr pure ((binder a b) (code a)) (code b)))
  (plambda ((a type) (b type)) (lambda (x c) ((proj up-code b) ((proj down-code a) c)))))
;; A world and its binder, made new (rank 2).  Making a name is FX-26's
;; `gensym` effect.
(define* fresh (poly ((s type) (t type) (e effect))
                 (subr (maxeff e gensym)
                       ((poly ((w type)) (subr e ((binder s w)) t)))
                       t))
  (plambda ((s type) (t type) (e effect))
    (lambda (k) ((proj k s) ((proj up-binder s s) (gensym "t" 't))))))
