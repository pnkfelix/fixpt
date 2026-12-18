;; EMBEDDING.md, "Herman and Wand, in FX-26 as it is": `my-or` against
;; the library of hygiene-lib.fx (repeated below), in FX-26 as it is.  The
;; use's operand names `t`; the template's own `t` is made fresh, so it
;; does not capture it.  Checks; runs to (5 7).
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

;; What the template's callback reads.
;; FX-26 counts each global a call may read, the library's own among them.
(define-effect cb
  (read (globals bind c-ifz c-let c-ref down-binder down-code ifz up-code var weaken)))
(define* my-or (poly ((s type)) (subr (maxeff cb gensym) ((code s) (code s)) (code s)))
  (plambda ((s type))
    (lambda (a b)
      ((proj fresh s (code s) cb)
       (plambda ((s1 type))
         (lambda ((t (binder s s1))) (c-let t a (c-ifz (c-ref t) (c-ref t) (weaken t b)))))))))
;; Two uses, as the expander would make them, in a world `unit`.
(define* env (subr pure (symbol) int) (lambda (y) (if (symbol=? y 't) 7 0)))
(define zero (code unit) ((proj c-lit unit) 0))
(list (run-term ((proj down-code unit) ((proj my-or unit) zero ((proj c-lit unit) 5))) env)
      (run-term ((proj down-code unit)
                 ((proj my-or unit) zero ((proj up-code unit) (var 't))))
                env))
