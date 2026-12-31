;; EMBEDDING.md, "Herman and Wand, in FX-26 as it is": a parallel `let` of
;; any number of clauses, one recursive template, in FX-26 as it is.  The
;; empty arm is handed a coercion (no refinement); the clause arm is a
;; `plambda` over the clause's new world (rank 2); inits are code of the
;; use's world, put in the clause's by `weaken`.  Checks; runs to 5.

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

;; Clauses from world `a` to `b`, their inits code of `o`.
(define-datatype rib-rep (rnil-rep unit) (rcons-rep symbol term rib-rep))
(define-generative (rib (o type) (a type) (b type)) rib-rep #:seal up-rib #:unseal down-rib)
;; A coercion the library hands out, reading what it reads.
(define-effect co (read (globals down-code up-code)))
(define* rib-case
  (poly ((o type) (a type) (b type) (t type) (e effect))
    (subr e ((rib o a b)
             (subr e ((subr co ((code b)) (code a))) t)
             (poly ((w type)) (subr e ((binder a w) (code o) (rib o w b)) t)))
          t))
  (plambda ((o type) (a type) (b type) (t type) (e effect))
    (lambda (r nil cons)
      (tagcase ((proj down-rib o a b) r)
        ;; No clauses: `a` is `b`, which only the library knows.
        (rnil-rep (u) (nil (lambda ((c (code b))) ((proj up-code a) ((proj down-code b) c)))))
        (rcons-rep (x i rest)
          ;; The clause's world, existential, is `a` here: the library may.
          ((proj cons a)
           ((proj up-binder a a) x) ((proj up-code o) i) ((proj up-rib o a b) rest)))))))

;; The template's recursion, at a new world each clause; `up` puts code of
;; the use's world into the clause's.
(define-effect ge
  (maxeff co spin
          (read (globals bind c-let down-binder down-rib go rib-case up-binder up-rib weaken))))
(define* go
  (poly ((s type) (s1 type) (a type))
    (subr ge ((rib s a s1) (code s1) (subr ge ((code s)) (code a))) (code a)))
  (plambda ((s type) (s1 type) (a type))
    (lambda (r b up)
      ((proj rib-case s a s1 (code a) ge) r
       (lambda ((eq (subr co ((code s1)) (code a)))) (eq b))
       (plambda ((w type))
         (lambda ((x (binder a w)) (c (code s)) (rest (rib s w s1)))
           (c-let x (up c)
                  ((proj go s s1 w) rest b (lambda ((k (code s))) (weaken x (up k)))))))))))
(define* my-let (poly ((s type) (s1 type)) (subr ge ((rib s s s1) (code s1)) (code s)))
  (plambda ((s type) (s1 type))
    (lambda (r body) ((proj go s s1 s) r body (lambda ((k (code s))) k)))))

;; (my-let ((x1 y) (y1 x)) (+ x1 (+ x1 y1))) with x = 1, y = 2, as the
;; expander would read it, the use's world `unit`, the body's `bool`.
(define clauses (rib unit unit bool)
  ((proj up-rib unit unit bool)
   (rcons-rep 'x1 (var 'y) (rcons-rep 'y1 (var 'x) (rnil-rep #u)))))
(define body (code bool) ((proj up-code bool) (plus (var 'x1) (plus (var 'x1) (var 'y1)))))
(define* env (subr pure (symbol) int) (lambda (y) (if (symbol=? y 'x) 1 (if (symbol=? y 'y) 2 0))))
(run-term ((proj down-code unit) ((proj my-let unit bool) clauses body)) env)
