#lang racket
;; The macro term types as a library declared in μFX-26 (fx26.rkt), and an
;; expander reading a transformer's μFX-26 type: the "declared" design, to
;; set beside μFX's "built-in" one (fx.rkt, expand.rkt).  EMBEDDING.md,
;; "In the Redex model".
;;
;; The library is declared afresh for the switches in force
;; (`install-library!`), as a program would see it.  Its families:
;;   (code w), covariant;  (form a b);  binders by sort, `binder` (a
;;   value's), `tybinder`, `rgnbinder`, `effbinder`, affine;  descriptions
;;   `(desc-ty w)`, `(desc-rgn w)`, `(desc-eff w)`, covariant;  clause lists
;;   `(rib o a b)` and `(tele a b)`: GADTs (with `refine`), or abstract with
;;   eliminators that hand an arm a Leibniz equality (without).
;; Lemmas: a form that defines nothing is code, and code is such a form.

(require "fx26.rkt")
(provide (all-defined-out))

;; ------------------------------------------------------------ the library

(define (install-library!)
  (reset-world!)
  (declare-family! 'code '(world) '(+))
  (declare-family! 'form '(world world) '(= =))
  (for ([b '(binder tybinder rgnbinder effbinder)])
    (declare-family! b '(world world) '(= =) #:affine #t))
  (for ([d '(desc-ty desc-rgn desc-eff)]) (declare-family! d '(world) '(+)))
  (declare-lemma! '(proves (poly ((w world)) (<= (form w w) (code w)))))
  (declare-lemma! '(proves (poly ((w world)) (<= (code w) (form w w)))))

  ;; Code.
  (define (P name ty proc) (declare-prim! name ty proc))
  (P 'c-lit '(subr pure (int) (code empty)) (λ (n) `(c-lit ,n)))
  (P 'c-bool '(subr pure (bool) (code empty)) (λ (b) `(c-lit ,b)))
  ;; A reference names its binder; it does not bind it: a borrow.
  (P 'c-ref '(poly ((a world) (b world (above a))) (subr pure ((borrow (binder a b))) (code b)))
     (λ (x) `(c-ref ,x)))
  (P 'c-let '(poly ((a world) (b world (above a)))
               (subr pure ((binder a b) (code a) (code b)) (code a)))
     (λ (x i b) `(c-let ,x ,i ,b)))
  (P 'c-if '(poly ((w world)) (subr pure ((code w) (code w) (code w)) (code w)))
     (λ (c a b) `(c-if ,c ,a ,b)))
  (P 'c-plus '(poly ((w world)) (subr pure ((code w) (code w)) (code w))) (λ (a b) `(c-plus ,a ,b)))
  (P 'c-less '(poly ((w world)) (subr pure ((code w) (code w)) (code w))) (λ (a b) `(c-less ,a ,b)))
  (P 'c-app '(poly ((w world)) (subr pure ((code w) (code w)) (code w))) (λ (f a) `(c-app ,f ,a)))
  (P 'c-define '(poly ((a world) (b world (above a))) (subr pure ((binder a b) (code a)) (form a b)))
     (λ (x e) `(c-define ,x ,e)))
  (P 'c-seq '(poly ((a world) (b world (above a)) (c world (above b)))
               (subr pure ((form a b) (form b c)) (form a c)))
     (λ (f g) `(c-seq ,f ,g)))
  (P 'c-block '(poly ((a world) (b world (above a))) (subr pure ((form a b)) (code a)))
     (λ (f) `(c-block ,f)))
  ;; A world and its binder, made new: rank 2, as `handle` makes a region.
  (for ([fr '(fresh fresh-ty fresh-rgn fresh-eff)] [b '(binder tybinder rgnbinder effbinder)])
    (P fr `(poly ((s world) (t type) (e effect))
             (subr e ((poly ((w world (above s))) (subr e ((,b s w)) t))) t))
       (λ (k) (apply-val (inst-val k) (list `(bnd ,(fresh-name 't)))))))

  ;; Descriptions, and binders of them in code.
  (P 'c-λ '(poly ((a world) (b world (above a))) (subr pure ((binder a b) (desc-ty a) (code b)) (code a)))
     (λ (x d b) `(c-λ ,x ,d ,b)))
  (for ([name '(c-Λ-ty c-Λ-rgn c-Λ-eff c-letregion)]
        [b '(tybinder rgnbinder effbinder rgnbinder)]
        [k '(type region effect #f)])
    (P name `(poly ((a world) (c world (above a))) (subr pure ((,b a c) (code c)) (code a)))
       (if k (λ (x body) `(c-Λ ,k ,x ,body)) (λ (x body) `(c-letregion ,x ,body)))))
  (P 'c-new '(poly ((w world)) (subr pure ((desc-rgn w) (code w)) (code w))) (λ (d a) `(c-new ,d ,a)))
  (P 'c-get '(poly ((w world)) (subr pure ((code w)) (code w))) (λ (a) `(c-get ,a)))
  (for ([name '(c-inst-ty c-inst-rgn c-inst-eff)] [d '(desc-ty desc-rgn desc-eff)])
    (P name `(poly ((w world)) (subr pure ((code w) (,d w)) (code w))) (λ (a x) `(c-inst ,a ,x))))
  (for ([name '(d-ref-ty d-ref-rgn d-ref-eff)]
        [b '(tybinder rgnbinder effbinder)] [d '(desc-ty desc-rgn desc-eff)])
    (P name `(poly ((a world) (c world (above a))) (subr pure ((borrow (,b a c))) (,d c)))
       (λ (x) `(d-ref ,x))))
  (P 'd-int '(desc-ty empty) '(d-int))
  (P 'd-bool '(desc-ty empty) '(d-bool))
  (P 'd-pure '(desc-eff empty) '(d-pure))
  (P 'd-io '(desc-eff empty) '(d-io))
  (P 'd-box '(poly ((w world)) (subr pure ((desc-rgn w) (desc-ty w)) (desc-ty w)))
     (λ (r t) `(d-box ,r ,t)))
  (P 'd-arrow '(poly ((w world)) (subr pure ((desc-ty w) (desc-eff w) (desc-ty w)) (desc-ty w)))
     (λ (a e r) `(d-arrow ,a ,e ,r)))

  ;; Clause lists.
  (cond
    [(on? 'refine)
     (declare-gadt! 'rib '(world world world) '(= = =)
       '((rnil ((o world) (a world)) () => (rib o a a))
         (rcons ((o world) (a world) (w world (above a)) (b world))
                ((binder a w) (code o) (rib o w b)) => (rib o a b))))
     (declare-gadt! 'tele '(world world) '(= =)
       '((tnil ((a world)) () => (tele a a))
         (tcons ((a world) (w world (above a)) (b world))
                ((binder a w) (code a) (tele w b)) => (tele a b))))]
    [else
     (declare-family! 'rib '(world world world) '(= = =))
     (declare-family! 'tele '(world world) '(= =))
     (P 'rnil '(poly ((o world) (a world)) (subr pure () (rib o a a))) (λ () '(con rnil)))
     (P 'rcons '(poly ((o world) (a world) (w world (above a)) (b world))
                  (subr pure ((binder a w) (code o) (rib o w b)) (rib o a b)))
        (λ (x c r) `(con rcons ,x ,c ,r)))
     (P 'tnil '(poly ((a world)) (subr pure () (tele a a))) (λ () '(con tnil)))
     (P 'tcons '(poly ((a world) (w world (above a)) (b world))
                  (subr pure ((binder a w) (code a) (tele w b)) (tele a b)))
        (λ (x c r) `(con tcons ,x ,c ,r)))])
  (for ([fam '(rib tele)]) (hash-set! families fam (struct-copy family (hash-ref families fam) [affine? #t])))
  (install-layer3!)
  ;; Without refinement: an eliminator whose empty arm is given a Leibniz
  ;; equality, and whose other arm is a `plambda` over the new world.
  (P 'rib-case '(poly ((o world) (a world) (b world) (t type))
                  (subr pure ((rib o a b)
                              (subr pure ((poly ((f (=> (world) type))) (subr pure ((f b)) (f a)))) t)
                              (poly ((w world (above a)))
                                (subr pure ((binder a w) (code o) (rib o w b)) t)))
                        t))
     (λ (r nil cons)
       (match r
         [`(con rnil) (apply-val nil (list (pclosure-id)))]
         [`(con rcons ,x ,c ,rest) (apply-val (inst-val cons) (list x c rest))])))
  (P 'tele-case '(poly ((a world) (b world) (t type))
                   (subr pure ((tele a b)
                               (subr pure ((poly ((f (=> (world) type))) (subr pure ((f b)) (f a)))) t)
                               (poly ((w world (above a)))
                                 (subr pure ((binder a w) (code a) (tele w b)) t)))
                         t))
     (λ (r nil cons)
       (match r
         [`(con tnil) (apply-val nil (list (pclosure-id)))]
         [`(con tcons ,x ,c ,rest) (apply-val (inst-val cons) (list x c rest))]))))

(define (install-layer3!)
  (define (P name ty proc) (declare-prim! name ty proc))
  ;; Object type, region and effect variables, named by the world their
  ;; binder made.
  (declare-family! 'tvar '(world) '(=) #:names-world #t)
  (declare-family! 'rvar '(world) '(=) #:result 'region #:names-world #t)
  (declare-family! 'evar '(world) '(=) #:result 'effect #:names-world #t)
  (declare-family! 'tbinder '(world world type) '(= = =) #:affine #t)
  (declare-family! 'tdesc '(type) '(=))
  (declare-family! 'tdesc-rgn '(world region) '(+ =))
  ;; Typed code: of a world, an object type, an effect at most.  Its
  ;; constructors are polymorphic in the world and the effect, so that a
  ;; refined arm never mistakes subsumption for a different constructor.
  (define tcode-cons
    '((tlit ((w world) (e effect)) (int) => (tcode w int e))
      (tbool ((w world) (e effect)) (bool) => (tcode w bool e))
      (tplus ((w world) (e effect)) ((tcode w int e) (tcode w int e)) => (tcode w int e))
      (tless ((w world) (e effect)) ((tcode w int e) (tcode w int e)) => (tcode w bool e))
      (tif ((w world) (t type) (e effect)) ((tcode w bool e) (tcode w t e) (tcode w t e)) => (tcode w t e))
      (tapp ((w world) (a type) (t type) (e effect)) ((tcode w (subr e (a) t) e) (tcode w a e))
            => (tcode w t e))))
  (cond
    [(on? 'refine) (declare-gadt! 'tcode '(world type effect) '(+ = +) tcode-cons)]
    [else
     (declare-family! 'tcode '(world type effect) '(+ = +))
     (for ([c tcode-cons])
       (match-define `(,tag ,bds ,fields => ,res) c)
       (P tag `(poly ,bds (subr pure ,fields ,res)) (λ args `(con ,tag ,@args))))])
  (hash-set! families 'tcode (struct-copy family (hash-ref families 'tcode) [scoped (cons 1 0)]))
  (declare-lemma! '(proves (poly ((w world) (t type) (e effect)) (<= (tcode w t e) (code w)))))
  ;; Typed binders, and code that binds.
  (P 't-ref '(poly ((a world) (b world (above a)) (t type))
               (subr pure ((borrow (tbinder a b t))) (tcode b t pure)))
     (λ (x) `(c-ref ,x)))
  (P 't-let '(poly ((a world) (b world (above a)) (t type) (u type) (e effect))
               (subr pure ((tbinder a b t) (tcode a t e) (tcode b u e)) (tcode a u e)))
     (λ (x i b) `(c-let ,x ,i ,b)))
  (P 'fresh-t '(poly ((s world) (t0 type) (r type) (e effect))
                 (subr e ((poly ((w world (above s))) (subr e ((tbinder s w t0)) r))) r))
     (λ (k) (apply-val (inst-val k) (list `(bnd ,(fresh-name 't))))))
  (P 't-λ '(poly ((a world) (b world (above a)) (t type) (u type) (e effect))
             (subr pure ((tbinder a b t) (tdesc t) (tcode b u e)) (tcode a (subr e (t) u) pure)))
     (λ (x d b) `(c-λ ,x ,d ,b)))
  (P 'd-int-t '(tdesc int) '(d-int))
  (P 'd-ref-tt '(poly ((a world) (b world (above a))) (subr pure ((borrow (tybinder a b))) (tdesc (tvar b))))
     (λ (x) `(d-ref ,x)))
  (P 'd-ref-rt '(poly ((a world) (b world (above a)))
                  (subr pure ((borrow (rgnbinder a b))) (tdesc-rgn b (rvar b))))
     (λ (x) `(d-ref ,x)))
  ;; A Λ: its body's type is a function of the variable, said by `proj`
  ;; (first-order inference cannot find `f`).
  (P 't-Λ '(poly ((a world) (b world (above a)) (f (=> (type) type)))
             (subr pure ((tybinder a b) (tcode b (f (tvar b)) pure)) (tcode a (poly ((x type)) (f x)) pure)))
     (λ (x body) `(c-Λ type ,x ,body)))
  (P 't-letregion '(poly ((a world) (b world (above a)) (t type) (e effect))
                     (subr pure ((rgnbinder a b) (tcode b t e)) (tcode a t e)))
     (λ (x body) `(c-letregion ,x ,body)))
  (P 't-new '(poly ((w world) (r region) (t type) (e effect))
               (subr pure ((tdesc-rgn w r) (tcode w t e)) (tcode w (box r t) e)))
     (λ (d a) `(c-new ,d ,a)))
  (P 't-get '(poly ((w world) (r region) (t type) (e effect))
               (subr pure ((tcode w (box r t) e)) (tcode w t e)))
     (λ (a) `(c-get ,a))))

;; The identity, as a Leibniz equality's value.
(define (pclosure-id) (λ (x) x))

(define name-count 0)
(define (fresh-name base)
  (set! name-count (add1 name-count))
  (string->symbol (format "~a#~a" base name-count)))

;; ------------------------------------------------------------ the expander

(struct macro (type value def-env) #:transparent)

;; A signature as μFX-26 checks it: evidence `(has W x)` is a `(code W)`
;; the expander fills (a labelled parameter), a keyword `(kw x)` a `unit`.
(define (unlabel T)
  (match T
    [`(has ,W ,_) `(code ,W)]
    [`(kw ,_) 'unit]
    [(? list?) (map unlabel T)]
    [_ T]))

(define rename-count 0)
(define (rename x)
  (set! rename-count (add1 rename-count))
  (string->symbol (format "~a.~a" x rename-count)))

;; A transformer's type: worlds, then a procedure of parameters.
(define (macro-shape m T)
  (define (fail why) (error 'define-syntax "`~a`: ~a, in ~s" m why T))
  (match T
    [`(poly ,bds (subr pure ,Ps ,R))
     (define ws (for/list ([b bds] #:when (eq? (second b) 'world)) (first b)))
     (when (null? ws) (fail "no world for the use"))
     (values bds Ps R)]
    [`(poly ,_ (subr ,E . ,_)) (fail "a transformer that is not pure")]
    [_ (fail "not a procedure over worlds")]))

(define (link-of P)
  (match P
    [`(,(or 'binder 'tybinder 'rgnbinder 'effbinder) ,a ,b) (cons (list a) b)]
    [`(tbinder ,a ,b ,_) (cons (list a) b)]
    [`(rib ,o ,a ,b) (cons (list o a) b)]
    [`(tele ,a ,b) (cons (list a) b)]
    [_ #f]))

;; A use's names, renamed; a description's.
(define (expand-desc d env)
  (match d
    [(? symbol? x) (cond [(assq x env) => cdr] [else x])]
    [`(,(and q (or 'poly 'dlambda)) ,bds ,B)
     (define new (map (λ (b) (cons (first b) (rename (first b)))) bds))
     `(,q ,(map (λ (b n) (cons (cdr n) (cdr b))) bds new) ,(expand-desc B (append (reverse new) env)))]
    [(? list?) (map (λ (x) (expand-desc x env)) d)]
    [_ d]))

(define (expand e env macros)
  (match e
    [(? symbol? x) (cond [(assq x env) => cdr] [else x])]
    [`(lambda ,ps ,body)
     (define new (map (λ (p) (cons (first p) (rename (first p)))) ps))
     `(lambda ,(map (λ (p n) (list (cdr n) (expand-desc (second p) env))) ps new)
        ,(expand body (append (reverse new) env) macros))]
    [`(plambda ,bds ,body)
     (define new (map (λ (b) (cons (first b) (rename (first b)))) bds))
     `(plambda ,(map (λ (b n) (cons (cdr n) (cdr b))) bds new)
        ,(expand body (append (reverse new) env) macros))]
    [`(letregion (,r) ,body)
     (define r2 (rename r))
     `(letregion (,r2) ,(expand body (cons (cons r r2) env) macros))]
    [`(let ((,x ,e1)) ,body)
     (define x2 (rename x))
     `(let ((,x2 ,(expand e1 env macros))) ,(expand body (cons (cons x x2) env) macros))]
    [`(proj ,e1 . ,As) `(proj ,(expand e1 env macros) ,@(map (λ (A) (expand-desc A env)) As))]
    [`(new ,R ,e1) `(new ,(expand-desc R env) ,(expand e1 env macros))]
    [`(the ,D ,e1) `(the ,(expand-desc D env) ,(expand e1 env macros))]
    [`(seq . ,forms) (let-values ([(out _) (expand-seq forms env macros)]) `(seq . ,out))]
    [`(block ,e1) `(block ,(expand e1 env macros))]
    [`(define . ,_) (expand `(seq ,e) env macros)]
    [`(,m . ,args)
     #:when (and (symbol? m) (not (assq m env)) (hash-ref macros m #f))
     (let-values ([(out _) (expand-use m args env macros)]) out)]
    [(? list?) (map (λ (s) (expand s env macros)) e)]
    [_ e]))

(define (expand-seq forms env macros)
  (for/fold ([out '()] [env env] #:result (values (reverse out) env)) ([f forms])
    (match f
      [`(define-syntax ,m ,T (syntax-rules ,lits ,rule))
       (define-values (T2 t) (elaborate m T lits rule))
       (define-macro! m T2 t macros env)
       (values out env)]
      [`(define-syntax ,m ,T ,t) (define-macro! m T t macros env) (values out env)]
      [`(define ,x ,e1)
       (define x2 (rename x))
       (values (cons `(define ,x2 ,(expand e1 env macros)) out) (cons (cons x x2) env))]
      [`(seq . ,inner)
       (define-values (o env2) (expand-seq inner env macros))
       (values (cons `(seq . ,o) out) env2)]
      [`(,m . ,args)
       #:when (and (symbol? m) (not (assq m env)) (hash-ref macros m #f))
       (define-values (o exports) (expand-use m args env macros))
       (values (cons o out) (append exports env))]
      [_ (values (cons (expand f env macros) out) env)])))

;; Checked by μFX-26 against its type, at its definition.
(define (define-macro! m T t macros env)
  (define r (with-handlers ([exn:type? (λ (x) (error 'define-syntax "`~a`: ~a" m (exn-message x)))])
              (kind-of '() (unlabel T))
              (tc '() t (unlabel T))))
  (for ([P (match T [`(poly ,_ (subr ,_ ,Ps ,_)) Ps] [_ '()])])
    (match P
      [`(has ,_ ,x) (unless (assq x env)
                      (error 'define-syntax "`~a`: names `~a`, which is not defined where `~a` is" m x m))]
      [_ (void)]))
  (unless (eq? (second r) 'pure) (error 'define-syntax "`~a`: its transformer is not pure" m))
  (macro-shape m T)
  (hash-set! macros m (macro T (run t) env)))

(define (expand-use m args env macros)
  (match-define (macro T v def-env) (hash-ref macros m))
  (define-values (bds Ps0 R) (macro-shape m T))
  ;; Evidence takes no operand.
  (define Ps (filter (λ (P) (not (match P [`(has ,_ ,_) #t] [_ #f]))) Ps0))
  (unless (= (length Ps) (length args))
    (error 'expand "`~a` takes ~a operands, given ~a" m (length Ps) (length args)))
  (define (resolve x env) (cond [(assq x env) => cdr] [else x]))
  (define w0 (first (first bds)))
  (define worlds (make-hasheq (list (cons w0 env) (cons 'empty '()))))
  (define vals (make-vector (length Ps) #f))
  (define (name-of a)
    (unless (symbol? a) (error 'expand "`~a`: ~s is where a name goes" m a))
    (rename a))
  (define (clauses-of a)
    (match a
      [`((,(? symbol? xs) ,es) ...) (map list xs es)]
      [_ (error 'expand "`~a`: ~s is where clauses go" m a)]))
  (let loop ([todo (for/list ([P Ps] [a args] [i (in-naturals)] #:when (link-of P)) (list P a i))])
    (unless (null? todo)
      (define-values (ready rest)
        (partition (λ (t) (andmap (λ (w) (hash-has-key? worlds w)) (car (link-of (first t))))) todo))
      (when (null? ready) (error 'expand "`~a`: a binder no world reaches" m))
      (for ([t ready])
        (match-define (list P a i) t)
        (match P
          [(or `(,(or 'binder 'tybinder 'rgnbinder 'effbinder) ,w1 ,w2) `(tbinder ,w1 ,w2 ,_))
           (define a2 (name-of a))
           (hash-set! worlds w2 (cons (cons a a2) (hash-ref worlds w1)))
           (vector-set! vals i `(bnd ,a2))]
          [`(rib ,w0 ,w1 ,w2)
           (define-values (env2 cs)
             (for/fold ([env2 (hash-ref worlds w1)] [cs '()]) ([c (clauses-of a)])
               (define x2 (name-of (first c)))
               (values (cons (cons (first c) x2) env2)
                       (cons (list `(bnd ,x2) `(quoted ,(expand (second c) (hash-ref worlds w0) macros))) cs))))
           (hash-set! worlds w2 env2)
           (vector-set! vals i (for/fold ([r '(con rnil)]) ([c cs]) `(con rcons ,@c ,r)))]
          [`(tele ,w1 ,w2)
           (define-values (env2 cs)
             (for/fold ([env2 (hash-ref worlds w1)] [cs '()]) ([c (clauses-of a)])
               (define x2 (name-of (first c)))
               (values (cons (cons (first c) x2) env2)
                       (cons (list `(bnd ,x2) `(quoted ,(expand (second c) env2 macros))) cs))))
           (hash-set! worlds w2 env2)
           (vector-set! vals i (for/fold ([r '(con tnil)]) ([c cs]) `(con tcons ,@c ,r)))]))
      (loop rest)))
  (for ([P Ps] [a args] [i (in-naturals)])
    (match P
      [`(kw ,k)
       (unless (and (symbol? a) (eq? a k) (eq? (resolve a env) (resolve k def-env)))
         (error 'expand "`~a`: ~s is where the keyword `~a` goes" m a k))
       (vector-set! vals i 'unit)]
      [`(code ,w) (vector-set! vals i `(quoted ,(expand a (hash-ref worlds w) macros)))]
      ;; Typed code a template can take apart.
      [`(tcode ,w ,_ ,_) (vector-set! vals i (exp->tcode (expand a (hash-ref worlds w) macros)))]
      [`(tdesc ,_) (vector-set! vals i `(quoted ,(expand-desc a (hash-ref worlds w0))))]
      [`(,(or 'desc-ty 'desc-rgn 'desc-eff) ,w) (vector-set! vals i `(quoted ,(expand-desc a (hash-ref worlds w))))]
      [_ (void)]))
  (define all-vals
    (let loop ([Ps0 Ps0] [vs (vector->list vals)])
      (match Ps0
        ['() '()]
        [(cons `(has ,_ ,x) rest) (cons `(quoted ,(resolve x def-env)) (loop rest vs))]
        [(cons _ rest) (cons (car vs) (loop rest (cdr vs)))])))
  (define out (code->exp (apply-val (inst-val v) all-vals)))
  (define exports
    (match R
      [`(form ,_ ,wn) (let ([all (hash-ref worlds wn)]) (take all (- (length all) (length env))))]
      [_ '()]))
  (values out exports))

;; ------------------------------------------------------------ syntax-rules

;; A `syntax-rules` macro of one rule, elaborated into calls of the library
;; (as expand.rkt's `elaborate` makes μFX's constructors), then checked by
;; μFX-26 as any transformer.  The template's own binders are `fresh`'s,
;; each a `proj` and a `plambda` (rank 2: nothing infers them).  A free
;; identifier is evidence, `(has w0 x)`, added to the signature.  Layer 2
;; only: a typed template's temporaries would need their types said.
(define elab-count 0)
(define (elab-name base)
  (set! elab-count (add1 elab-count))
  (string->symbol (format "~a%~a" base elab-count)))

(define (elaborate m T lits rule)
  (define (fail fmt . args) (error 'define-syntax "`~a`: ~a" m (apply format fmt args)))
  (match-define `(poly ,bds (subr pure ,Ps ,R)) T)
  (define w0 (first (first bds)))
  (match-define `((,_ . ,pats) ,tmpl) rule)
  (unless (= (length pats) (length Ps))
    (fail "its pattern has ~a operands, its signature ~a" (length pats) (length Ps)))
  (define params
    (for/list ([p pats] [P Ps])
      (match P
        [`(kw ,k) (unless (and (eq? p k) (memq k lits)) (fail "~s is where the keyword `~a` goes" p k))
                  (list (elab-name 'kw) P)]
        [_ (list p P)])))
  (define pvars (for/hasheq ([p params]) (values (first p) (second p))))
  (define has (make-hasheq))
  (define (pbinder x)
    (match (hash-ref pvars x #f)
      [(and P `(,(or 'binder 'tybinder 'rgnbinder 'effbinder) ,_ ,w2)) P]
      [_ #f]))
  ;; A template's own binder of a sort: `fresh` at world `cur`.
  (define (own fr cur k)
    (define x2 (elab-name 'x))
    (define w (elab-name 'w))
    `((proj ,fr ,cur (code ,cur) pure)
      (plambda ((,w world (above ,cur))) (lambda (,x2) ,(k x2 w)))))
  (define (desc d tb)
    (match d
      ['int 'd-int] ['bool 'd-bool] ['pure 'd-pure] ['io 'd-io]
      [(? symbol? x)
       (match (or (hash-ref tb x #f) (pbinder x))
         [`(tybinder . ,_) `(d-ref-ty ,(rn x tb))]
         [`(rgnbinder . ,_) `(d-ref-rgn ,(rn x tb))]
         [`(effbinder . ,_) `(d-ref-eff ,(rn x tb))]
         [_ (match (hash-ref pvars x #f)
              [`(,(or 'desc-ty 'desc-rgn 'desc-eff) ,_) x]
              [_ (fail "`~a` is not a type here" x)])])]
      [`(box ,r ,t) `(d-box ,(desc r tb) ,(desc t tb))]
      [`(subr ,e (,a) ,r) `(d-arrow ,(desc a tb) ,(desc e tb) ,(desc r tb))]
      [_ (fail "cannot elaborate the type ~s" d)]))
  ;; tb: the template's own binders, name to (sort . renamed).
  (define (rn x tb) (match (hash-ref tb x #f) [(cons _ x2) x2] [#f x]))
  (define (el e cur tb)
    ;; x a pattern binder of family `fam`, or one of the template's own.
    (define (bind x fam fr k)
      (match (pbinder x)
        [(and P `(,(== fam) ,_ ,w2)) (k x w2 tb)]
        [(? pair? P) (fail "`~a` is a ~s, not a ~a" x P fam)]
        [#f (own fr cur (λ (x2 w) (k x2 w (hash-set tb x (cons fam x2)))))]))
    (match e
      [(? exact-integer?) `(c-lit ,e)]
      [(? boolean?) `(c-bool ,e)]
      [(? symbol? x)
       (cond [(hash-ref tb x #f) `(c-ref ,(rn x tb))]
             [(hash-ref pvars x #f)
              => (λ (P) (match P
                          [`(binder . ,_) `(c-ref ,x)]
                          [`(code . ,_) x]
                          [_ (fail "`~a` is not an expression here" x)]))]
             [else (hash-ref! has x (λ () (elab-name 'has)))])]
      [`(+ ,a ,b) `(c-plus ,(el a cur tb) ,(el b cur tb))]
      [`(< ,a ,b) `(c-less ,(el a cur tb) ,(el b cur tb))]
      [`(if ,c ,a ,b) `(c-if ,(el c cur tb) ,(el a cur tb) ,(el b cur tb))]
      [`(let ((,x ,init)) ,b)
       (define init2 (el init cur tb))
       (bind x 'binder 'fresh (λ (x2 w2 tb) `(c-let ,x2 ,init2 ,(el b w2 tb))))]
      [`(lambda ((,x ,t)) ,b)
       (define d (desc t tb))
       (bind x 'binder 'fresh (λ (x2 w2 tb) `(c-λ ,x2 ,d ,(el b w2 tb))))]
      [`(plambda ((,a type)) ,b) (bind a 'tybinder 'fresh-ty (λ (x2 w2 tb) `(c-Λ-ty ,x2 ,(el b w2 tb))))]
      [`(letregion (,r) ,b) (bind r 'rgnbinder 'fresh-rgn (λ (x2 w2 tb) `(c-letregion ,x2 ,(el b w2 tb))))]
      [`(new ,r ,a) `(c-new ,(desc r tb) ,(el a cur tb))]
      [`(get ,a) `(c-get ,(el a cur tb))]
      [`(block ,f) `(c-block ,(first (el-form f cur tb)))]
      [`(,(or 'seq 'define) . ,_) (first (el-form e cur tb))]
      [`(,f ,a) `(c-app ,(el f cur tb) ,(el a cur tb))]
      [_ (fail "cannot elaborate ~s" e)]))
  (define (el-form f cur tb)
    (match f
      [`(define ,x ,e1)
       (match (pbinder x)
         [`(binder ,_ ,w2) (list `(c-define ,x ,(el e1 cur tb)) w2)]
         [_ (fail "a template defines `~a`, which is not the use's" x)])]
      [`(seq ,f1) (el-form f1 cur tb)]
      [`(seq ,f1 . ,rest)
       (match-define (list a w1) (el-form f1 cur tb))
       (match-define (list b w2) (el-form `(seq . ,rest) w1 tb))
       (list `(c-seq ,a ,b) w2)]
      [_ (list (el f cur tb) cur)]))
  (define body (el tmpl w0 (hash)))
  (define has-params (for/list ([(x h) has]) (list h `(has ,w0 ,x))))
  (values `(poly ,bds (subr pure ,(append Ps (map second has-params)) ,R))
          `(plambda ,bds (lambda ,(map first (append params has-params)) ,body))))

;; An operand made typed code's constructors: literals, `+`, `<`, `if`, a
;; call of one argument; anything else a leaf, opaque.
(define keywords '(lambda plambda proj let seq block define print new get letregion if + < the tuple))
(define (exp->tcode e)
  (match e
    [(? exact-integer? n) `(con tlit ,n)]
    [(? boolean? b) `(con tbool ,b)]
    [`(+ ,a ,b) `(con tplus ,(exp->tcode a) ,(exp->tcode b))]
    [`(< ,a ,b) `(con tless ,(exp->tcode a) ,(exp->tcode b))]
    [`(if ,c ,a ,b) `(con tif ,(exp->tcode c) ,(exp->tcode a) ,(exp->tcode b))]
    [`(,f ,a) #:when (not (memq f keywords)) `(con tapp ,(exp->tcode f) ,(exp->tcode a))]
    [_ `(quoted ,e)]))

;; Code made a μFX-26 term.
(define (code->exp c)
  (match c
    [`(c-lit ,n) n]
    [`(c-ref (bnd ,x)) x]
    [`(c-let (bnd ,x) ,a ,b) `(let ((,x ,(code->exp a))) ,(code->exp b))]
    [`(c-if ,a ,b ,c) `(if ,(code->exp a) ,(code->exp b) ,(code->exp c))]
    [`(c-plus ,a ,b) `(+ ,(code->exp a) ,(code->exp b))]
    [`(c-less ,a ,b) `(< ,(code->exp a) ,(code->exp b))]
    [`(c-app ,f ,a) `(,(code->exp f) ,(code->exp a))]
    [`(c-define (bnd ,x) ,a) `(define ,x ,(code->exp a))]
    [`(c-seq ,a ,b) `(seq ,(code->exp a) ,(code->exp b))]
    [`(c-block ,a) `(block ,(code->exp a))]
    [`(c-λ (bnd ,x) ,d ,b) `(lambda ((,x ,(code->exp d))) ,(code->exp b))]
    [`(c-Λ ,k (bnd ,a) ,b) `(plambda ((,a ,k)) ,(code->exp b))]
    [`(c-letregion (bnd ,r) ,b) `(letregion (,r) ,(code->exp b))]
    [`(c-new ,d ,a) `(new ,(code->exp d) ,(code->exp a))]
    [`(c-get ,a) `(get ,(code->exp a))]
    [`(c-inst ,a ,d) `(proj ,(code->exp a) ,(code->exp d))]
    [`(d-ref (bnd ,x)) x]
    ['(d-int) 'int] ['(d-bool) 'bool] ['(d-pure) 'pure] ['(d-io) 'io]
    [`(d-box ,r ,t) `(box ,(code->exp r) ,(code->exp t))]
    [`(d-arrow ,a ,e ,r) `(subr ,(code->exp e) (,(code->exp a)) ,(code->exp r))]
    [`(quoted ,e) e]
    [`(con tlit ,n) n]
    [`(con tbool ,b) b]
    [`(con tplus ,a ,b) `(+ ,(code->exp a) ,(code->exp b))]
    [`(con tless ,a ,b) `(< ,(code->exp a) ,(code->exp b))]
    [`(con tif ,c ,a ,b) `(if ,(code->exp c) ,(code->exp a) ,(code->exp b))]
    [`(con tapp ,f ,a) `(,(code->exp f) ,(code->exp a))]
    [_ (error 'code->exp "not code: ~s" c)]))

;; A `seq` in a `seq`'s place spliced in, for running.
(define (flatten-seqs e)
  (match e
    [`(seq . ,es)
     `(seq . ,(append* (for/list ([f es]) (match (flatten-seqs f) [`(seq . ,in) in] [g (list g)]))))]
    [(? list?) (map flatten-seqs e)]
    [_ e]))

;; A program: expanded, checked by μFX-26, run.
(define (go26 p)
  (install-library!)
  (define e (expand p '() (make-hasheq)))
  (define t (with-handlers ([exn:type? (λ (x) (error 'go "the expansion does not check: ~a: ~s" (exn-message x) e))])
              (type-of e)))
  (list (first t) (run (flatten-seqs e)) e))
