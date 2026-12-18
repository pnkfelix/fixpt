#lang racket
;; μFX-26: a model of FX-26's type system as it is (docs/fx26.md), the part
;; a library of macro term types would touch, with the extensions
;; EMBEDDING.md names as switches.  The user's "Maybe incorporate the
;; current type system into your Redex model, so that the conversation is
;; concrete", 2026-12-17.
;;
;; What it has, from FX-26:
;;   kinds `type`, `region`, `effect`, arrow kinds `(=> (k ...) k)`;
;;   `poly` with binders, bounded effect binders `(e effect (within E))`,
;;     compared by F<:'s rule; `plambda`, `proj`; rank 2 (a parameter of
;;     `poly` type); first-order inference of a direct call's binders, none
;;     through a `poly` argument ("use `proj`");
;;   `dlambda`, application and beta; `define-type` aliases;
;;   families (generative types, abstract to the program) with declared
;;     variance; lemmas, `(proves (poly (b ...) (<= A B)))`, used implicitly;
;;   effects as sets with `maxeff`, `pure` below and `io` above;
;;   `sumof`, `tupleof`, `box` at a region, `letregion`;
;;   a `seq`'s definitions in scope for what follows (definitions as an
;;     effect, as μFX has it).
;;
;; The switches (`current-switches`), each off by default:
;;   world      a kind `world`, a constant `empty` below every world, and
;;              bounds `(s1 world (above s))`: inclusion is subtyping.
;;              Off, `world` is `type` and bounds are ignored.
;;   affine     families declared affine are used at most once on a path;
;;              a parameter `(borrow D)` does not consume.
;;   refine     N4: `define-gadt`'s constructors state result types, and
;;              `tagcase` refines a rigid index in an arm.
;;   scoped     a family may say that a type argument names only the
;;              worlds below a world argument (EMBEDDING.md, entry 11).
;; and one that reproduces a fault of FX-26 today:
;;   rank2-arrow-today  a parameter's `poly` over an arrow-kinded binder is
;;              dropped, as both checkers do (fx26-probes/rank2-arrow.fx).
;;
;; The grammar is a Redex language; the checker is Racket functions over
;; its terms (a bidirectional checker with inference, bounds, lemmas and
;; switches is clearer so than as judgment rules), and so is the evaluator.

(require redex/reduction-semantics)
(provide (all-defined-out))

(define-language FX26
  (k ::= type region effect world (=> (k ...) k))
  (bd ::= (x k) (x effect (within D)) (x world (above D ...)))
  (D ::= x int bool unit symbol empty heap pure io
     (subr D (P ...) D) (poly (bd ...) D) (maxeff D ...)
     (box D D) (sumof (x D) ...) (tupleof D ...)
     (dlambda ((x k) ...) D) (D D ...) (proves D) (<= D D))
  (P ::= D (borrow D))
  (e ::= n b unit (quote x) x
     (lambda (pm ...) e) (plambda (bd ...) e) (proj e D ...)
     (if e e e) (op e e) (print e)
     (let ((x e)) e) (seq f ... e) (block e)
     (letregion (x) e) (new D e) (get e)
     (tuple e ...) (tref e n) (sum x e) (tagcase e (x (x ...) e) ... (else e))
     (the D e) (fix (x D) e) (e e ...))
  (pm ::= x (x D))
  (f ::= (define x e) (define x D e))
  (op ::= + <)
  (n ::= integer) (b ::= boolean)
  (x ::= variable-not-otherwise-mentioned))

;; ------------------------------------------------------------ switches

(define current-switches (make-parameter '()))
(define (on? s) (and (memq s (current-switches)) #t))
(define (with-switches ss thunk) (parameterize ([current-switches ss]) (thunk)))

;; ------------------------------------------------------------ the world: families, aliases, lemmas, primitives

;; A family: its parameters' kinds and variances (+ - =), whether its
;; values are affine, and, if `scoped`, which type argument names only
;; the worlds below which world argument: (type-index . world-index).
;; Its result's kind is `result`; `names-world?` marks one that names a
;; world's variable, `(tvar w)`, for `scoped`.
(struct family (kinds variances affine? scoped result names-world?) #:transparent)
;; A GADT (`refine`): a family whose constructors state result types.
;; Each constructor: its own binders, its fields, its result's indices.
(struct gadt-con (name binders fields result) #:transparent)

(define families (make-hasheq))
(define gadts (make-hasheq))          ; family name -> list of gadt-con
(define aliases (make-hasheq))        ; name -> D (a dlambda, or a type)
(define lemmas (box '()))             ; list of (bds A B)
(define prims (make-hasheq))          ; name -> (cons D procedure)
(define tycons '(int bool unit symbol empty heap pure io))

(define (reset-world!)
  (hash-clear! families) (hash-clear! gadts) (hash-clear! aliases)
  (set-box! lemmas '()) (hash-clear! prims))

(define (declare-family! name kinds variances #:affine [affine #f] #:scoped [scoped #f]
                         #:result [result 'type] #:names-world [nw #f])
  (hash-set! families name (family kinds variances affine scoped result nw)))
(define (declare-alias! name D) (hash-set! aliases name D))
(define (declare-lemma! D)
  (match D
    [`(proves (poly ,bds (<= ,A ,B))) (set-box! lemmas (cons (list bds A B) (unbox lemmas)))]
    [`(proves (<= ,A ,B)) (set-box! lemmas (cons (list '() A B) (unbox lemmas)))]))
(define (declare-prim! name D proc) (hash-set! prims name (cons D proc)))
;; A GADT: its constructors are primitives too, of type
;;   (poly (params-free-in-result ... binders ...) (subr pure (fields) (name idx ...))).
(define (declare-gadt! name kinds variances cons)
  (declare-family! name kinds variances)
  (hash-set! gadts name
             (for/list ([c cons])
               (match-define `(,tag ,bds ,fields => (,(== name) . ,idx)) c)
               (gadt-con tag bds fields idx)))
  (for ([c (hash-ref gadts name)])
    (match-define (gadt-con tag bds fields idx) c)
    (declare-prim! tag
                   (if (null? bds) `(subr pure ,fields (,name ,@idx))
                       `(poly ,bds (subr pure ,fields (,name ,@idx))))
                   (λ args `(con ,tag ,@args)))))

;; ------------------------------------------------------------ errors

(struct exn:type exn:fail ())
(define (type-error fmt . args)
  (raise (exn:type (apply format fmt args) (current-continuation-marks))))

;; ------------------------------------------------------------ environments

;; Γ: entries (var x D) and (tv x k bound), innermost last.
(define (lookup-var Γ x)
  (for/first ([g (in-list (reverse Γ))] #:when (and (eq? (first g) 'var) (eq? (second g) x)))
    (third g)))
(define (lookup-tv Γ x)
  (for/first ([g (in-list (reverse Γ))] #:when (and (eq? (first g) 'tv) (eq? (second g) x)))
    g))
(define (bd-name b) (first b))
(define (bd-kind b) (norm-kind (second b)))
(define (bd-bound b) (if (= (length b) 3) (third b) #f))
(define (bd->tv b) `(tv ,(bd-name b) ,(bd-kind b) ,(bd-bound b)))

(define (norm-kind k)
  (match k
    ['world (if (on? 'world) 'world 'type)]
    [`(=> ,ks ,r) `(=> ,(map norm-kind ks) ,(norm-kind r))]
    [_ k]))

;; ------------------------------------------------------------ substitution

(define fresh-count 0)
(define (fresh-var x)
  (set! fresh-count (add1 fresh-count))
  (string->symbol (format "~a~~~a" (string-trim (symbol->string x) #rx"~[0-9]+$") fresh-count)))

(define (free-tvs D)
  (match D
    [(? symbol?) (if (memq D tycons) '() (list D))]
    [`(,(or 'poly 'plambda) ,bds ,B)
     (append (append-map (λ (b) (match (bd-bound b) [#f '()] [`(,_ . ,Ws) (append-map free-tvs Ws)])) bds)
             (remove* (map bd-name bds) (free-tvs B)))]
    [`(dlambda ,bds ,B) (remove* (map first bds) (free-tvs B))]
    [(? list?) (append-map free-tvs D)]
    [_ '()]))

;; D[x := A] for each pair, renaming binders that would capture.
(define (subst-ty D θ)
  (define θ2 (filter (λ (p) (not (eq? (car p) (cdr p)))) θ))
  (if (null? θ2) D
      (let loop ([D D] [θ θ2])
        (match D
          [(? symbol?) (cond [(assq D θ) => cdr] [else D])]
          [`(,(and q (or 'poly 'dlambda)) ,bds ,B)
           (define θ1 (filter (λ (p) (not (memq (car p) (map first bds)))) θ))
           (define fv (append-map (λ (p) (free-tvs (cdr p))) θ1))
           (define ren (for/list ([b bds] #:when (memq (first b) fv)) (cons (first b) (fresh-var (first b)))))
           (define bds2 (for/list ([b bds])
                          (define x (cond [(assq (first b) ren) => cdr] [else (first b)]))
                          (match b
                            [`(,_ ,k) `(,x ,k)]
                            [`(,_ ,k (,tag . ,Ws)) `(,x ,k (,tag ,@(map (λ (W) (loop W θ1)) Ws)))])))
           `(,q ,bds2 ,(loop (loop B ren) θ1))]
          [(? list?) (map (λ (d) (loop d θ)) D)]
          [_ D]))))

;; ------------------------------------------------------------ normal form

;; Aliases unfolded, `dlambda`s applied (beta), effects canonical.
(define (norm D)
  (match D
    [(? symbol?) (cond [(hash-ref aliases D #f) => norm] [else D])]
    [`(maxeff . ,Es) (canon-eff (map norm Es))]
    [`(subr ,E ,Ps ,R) `(subr ,(norm E) ,(map norm-param Ps) ,(norm R))]
    [`(poly ,bds ,B) `(poly ,(map norm-bd bds) ,(norm B))]
    [`(dlambda ,bds ,B) `(dlambda ,bds ,(norm B))]
    [`(,(or 'proves '<= 'box 'tupleof 'borrow) . ,_) (cons (car D) (map norm (cdr D)))]
    [`(sumof . ,arms) `(sumof ,@(for/list ([a arms]) (list (first a) (norm (second a)))))]
    [`(,h . ,args)
     (define h2 (norm h))
     (define args2 (map norm args))
     (match h2
       [`(dlambda ,bds ,B)
        (unless (= (length bds) (length args2)) (type-error "~s is given ~a descriptions" h2 (length args2)))
        (norm (subst-ty B (map (λ (b a) (cons (first b) a)) bds args2)))]
       [_ `(,h2 ,@args2)])]
    [_ D]))
(define (norm-bd b)
  (match b
    [`(,x ,k) `(,x ,(norm-kind k))]
    [`(,x ,k (,tag . ,Ws)) `(,x ,(norm-kind k) (,tag ,@(map norm Ws)))]))
;; FX-26 today drops a parameter's `poly` over an arrow-kinded binder.
(define (norm-param P)
  (match P
    [`(borrow ,D) `(borrow ,(norm D))]
    [`(poly ,bds ,B)
     #:when (and (on? 'rank2-arrow-today) (ormap (λ (b) (pair? (bd-kind b))) bds))
     (norm B)]
    [_ (norm P)]))
(define (param-type P) (match P [`(borrow ,D) D] [_ P]))
(define (borrow? P) (match P [`(borrow ,_) #t] [_ #f]))

;; Effects: `pure` the empty set, `io` the top, others atoms.
(define (eff-atoms E)
  (match E
    ['pure '()]
    ['io 'io]
    [`(maxeff . ,Es) (let ([as (map eff-atoms Es)]) (if (memq 'io as) 'io (remove-duplicates (append* as))))]
    [_ (list E)]))
(define (canon-eff Es)
  (define as (eff-atoms `(maxeff ,@Es)))
  (cond [(eq? as 'io) 'io]
        [(null? as) 'pure]
        [(null? (cdr as)) (car as)]
        [else `(maxeff ,@as)]))
(define (join-eff . Es) (canon-eff Es))

;; ------------------------------------------------------------ kinds

(define (kind-of Γ D)
  (match (norm D)
    [(or 'int 'bool 'unit 'symbol) 'type]
    ['empty (if (on? 'world) 'world 'type)]
    ['heap 'region]
    [(or 'pure 'io) 'effect]
    [(? symbol? x)
     (cond [(lookup-tv Γ x) => second+]
           [(hash-ref families x #f) => (λ (f) `(=> ,(map norm-kind (family-kinds f)) ,(family-result f)))]
           [else (type-error "`~a` is not a type here" x)])]
    [`(subr ,E ,Ps ,R)
     (kind-is Γ E 'effect)
     (for ([P Ps]) (kind-is Γ (param-type P) 'type))
     (kind-is Γ R 'type)
     'type]
    [`(poly ,bds ,B) (kind-is (bind-tvs Γ bds) B 'type) 'type]
    [`(maxeff . ,Es) (for ([E Es]) (kind-is Γ E 'effect)) 'effect]
    [`(box ,R ,T) (kind-is Γ R 'region) (kind-is Γ T 'type) 'type]
    [`(sumof . ,arms) (for ([a arms]) (kind-is Γ (second a) 'type)) 'type]
    [`(tupleof . ,Ts) (for ([T Ts]) (kind-is Γ T 'type)) 'type]
    [`(dlambda ,bds ,B) `(=> ,(map (λ (b) (norm-kind (second b))) bds) ,(kind-of (bind-tvs Γ bds) B))]
    [`(,h . ,args)
     (match (kind-of Γ h)
       [`(=> ,ks ,r)
        (unless (= (length ks) (length args)) (type-error "~s is given ~a descriptions, not ~a" h (length args) (length ks)))
        (for ([a args] [kk ks]) (kind-is Γ a kk))
        (scoped-ok Γ h args)
        r]
       [k (type-error "~s, of kind ~s, is applied" h k)])]
    [D (type-error "~s is not a description" D)]))
(define (second+ g) (third g))
(define (kind-is Γ D k)
  (define k2 (kind-of Γ D))
  (unless (equal? k2 (norm-kind k)) (type-error "~s is of kind ~s, where ~s is wanted" D k2 (norm-kind k))))
(define (bind-tvs Γ bds)
  (for/fold ([Γ Γ]) ([b bds])
    (when (lookup-tv Γ (bd-name b)) (void))
    (append Γ (list (bd->tv b)))))

;; `scoped`: a family's type argument names only worlds below its world
;; argument.  A world is named by a family applied to it whose kind is
;; `(=> (world) type)` (an object type variable, `(tvar w)`).
(define (scoped-ok Γ h args)
  (when (and (on? 'scoped) (on? 'world) (symbol? h))
    (match (hash-ref families h #f)
      [(family _ _ _ (cons ti wi) _ _)
       (define W (list-ref args wi))
       (for ([w (worlds-named Γ (list-ref args ti))])
         (unless (incl? Γ w W)
           (type-error "~s names a variable of world `~a`, which `~a` does not include" (list-ref args ti) w W)))]
      [_ (void)])))
(define (worlds-named Γ D)
  (match D
    [`(,(? symbol? h) ,w)
     #:when (match (hash-ref families h #f) [(family _ _ _ _ _ #t) #t] [_ #f])
     (list w)]
    [`(dlambda ,bds ,B) (worlds-named Γ B)]
    [(? list?) (append-map (λ (d) (worlds-named Γ d)) D)]
    [_ '()]))

;; ------------------------------------------------------------ worlds

;; W1 ⊆ W2, by `empty` and the bounds `(above W ...)` in Γ.
(define (incl? Γ W1 W2 [seen '()])
  (cond [(equal? W1 W2) #t]
        [(not (on? 'world)) #f]
        [(eq? W1 'empty) #t]
        [(memq W2 seen) #f]
        [else (match (and (symbol? W2) (lookup-tv Γ W2))
                [`(tv ,_ world (above . ,Ws)) (for/or ([W Ws]) (incl? Γ W1 W (cons W2 seen)))]
                [_ #f])]))
(define (world-kind? Γ D) (and (on? 'world) (equal? (with-handlers ([exn:type? (λ (_) #f)]) (kind-of Γ D)) 'world)))

;; ------------------------------------------------------------ subtyping

(define (sub-eff? Γ E1 E2)
  (define a2 (eff-atoms (norm E2)))
  (define a1 (eff-atoms (norm E1)))
  (cond [(eq? a2 'io) #t]
        [(eq? a1 'io) #f]
        [else (for/and ([a a1])
                (or (member a a2)
                    (match (and (symbol? a) (lookup-tv Γ a))
                      [`(tv ,_ effect (within ,B)) (sub-eff? Γ B E2)]
                      [_ #f])))]))

(define (sub? Γ S T [lemma? #t])
  (let ([S (norm S)] [T (norm T)])
    (or (equal? S T)
        (sub1? Γ S T)
        (and lemma? (lemma-sub? Γ S T)))))
(define (equiv? Γ S T) (and (sub? Γ S T) (sub? Γ T S)))

(define (sub1? Γ S T)
  (match* (S T)
    [(_ _) #:when (world-kind? Γ T) (incl? Γ S T)]
    [(_ _) #:when (equal? (with-handlers ([exn:type? (λ (_) #f)]) (kind-of Γ T)) 'effect) (sub-eff? Γ S T)]
    [(`(subr ,E1 ,Ps1 ,R1) `(subr ,E2 ,Ps2 ,R2))
     (and (= (length Ps1) (length Ps2))
          (for/and ([P1 Ps1] [P2 Ps2])
            (and (eq? (borrow? P1) (borrow? P2)) (sub? Γ (param-type P2) (param-type P1))))
          (sub-eff? Γ E1 E2)
          (sub? Γ R1 R2))]
    [(`(poly ,bds1 ,B1) `(poly ,bds2 ,B2))
     (and (= (length bds1) (length bds2))
          (for/and ([b1 bds1] [b2 bds2]) (equal? (bd-kind b1) (bd-kind b2)))
          ;; F<:: the expected one's bound within the other's, assumed.
          (let* ([θ (map (λ (b1 b2) (cons (bd-name b1) (bd-name b2))) bds1 bds2)]
                 [Γ2 (bind-tvs Γ bds2)])
            (and (for/and ([b1 bds1] [b2 bds2])
                   (bound-within? Γ2 (bd-bound b2) (subst-bound (bd-bound b1) θ)))
                 (sub? Γ2 (subst-ty B1 θ) B2))))]
    [(`(box ,R1 ,T1) `(box ,R2 ,T2)) (and (equal? R1 R2) (equiv? Γ T1 T2))]
    [(`(tupleof . ,S1) `(tupleof . ,T1))
     (and (= (length S1) (length T1)) (andmap (λ (a b) (sub? Γ a b)) S1 T1))]
    [(`(sumof . ,as) `(sumof . ,bs))
     (for/and ([a as])
       (match (assq (first a) bs) [#f #f] [b (sub? Γ (second a) (second b))]))]
    [(`(,(? symbol? h) . ,as) `(,h . ,bs))
     #:when (hash-ref families h #f)
     (and (= (length as) (length bs))
          (for/and ([a as] [b bs] [v (family-variances (hash-ref families h))])
            (match v
              ['+ (sub? Γ a b)]
              ['- (sub? Γ b a)]
              [_ (equiv? Γ a b)])))]
    [(_ _) #f]))
(define (subst-bound bnd θ)
  (match bnd [#f #f] [`(,tag . ,Ws) `(,tag ,@(map (λ (W) (subst-ty W θ)) Ws))]))
(define (bound-within? Γ b-expected b-other)
  (match* (b-expected b-other)
    [(_ #f) #t]
    [(`(within ,E1) `(within ,E2)) (sub-eff? Γ E1 E2)]
    [(`(above . ,W1s) `(above . ,W2s)) (for/and ([W W2s]) (for/or ([V W1s]) (incl? Γ W V)))]
    [(#f _) #f]
    [(_ _) #f]))

;; A lemma in scope: S matched against its A, then its B below T.
(define (lemma-sub? Γ S T)
  (for/or ([l (unbox lemmas)])
    (match-define (list bds A B) l)
    (define θ (match-ty (map first bds) A S))
    (and θ (sub? Γ (subst-ty B θ) T #f))))

;; First-order matching of a pattern with variables `vs` against D.
(define (match-ty vs pat D [θ '()])
  (cond [(not θ) #f]
        [(and (symbol? pat) (memq pat vs))
         (match (assq pat θ)
           [#f (cons (cons pat D) θ)]
           [(cons _ D2) (and (equal? D2 D) θ)])]
        [(and (pair? pat) (pair? D) (= (length pat) (length D)))
         (for/fold ([θ θ]) ([p pat] [d D]) (match-ty vs p d θ))]
        [(equal? pat D) θ]
        [else #f]))

;; ------------------------------------------------------------ inference

;; A direct call of a `poly` procedure: its binders found from the
;; arguments' types, first-order.  Each binder collects exact solutions and
;; lower bounds (a covariant position); a world's lower bounds join to the
;; largest (they must be ordered); other kinds' must agree.
(define (infer-binders Γ bds Ps arg-types expected-R R)
  (define vs (map bd-name bds))
  (define exact (make-hasheq))
  (define lower (make-hasheq))
  (define (add! tbl v D) (hash-update! tbl v (λ (l) (cons D l)) '()))
  (define (collect S T pol)
    (let ([S (norm S)] [T (norm T)])
      (cond
        [(and (symbol? T) (memq T vs)) (add! (if (eq? pol '+) lower exact) T S)]
        [else
         (match* (S T)
           [(`(,(? symbol? h) . ,as) `(,h . ,bs))
            #:when (and (hash-ref families h #f) (= (length as) (length bs)))
            (for ([a as] [b bs] [v (family-variances (hash-ref families h))])
              (collect a b (if (and (eq? v '+) (eq? pol '+)) '+ '=)))]
           [(`(,(? symbol? h) . ,_) `(,(? symbol? h2) . ,_))
            #:when (and (not (eq? h h2)) (hash-ref families h #f))
            ;; Through a lemma: S read as its lemma's B.
            (for/or ([l (unbox lemmas)])
              (match-define (list lbds A B) l)
              (define θ (match-ty (map first lbds) A S))
              (and θ (let ([S2 (norm (subst-ty B θ))])
                       (and (pair? S2) (eq? (car S2) h2) (collect S2 T pol) #t))))]
           [(`(subr ,E1 ,Ps1 ,R1) `(subr ,E2 ,Ps2 ,R2))
            #:when (= (length Ps1) (length Ps2))
            (for ([P1 Ps1] [P2 Ps2]) (collect (param-type P1) (param-type P2) '=))
            (collect E1 E2 pol)
            (collect R1 R2 pol)]
           [(`(tupleof . ,as) `(tupleof . ,bs))
            #:when (= (length as) (length bs))
            (for ([a as] [b bs]) (collect a b pol))]
           [(`(box ,r1 ,t1) `(box ,r2 ,t2)) (collect r1 r2 '=) (collect t1 t2 '=)]
           [(_ _) (void)])])))
  (for ([P Ps] [A arg-types]) (when A (collect A (param-type P) '+)))
  (define θ
    (for/fold ([θ '()]) ([b bds])
      (define v (bd-name b))
      (define k (bd-kind b))
      (define ex (remove-duplicates (hash-ref exact v '())))
      (define lo (remove-duplicates (hash-ref lower v '())))
      (define sol
        (cond
          [(pair? ex) (car ex)]
          [(pair? lo)
           (match k
             ['world (or (join-worlds Γ lo)
                         (type-error "the worlds ~s are not ordered, for `~a`" lo v))]
             ['effect (canon-eff lo)]
             [_ (or (for/first ([c lo] #:when (andmap (λ (o) (sub? Γ o c)) lo)) c)
                    (type-error "no one type for `~a` among ~s" v lo))])]
          [else
           ;; From what is expected of the result, or the least there is.
           (or (and expected-R
                    (let ([θ2 (match-ty (list v) (norm R) (norm expected-R))])
                      (and θ2 (assq v θ2) (cdr (assq v θ2)))))
               (match k ['effect 'pure] ['world (and (on? 'world) 'empty)] [_ #f])
               (type-error "`~a` cannot be inferred: nothing here says what it is. Use `proj`" v))]))
      (cons (cons v sol) θ)))
  (reverse θ))
(define (join-worlds Γ Ws)
  (for/fold ([acc (car Ws)]) ([W (cdr Ws)])
    (and acc (cond [(incl? Γ acc W) W] [(incl? Γ W acc) acc] [else #f]))))

;; An instantiation's arguments: of their binders' kinds, within bounds.
(define (check-inst Γ bds As)
  (unless (= (length bds) (length As))
    (type-error "~a descriptions given for ~a binders" (length As) (length bds)))
  (define θ (map (λ (b A) (cons (bd-name b) A)) bds As))
  (for ([b bds] [A As])
    (kind-is Γ A (bd-kind b))
    (match (subst-bound (bd-bound b) θ)
      [#f (void)]
      [`(within ,E) (unless (sub-eff? Γ A E) (type-error "`~a` is bound within ~s, and ~s is not" (bd-name b) E A))]
      [`(above . ,Ws)
       (when (on? 'world)
         (for ([W Ws]) (unless (incl? Γ W A) (type-error "`~a` is bound above ~s, and ~s is not" (bd-name b) W A))))]))
  θ)

;; ------------------------------------------------------------ affine uses

;; U: the affine variables a term uses.  Siblings (an `if`'s arms) may each
;; use one; sequenced parts may not share.
(define (affine-type? Γ D)
  (and (on? 'affine)
       (match (norm D)
         [`(,(? symbol? h) . ,_) (match (hash-ref families h #f) [(family _ _ #t _ _ _) #t] [_ #f])]
         [_ #f])))
(define (disj where . Us)
  (define all (append* Us))
  (match (check-duplicates all)
    [#f all]
    [x (type-error "`~a` is used twice, ~a" x where)]))
(define (unio . Us) (remove-duplicates (append* Us)))

;; ------------------------------------------------------------ checking

;; (tc Γ e expected) -> (list D E U X): the type (the expected one, if
;; given and met), the effect, the affine uses, the definitions made.
(define (tc Γ e [expected #f])
  (define r (tc1 Γ e (and expected (norm expected))))
  (match-define (list D E U X) r)
  (when (and expected (not (sub? Γ D expected)))
    (type-error "a ~s is expected here, and this is a ~s" expected D))
  (list (or expected D) E U X))
(define (ty Γ e [exp #f]) (first (tc Γ e exp)))

(define (tc1 Γ e expected)
  (match e
    [(? exact-integer?) (list 'int 'pure '() '())]
    [(? boolean?) (list 'bool 'pure '() '())]
    ['unit (list 'unit 'pure '() '())]
    [`(quote ,(? symbol?)) (list 'symbol 'pure '() '())]
    [(? symbol? x)
     (define D (or (lookup-var Γ x)
                   (match (hash-ref prims x #f) [(cons D _) D] [#f #f])
                   (type-error "`~a` is not bound" x)))
     (list D 'pure (if (affine-type? Γ D) (list x) '()) '())]
    [`(the ,D ,e1) (kind-is Γ D 'type) (tc Γ e1 D)]
    [`(lambda ,pms ,body)
     (define exp-Ps (match expected [`(subr ,_ ,Ps ,_) #:when (= (length Ps) (length pms)) Ps] [_ #f]))
     (define Ps (for/list ([p pms] [i (in-naturals)])
                  (match p
                    [`(,x ,D) (norm-param D)]
                    [(? symbol? x) (if exp-Ps (list-ref exp-Ps i)
                                       (type-error "`~a`'s type is not said, nor expected" x))])))
     (define xs (map (λ (p) (if (pair? p) (first p) p)) pms))
     (for ([P Ps]) (kind-is Γ (param-type P) 'type))
     (define Γ2 (append Γ (map (λ (x P) `(var ,x ,(param-type P))) xs Ps)))
     (match-define (list R E U _) (tc Γ2 body (match expected [`(subr ,_ ,_ ,R) R] [_ #f])))
     ;; A closure may be called twice: it consumes only its parameters.
     (define left (remove* xs U))
     (unless (null? left) (type-error "a procedure uses `~a`, which it is not given" (car left)))
     (list `(subr ,E ,Ps ,R) 'pure '() '())]
    [`(plambda ,bds ,body)
     (define bds2 (map norm-bd bds))
     (define Γ2 (bind-tvs Γ bds2))
     (define exp-B (match expected
                     [`(poly ,ebds ,B) #:when (= (length ebds) (length bds2))
                      (subst-ty B (map (λ (eb b) (cons (bd-name eb) (bd-name b))) ebds bds2))]
                     [_ #f]))
     (match-define (list B E U _) (tc Γ2 body exp-B))
     (unless (eq? E 'pure) (type-error "a `plambda`'s body is not pure: ~s" E))
     (list `(poly ,bds2 ,B) 'pure U '())]
    [`(proj ,e1 . ,As)
     (match-define (list D E U _) (tc Γ e1))
     (match (norm D)
       [`(poly ,bds ,B)
        (define As2 (map norm As))
        (define θ (check-inst Γ (take bds (length As2)) As2))
        (define rest (drop bds (length As2)))
        (define B2 (subst-ty (if (null? rest) B `(poly ,rest ,B)) θ))
        (list (norm B2) E U '())]
       [D (type-error "`proj` of a ~s, not a `poly`" D)])]
    [`(if ,c ,a ,b)
     (match-define (list _ Ec Uc _) (tc Γ c 'bool))
     (define ra (tc Γ a expected))
     (define rb (tc Γ b expected))
     (define T (cond [expected expected]
                     [(sub? Γ (first rb) (first ra)) (first ra)]
                     [(sub? Γ (first ra) (first rb)) (first rb)]
                     [else (type-error "the branches are a ~s and a ~s" (first ra) (first rb))]))
     (list T (join-eff Ec (second ra) (second rb))
           (disj "in an `if`'s test and an arm" Uc (unio (third ra) (third rb))) '())]
    [`(,(and op (or '+ '<)) ,a ,b)
     (match-define (list _ Ea Ua _) (tc Γ a 'int))
     (match-define (list _ Eb Ub _) (tc Γ b 'int))
     (list (if (eq? op '+) 'int 'bool) (join-eff Ea Eb) (disj "in operands" Ua Ub) '())]
    [`(print ,a) (match-define (list _ Ea Ua _) (tc Γ a 'int)) (list 'unit (join-eff 'io Ea) Ua '())]
    [`(let ((,x ,e1)) ,e2)
     (match-define (list D1 E1 U1 _) (tc Γ e1))
     (match-define (list D2 E2 U2 _) (tc (append Γ `((var ,x ,D1))) e2 expected))
     (list D2 (join-eff E1 E2) (disj "in a `let`" U1 (remq* (list x) U2)) '())]
    [`(seq . ,forms) (tc-seq Γ forms expected)]
    [`(define . ,_) (tc-seq Γ (list e) expected)]
    [`(block ,e1) (match-define (list D E U _) (tc Γ e1 expected)) (list D E U '())]
    [`(letregion (,r) ,e1)
     (define Γ2 (append Γ `((tv ,r region #f))))
     (match-define (list D E U _) (tc Γ2 e1))
     (when (memq r (free-tvs D)) (type-error "a ~s names the region `~a` outside it" D r))
     (list D (canon-eff (remove r (let ([a (eff-atoms E)]) (if (eq? a 'io) '(io) a))))
           U '())]
    [`(new ,R ,e1)
     (kind-is Γ R 'region)
     (match-define (list D E U _) (tc Γ e1 (match expected [`(box ,_ ,T) T] [_ #f])))
     (list `(box ,(norm R) ,D) E U '())]
    [`(get ,e1)
     (match-define (list D E U _) (tc Γ e1))
     (match (norm D) [`(box ,_ ,T) (list T E U '())] [D (type-error "`get` of a ~s" D)])]
    [`(tuple . ,es)
     (define rs (for/list ([e1 es] [i (in-naturals)])
                  (tc Γ e1 (match expected [`(tupleof . ,Ts) #:when (= (length Ts) (length es)) (list-ref Ts i)] [_ #f]))))
     (list `(tupleof ,@(map first rs)) (apply join-eff 'pure (map second rs))
           (apply disj "in a tuple" (map third rs)) '())]
    [`(tref ,e1 ,i)
     (match-define (list D E U _) (tc Γ e1))
     (match (norm D) [`(tupleof . ,Ts) (list (list-ref Ts i) E U '())] [D (type-error "`tref` of a ~s" D)])]
    [`(sum ,tag ,e1)
     (match expected
       [`(sumof . ,arms)
        (match (assq tag arms)
          [#f (type-error "no arm `~a` in ~s" tag expected)]
          [(list _ T) (match-define (list _ E U _) (tc Γ e1 T)) (list expected E U '())])]
       [_ (type-error "a `sum` needs its type said")])]
    [`(tagcase ,s . ,arms) (tc-tagcase Γ s arms expected)]
    [`(fix (,x ,D) ,e1)
     (kind-is Γ D 'type)
     (unless (and (pair? e1) (memq (car e1) '(lambda plambda))) (type-error "`fix` of what is not a procedure"))
     (match-define (list _ E U _) (tc (append Γ `((var ,x ,D))) e1 D))
     (list (norm D) 'pure U '())]
    [`(,f . ,args) (tc-app Γ f args expected)]
    [_ (type-error "cannot check ~s" e)]))

(define (tc-seq Γ forms expected)
  (match forms
    ['() (list 'unit 'pure '() '())]
    [(list f) #:when (not (and (pair? f) (eq? (car f) 'define))) (tc Γ f expected)]
    [(cons f rest)
     (define-values (D1 E1 U1 X1)
       (match f
         [`(define ,x ,D ,e1) (match-define (list _ E U _) (tc Γ e1 D)) (values 'unit E U `((,x ,(norm D))))]
         [`(define ,x ,e1) (match-define (list D E U _) (tc Γ e1)) (values 'unit E U `((,x ,D)))]
         [_ (match-define (list D E U X) (tc Γ f)) (values D E U X)]))
     (define Γ2 (append Γ (map (λ (p) `(var ,(first p) ,(second p))) X1)))
     (if (null? rest)
         (list D1 E1 U1 X1)
         (match-let ([(list D2 E2 U2 X2) (tc-seq Γ2 rest expected)])
           (list D2 (join-eff E1 E2) (disj "in a `seq`" U1 U2) (append X1 X2))))]))

;; An application: of a `poly` procedure directly, its binders inferred
;; (unless a parameter is itself a `poly`: "use `proj`"); else a `subr`.
(define (tc-app Γ f args expected)
  (match-define (list Df Ef Uf _) (tc Γ f))
  (define D (norm Df))
  (define-values (Ps E R)
    (match D
      [`(poly ,bds (subr ,E ,Ps ,R))
       (when (ormap (λ (P) (match (norm (param-type P)) [`(poly . ,_) #t] [_ #f])) Ps)
         (type-error "`~a` takes a `poly` argument: its binders cannot be inferred. Use `proj`" f))
       (define arg-types
         (for/list ([a args] [P Ps])
           (with-handlers ([exn:type? (λ (_) #f)]) (first (tc Γ a)))))
       (define θ (infer-binders Γ bds Ps arg-types expected R))
       (check-inst Γ bds (map cdr θ))
       (define R2 (norm (subst-ty R θ)))
       (when (on? 'scoped) (kind-of Γ R2))
       (values (map (λ (P) (norm (subst-ty P θ))) Ps) (norm (subst-ty E θ)) R2)]
      [`(subr ,E ,Ps ,R) (values Ps E R)]
      [_ (type-error "~s is called, and it is a ~s" f D)]))
  (unless (= (length Ps) (length args))
    (type-error "~s takes ~a arguments, given ~a" f (length Ps) (length args)))
  (define rs (for/list ([a args] [P Ps])
               (define r (tc Γ a (param-type P)))
               ;; A borrowed argument is not consumed.
               (if (borrow? P) (list (first r) (second r) '() '()) r)))
  (list R (apply join-eff Ef E (map second rs))
        (apply disj "in a call's operands" Uf (map third rs)) '()))

;; `tagcase` on a sum; or, with `refine`, on a GADT, each arm checked with
;; what its constructor's result type teaches.
(define (tc-tagcase Γ s arms expected)
  (match-define (list Ds Es Us _) (tc Γ s))
  (define rs
    (match (norm Ds)
      [`(sumof . ,sarms)
       (for/list ([a arms])
         (match a
           [`(else ,body) (tc Γ body expected)]
           [_
         (match-define `(,tag ,xs ,body) a)
         (match (assq tag sarms)
           [#f (type-error "no arm `~a` in ~s" tag Ds)]
           [(list _ T) (tc (append Γ (list `(var ,(first xs) ,T))) body expected)])]))]
      [`(,(? symbol? g) . ,idx)
       #:when (hash-ref gadts g #f)
       (unless (on? 'refine) (type-error "`tagcase` of a ~s: refinement (N4) is not on" Ds))
       (unless expected (type-error "a `tagcase` that refines needs its type said"))
       (for/list ([a arms])
         (match a
           [`(else ,body) (tc Γ body expected)]
           [`(,tag ,xs ,body)
            (define c (or (findf (λ (c) (eq? (gadt-con-name c) tag)) (hash-ref gadts g))
                          (type-error "no constructor `~a` of `~a`" tag g)))
            (tc-gadt-arm Γ c idx xs body expected)]))]
      [D (type-error "`tagcase` of a ~s" D)]))
  (define rs2 (filter values rs))
  (list (or expected (first (first rs2)))
        (apply join-eff Es (map second rs2))
        (disj "in a `tagcase`" Us (apply unio (map third rs2))) '()))

;; An arm: the constructor's binders renamed fresh; its result's indices
;; unified with the scrutinee's.  A rigid variable of the scrutinee's is
;; refined (substituted, in Γ and in the type wanted); a constructor
;; binder the indices do not fix is existential, and may not leave.  An
;; arm whose equations cannot hold is not reached, and is not checked.
(define (tc-gadt-arm Γ c idx xs body expected)
  (match-define (gadt-con _ bds fields result) c)
  (define ren (map (λ (b) (cons (bd-name b) (fresh-var (bd-name b)))) bds))
  (define bds2 (for/list ([b bds])
                 (match b
                   [`(,x ,k) `(,(cdr (assq x ren)) ,k)]
                   [`(,x ,k (,tag . ,Ws)) `(,(cdr (assq x ren)) ,k (,tag ,@(map (λ (W) (subst-ty W ren)) Ws)))])))
  (define cvs (map bd-name bds2))
  (define result2 (map (λ (r) (norm (subst-ty r ren))) result))
  (define fields2 (map (λ (f) (subst-ty f ren)) fields))
  ;; Unify: θc for the constructor's binders, ρ for the scrutinee's rigid
  ;; variables.
  (define rigid (for/list ([g Γ] #:when (eq? (first g) 'tv)) (second g)))
  (define-values (θc ρ ok?)
    (let unify ([rs result2] [is idx] [θc '()] [ρ '()])
      (cond
        [(null? rs) (values θc ρ #t)]
        [else
         (define r2 (norm (subst-ty (car rs) θc)))
         (define i2 (norm (subst-ty (car is) ρ)))
         (define (next θc ρ) (unify (cdr rs) (cdr is) θc ρ))
         (cond
           [(equal? r2 i2) (next θc ρ)]
           [(and (symbol? r2) (memq r2 cvs)) (next (cons (cons r2 i2) θc) ρ)]
           [(and (symbol? i2) (memq i2 rigid)) (next θc (cons (cons i2 r2) ρ))]
           ;; The same constructor of descriptions: their parts, in turn.
           [(and (pair? r2) (pair? i2) (equal? (car r2) (car i2)) (= (length r2) (length i2))
                 (not (memq (car r2) '(poly dlambda))))
            (let-values ([(θc ρ ok?) (unify (cdr r2) (cdr i2) θc ρ)])
              (if ok? (next θc ρ) (values θc ρ #f)))]
           ;; Different constants or constructors: the arm is not reached.
           [(and (not (symbol? r2)) (not (symbol? i2))) (values θc ρ #f)]
           [(and (memq r2 tycons) (memq i2 tycons)) (values θc ρ #f)]
           [(and (memq r2 tycons) (pair? i2)) (values θc ρ #f)]
           [(and (memq i2 tycons) (pair? r2)) (values θc ρ #f)]
           ;; Anything else is an equation this checker does not solve.
           [else (type-error "cannot tell whether ~s is ~s" r2 i2)])])))
  (cond
    [(not ok?) #f]
    [else
     (define exist (filter (λ (b) (not (assq (bd-name b) θc))) bds2))
     (define Γ1 (refine-env Γ ρ))
     (define Γ2 (bind-tvs Γ1 (map (λ (b) (norm-bd (match b
                                                  [`(,x ,k) b]
                                                  [`(,x ,k (,tag . ,Ws)) `(,x ,k (,tag ,@(map (λ (W) (subst-ty (subst-ty W θc) ρ)) Ws)))])))
                                  exist)))
     (define Γ3 (append Γ2 (for/list ([x xs] [fd fields2]) `(var ,x ,(norm (subst-ty (subst-ty fd θc) ρ))))))
     (define exp2 (norm (subst-ty expected ρ)))
     (define r (tc Γ3 body exp2))
     (for ([b exist])
       (when (memq (bd-name b) (free-tvs exp2))
         (type-error "an existential `~a` leaves its arm" (bd-name b))))
     ;; What the arm uses of the constructor's fields is its own.
     (list expected (second r) (remove* xs (third r)) '())]))
(define (refine-env Γ ρ)
  (if (null? ρ) Γ
      (for/list ([g Γ] #:unless (and (eq? (first g) 'tv) (assq (second g) ρ)))
        (match g
          [`(var ,x ,D) `(var ,x ,(norm (subst-ty D ρ)))]
          [`(tv ,x ,k ,bnd) `(tv ,x ,k ,(subst-bound bnd ρ))]))))

;; A closed term's type and effect, or the message refusing it.
(define (type-of e) (match-define (list D E _ _) (tc '() e)) (list D E))
(define (check-program e)
  (with-handlers ([exn:type? (λ (x) (exn-message x))]) (type-of e)))

;; ------------------------------------------------------------ running

;; Big-step, types erased.  Values: numbers, booleans, `unit`, symbols,
;; closures, `(boxv b)`, `(tuple-v v ...)`, `(sum-v tag v)`, `(con tag v
;; ...)`, and what primitives make.
(struct closure (params body env) #:transparent)
(struct pclosure (body env) #:transparent)
(define (run e) (ev e '()))
(define (ev e ρ)
  (match e
    [(or (? exact-integer?) (? boolean?) 'unit) e]
    [`(quote ,s) s]
    [(? symbol? x)
     (cond [(assq x ρ) => (λ (p) (force-val (cdr p)))]
           [(hash-ref prims x #f) => cdr]
           [else (error 'run "unbound ~a" x)])]
    [`(the ,_ ,e1) (ev e1 ρ)]
    [`(lambda ,pms ,body) (closure (map (λ (p) (if (pair? p) (first p) p)) pms) body ρ)]
    [`(plambda ,_ ,body) (pclosure body ρ)]
    [`(proj ,e1 . ,_) (inst-val (ev e1 ρ))]
    [`(if ,c ,a ,b) (if (ev c ρ) (ev a ρ) (ev b ρ))]
    [`(+ ,a ,b) (+ (ev a ρ) (ev b ρ))]
    [`(< ,a ,b) (< (ev a ρ) (ev b ρ))]
    [`(print ,a) (ev a ρ) 'unit]
    [`(let ((,x ,e1)) ,e2) (ev e2 (cons (cons x (ev e1 ρ)) ρ))]
    [`(seq . ,forms) (ev-seq forms ρ)]
    [`(block ,e1) (ev e1 ρ)]
    [`(letregion (,_) ,e1) (ev e1 ρ)]
    [`(new ,_ ,e1) `(boxv ,(ev e1 ρ))]
    [`(get ,e1) (match (ev e1 ρ) [`(boxv ,v) v])]
    [`(tuple . ,es) `(tuple-v ,@(map (λ (x) (ev x ρ)) es))]
    [`(tref ,e1 ,i) (match (ev e1 ρ) [`(tuple-v . ,vs) (list-ref vs i)])]
    [`(sum ,tag ,e1) `(sum-v ,tag ,(ev e1 ρ))]
    [`(tagcase ,s . ,arms)
     (define v (ev s ρ))
     (define-values (tag fields)
       (match v [`(sum-v ,t ,x) (values t (list x))] [`(con ,t . ,xs) (values t xs)] [_ (values #f '())]))
     (match (and tag (assq tag arms))
       [`(,_ ,xs ,body) (ev body (append (map cons xs fields) ρ))]
       [#f (match (assq 'else arms)
             [`(else ,body) (ev body ρ)]
             [#f (error 'run "no arm for ~a" tag)])])]
    [`(fix (,x ,_) ,e1)
     (define cell (box #f))
     (define v (ev e1 (cons (cons x cell) ρ)))
     (set-box! cell v)
     v]
    [`(,f . ,args) (apply-val (ev f ρ) (map (λ (a) (ev a ρ)) args))]))
(define (force-val v) (if (box? v) (unbox v) v))
(define (inst-val v) (match v [(pclosure body env) (ev body env)] [_ v]))
(define (apply-val f args)
  (match f
    [(closure xs body env) (ev body (append (map cons xs args) env))]
    [(pclosure _ _) (apply-val (inst-val f) args)]
    [(? procedure?) (apply f args)]
    [_ (error 'run "not a procedure: ~s" f)]))
(define (ev-seq forms ρ)
  (match forms
    ['() 'unit]
    [(list f) #:when (not (and (pair? f) (eq? (car f) 'define))) (ev f ρ)]
    [(cons `(define ,x ,e1) rest) (let ([v (ev e1 ρ)]) (if (null? rest) 'unit (ev-seq rest (cons (cons x v) ρ))))]
    [(cons `(define ,x ,_ ,e1) rest) (ev-seq (cons `(define ,x ,e1) rest) ρ)]
    [(cons f rest) (ev f ρ) (ev-seq rest ρ)]))
