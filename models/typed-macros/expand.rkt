#lang racket
;; The expander: a use read by its transformer's type (the request's bridge
;; item 2), the transformer run, its code made a term again.
;;
;; A program is `(seq form ...)`.  `(define-syntax m e)` or
;; `(define-syntax m T e)` checks `e` with the one judgment (against `T`, if
;; given: a signature is a type) and keeps its value.  A use `(m arg ...)`
;; is read by the parameters of `m`'s type,
;;   (all (w world) ... (-> (P ...) pure R)),
;; the first world being the use's:
;;   (binder σ W1 W2)  an identifier, renamed fresh; W2 is W1 with it;
;;   (code W)        an expression of the names of W, expanded first;
;;   (desc σ W)      a type, region or effect of the names of W;
;;   (tcode W D E), (tdesc D)  the same, typed (Layer 3);
;;   (has W x)       no operand: `x` as bound where the macro is defined;
;;   (kw x)          the identifier `x`, meaning what it meant there;
;; and R is `(code w0)`, an expression, or `(form w0 Wn)`, which defines
;; what Wn has past w0 for the forms after the use (definitions as an
;; effect, read by the enclosing `seq`, the handler).
;;
;; Every binder of the program is renamed apart (`x` to `x.k`), and a
;; transformer's own are made fresh as it runs (`t#k`), so no two binders
;; share a name: weakening is inclusion of worlds, and nothing is shifted.

(require redex/reduction-semantics "fx.rkt")
(provide (all-defined-out))

(struct macro (type value def-env) #:transparent)

(define rename-count 0)
(define (rename x)
  (set! rename-count (add1 rename-count))
  (string->symbol (format "~a.~a" x rename-count)))

;; A transformer's type taken apart, or an error saying what it lacks.
(define (macro-shape m T)
  (define (fail why) (error 'define-syntax "`~a`: ~a, in ~s" m why T))
  ;; Worlds, and descriptions of their names (an operand's type, Layer 3).
  (define-values (alls body)
    (let loop ([T T] [alls '()])
      (match T
        [`(all (,w world) ,B) (loop B (cons (cons w 'world) alls))]
        [`(all (,x (dty ,w)) ,B) (loop B (cons (cons x `(dty ,w)) alls))]
        [`(all (,w ,_) ,_) (fail "a parameter neither a world nor a description")]
        [_ (values (reverse alls) T)])))
  (define ws (for/list ([a alls] #:when (eq? (cdr a) 'world)) (car a)))
  (when (or (null? alls) (not (eq? (cdar alls) 'world))) (fail "no world for the use"))
  (match body
    [`(-> ,Ps pure ,R)
     (define w0 (first ws))
     (define links (filter-map link-of Ps))
     (when (check-duplicates (map cdr links)) (fail "two binders to one world"))
     ;; Each link's new world new, and the worlds it needs reached before it.
     (define reached
       (let loop ([reached (list w0 'empty)] [todo links])
         (define ready (filter (λ (l) (andmap (λ (w) (memq w reached)) (car l))) todo))
         (cond [(null? todo) reached]
               [(null? ready) (fail "a binder whose world no binder reaches")]
               [else
                (for ([l ready])
                  (when (memq (cdr l) reached) (fail "two binders to one world")))
                (loop (append reached (map cdr ready)) (remove* ready todo))])))
     (for ([P Ps])
       (match P
         [(or `(code ,w) `(desc ,_ ,w) `(tcode ,w ,_ ,_))
          (unless (memq w reached) (fail "code of a world no binder reaches"))]
         [`(tdesc ,d)
          (unless (memq (tdesc-world alls ws d) reached) (fail "a description of a world no binder reaches"))]
         [`(has ,w ,_) (unless (memq w reached) (fail "a name for a world no binder reaches"))]
         [`(kw ,(? symbol?)) (void)]
         ;; A choice among shapes, a list: read by the expander, part by part.
         [`(,(or 'alt 'list-of) . ,_) (void)]
         [_ (unless (link-of P)
              (fail (format "a parameter ~s neither a binder, clauses nor code" P)))]))
     (match R
       [`(code ,(== w0)) (void)]
       [`(tcode ,(== w0) ,_ ,_) (void)]
       [`(form ,(== w0) ,w) (unless (memq w reached) (fail "a result past every binder"))]
       [_ (fail "a result neither code nor a form of the use's world")])
     (values alls Ps R)]
    [`(-> ,_ io ,_) (fail "a transformer that is not pure")]
    [_ (fail "not a procedure")]))

;; The world a typed description operand is read in: its variable's, or
;; the use's.
(define (tdesc-world alls ws d)
  (match (assq d alls) [(cons _ `(dty ,w)) w] [_ (first ws)]))

;; A parameter that brings names in: the worlds it needs, and the one it
;; makes.
(define (link-of P)
  (match P
    [`(binder ,_ ,a ,b) (cons (list a) b)]
    [`(rib ,o ,a ,b) (cons (list o a) b)]
    [`(tele ,a ,b) (cons (list a) b)]
    [_ #f]))

;; ------------------------------------------------------------ expansion

;; `env`: the names in scope, each use name with the name it was renamed to,
;; innermost first.
(define (expand e env macros)
  (match e
    [(? symbol? x) (cond [(assq x env) => cdr] [else x])]
    [`(λ ,ps ,body)
     (define new (for/list ([p ps]) (cons (first p) (rename (first p)))))
     `(λ ,(for/list ([p ps] [n new]) (list (cdr n) (expand-desc (second p) env)))
         ,(expand body (append (reverse new) env) macros))]
    ;; Binders of descriptions are renamed apart as values' are.
    [`(Λ (,a ,k) ,body)
     (define a2 (rename a))
     `(Λ (,a2 ,k) ,(expand body (cons (cons a a2) env) macros))]
    [`(letregion (,r) ,body)
     (define r2 (rename r))
     `(letregion (,r2) ,(expand body (cons (cons r r2) env) macros))]
    [`(inst ,e1 ,A) `(inst ,(expand e1 env macros) ,(expand-desc A env))]
    [`(new ,ρ ,e1) `(new ,(expand-desc ρ env) ,(expand e1 env macros))]
    [`(let ((,x ,e1)) ,body)
     (define x2 (rename x))
     `(let ((,x2 ,(expand e1 env macros))) ,(expand body (cons (cons x x2) env) macros))]
    [`(seq . ,forms) (let-values ([(out env2) (expand-seq forms env macros)]) `(seq . ,out))]
    [`(block ,body) `(block ,(expand body env macros))]
    [`(define . ,_) (expand `(seq ,e) env macros)]
    [`(,m . ,args)
     #:when (and (symbol? m) (not (assq m env)) (hash-ref macros m #f))
     (let-values ([(out _) (expand-use m args env macros)]) out)]
    [(? list?) (for/list ([s e]) (expand s env macros))]
    [_ e]))

;; Forms in order, each seeing what those before it defined.
(define (expand-seq forms env macros)
  (for/fold ([out '()] [env env] #:result (values (reverse out) env)) ([f forms])
    (match f
      [`(define-syntax ,m ,T (syntax-rules ,lits . ,rules))
       (define-values (T2 t) (elaborate m T lits rules))
       (define-macro! m T2 t macros env)
       (values out env)]
      [`(define-syntax ,m ,T ,t) (define-macro! m T t macros env) (values out env)]
      [`(define-syntax ,m ,t) (define-macro! m #f t macros env) (values out env)]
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

;; Checked by the one judgment, at its definition.
(define (define-macro! m T t macros env)
  (define r (type-of t))
  (unless r (error 'define-syntax "`~a`: its transformer does not check" m))
  (match-define (list T-found E _) r)
  (unless (eq? E 'pure) (error 'define-syntax "`~a`: its transformer is not pure" m))
  (when (and T (not (sub? '() T-found T)))
    (error 'define-syntax "`~a`: its transformer is a ~s, not the ~s it says" m T-found T))
  (define T-used (or T T-found))
  (define-values (_a Ps _r) (macro-shape m T-used))
  ;; A name of the definition site must be defined there.
  (for ([P Ps])
    (match P
      [`(has ,_ ,x) (unless (assq x env)
                      (error 'define-syntax "`~a`: names `~a`, which is not defined where `~a` is"
                             m x m))]
      [_ (void)]))
  (hash-set! macros m (macro T-used (run t) env)))

(define (expand-use m args env macros)
  (match-define (macro T v def-env) (hash-ref macros m))
  (define-values (alls Ps0 R) (macro-shape m T))
  (define ws (for/list ([a alls] #:when (eq? (cdr a) 'world)) (car a)))
  ;; Evidence takes no operand: the expander gives the name as bound at the
  ;; definition.
  (define Ps (for/list ([P Ps0] #:unless (match P [`(has ,_ ,_) #t] [_ #f])) P))
  (define (resolve x env) (cond [(assq x env) => cdr] [else x]))
  (define worlds (make-hasheq (list (cons (first ws) env) (cons 'empty '()))))
  (define rd (reader m alls ws env def-env macros resolve))
  ;; A sole choice among shapes reads the whole use, as rules do.
  (define vals
    (with-handlers ([exn:no-match? (λ (x) (error 'expand "~a" (exn-message x)))])
      (match Ps
        [(list (and P `(alt . ,_))) (list (rd P args worlds #:whole #t))]
        [_ (rd-parts rd Ps args worlds)])))
  ;; The world and description arguments are erased at run time.
  (define call
    `(,(for/fold ([f v]) ([a alls]) `(inst ,f ,(if (eq? (cdr a) 'world) 'empty 'int)))
      ,@(let loop ([Ps0 Ps0] [vs vals])
          (match Ps0
            ['() '()]
            [(cons `(has ,_ ,x) rest) (cons `(bnd ,(resolve x def-env)) (loop rest vs))]
            [(cons _ rest) (cons (car vs) (loop rest (cdr vs)))]))))
  (define out (code->exp (run call)))
  (define exports
    (match R
      [`(form ,_ ,wn) (let ([all (hash-ref worlds wn)])
                        (take all (- (length all) (length env))))]
      [_ '()]))
  (values out exports))

;; An operand that does not fit its shape.  Under a choice among shapes,
;; the next alternative is tried.
(struct exn:no-match exn:fail ())
(define (no-match fmt . args)
  (raise (exn:no-match (apply format fmt args) (current-continuation-marks))))

;; Reading operands by their shapes.  `worlds` maps each world reached to
;; its names, and grows as binders are read.
(define (reader m alls ws env def-env macros resolve)
  (define (name-of a)
    (unless (symbol? a) (no-match "`~a`: ~s is where a name goes" m a))
    (rename a))
  (define (clauses-of a)
    (match a
      [`((,(? symbol? xs) ,es) ...) (map list xs es)]
      [_ (no-match "`~a`: ~s is where clauses go" m a)]))
  ;; One operand `a` of shape P.
  (define (rd P a worlds #:whole [whole #f])
    (match P
      [`(binder ,_ ,w1 ,w2)
       (define a2 (name-of a))
       (hash-set! worlds w2 (cons (cons a a2) (hash-ref worlds w1)))
       `(bnd ,a2)]
      ;; Each init in W0's names; the binders chained from W1.
      [`(rib ,w0 ,w1 ,w2)
       (define-values (env2 out)
         (for/fold ([env2 (hash-ref worlds w1)] [out '()]) ([c (clauses-of a)])
           (define x2 (name-of (first c)))
           (values (cons (cons (first c) x2) env2)
                   (cons `((bnd ,x2) (quoted ,(expand (second c) (hash-ref worlds w0) macros))) out))))
       (hash-set! worlds w2 env2)
       `(rib-v ,@(reverse out))]
      ;; Each init in the names its clause starts with.
      [`(tele ,w1 ,w2)
       (define-values (env2 out)
         (for/fold ([env2 (hash-ref worlds w1)] [out '()]) ([c (clauses-of a)])
           (define x2 (name-of (first c)))
           (values (cons (cons (first c) x2) env2)
                   (cons `((bnd ,x2) (quoted ,(expand (second c) env2 macros))) out))))
       (hash-set! worlds w2 env2)
       `(rib-v ,@(reverse out))]
      ;; A keyword: the identifier, bound at the use as at the definition.
      [`(kw ,k)
       (unless (and (symbol? a) (eq? a k) (eq? (resolve a env) (resolve k def-env)))
         (no-match "`~a`: ~s is where the keyword `~a` goes" m a k))
       'unit]
      [`(code ,w) (exp->code (expand a (hash-ref worlds w) macros))]
      [`(tcode ,w ,_ ,_) (exp->code (expand a (hash-ref worlds w) macros))]
      [`(desc ,_ ,w) `(quoted ,(expand-desc a (hash-ref worlds w)))]
      [`(tdesc ,d) `(quoted ,(expand-desc a (hash-ref worlds (tdesc-world alls ws d))))]
      ;; The first alternative the operand's parts fit; what it read is kept.
      [`(alt . ,alts)
       (define parts (if whole a (if (list? a) a (no-match "`~a`: ~s is where parts go" m a))))
       (or (for/or ([alt alts])
             (match-define `(,tag . ,Qs) alt)
             (define w2 (hash-copy worlds))
             (with-handlers ([exn:no-match? (λ (_) #f)])
               (define vs (rd-parts rd Qs parts w2))
               (for ([(k v) w2]) (hash-set! worlds k v))
               `(alt-v ,tag ,@vs)))
           (no-match "`~a`: ~s fits none of ~s" m parts (map car alts)))]))
  rd)

;; Operands of shapes Ps; a last `(list-of Q)` takes those left.  Binders
;; and clauses first, as their worlds are reached; then the rest.
(define (rd-parts rd Ps args worlds)
  (define-values (fixed rest-P)
    (match (and (pair? Ps) (last Ps))
      [`(list-of ,Q) (values (drop-right Ps 1) Q)]
      [_ (values Ps #f)]))
  (unless (if rest-P (>= (length args) (length fixed)) (= (length args) (length fixed)))
    (no-match "~a operands where ~a~a are taken" (length args) (length fixed) (if rest-P " or more" "")))
  (define vals (make-vector (length fixed) #f))
  (define (needs P) (match (link-of P) [(cons ws _) ws] [#f '()]))
  (let loop ([todo (for/list ([P fixed] [a args] [i (in-naturals)] #:when (link-of P)) (list P a i))])
    (unless (null? todo)
      (define-values (ready later)
        (partition (λ (t) (andmap (λ (w) (hash-has-key? worlds w)) (needs (first t)))) todo))
      (when (null? ready) (no-match "a binder no world reaches"))
      (for ([t ready]) (vector-set! vals (third t) (rd (first t) (second t) worlds)))
      (loop later)))
  (for ([P fixed] [a args] [i (in-naturals)] #:unless (link-of P))
    (vector-set! vals i (rd P a worlds)))
  (append (vector->list vals)
          (if rest-P
              (list `(list-v ,@(for/list ([a (drop args (length fixed))]) (rd rest-P a worlds))))
              '())))

;; A description: its names, as the scope has renamed them.
(define (expand-desc d env)
  (match d
    [(? symbol? x) (cond [(assq x env) => cdr] [else x])]
    [`(all (,a ,k) ,B)
     (define a2 (rename a))
     `(all (,a2 ,k) ,(expand-desc B (cons (cons a a2) env)))]
    [(? list?) (for/list ([s d]) (expand-desc s env))]
    [_ d]))

;; ------------------------------------------------------------ syntax-rules

;; A `syntax-rules` macro of one rule, elaborated into a transformer over
;; code (the request's bridge items 3 and 4): the signature says what each
;; pattern variable is; the template is quotation, made constructors.  The
;; elaborator is not trusted: what it makes is checked by the one judgment.
;; A free identifier of the template becomes evidence `(has w0 x)`, added to
;; the signature.  Returns the signature so extended, and the transformer.
(define elab-count 0)
(define (elab-name base)
  (set! elab-count (add1 elab-count))
  (string->symbol (format "~a%~a" base elab-count)))

;; Several rules: the signature's one parameter a choice among shapes, an
;; alternative per rule, in order; the template an `alt-case`.
(define (elaborate m T lits rules)
  (define (fail fmt . args)
    (error 'define-syntax "`~a`: ~a" m (apply format fmt args)))
  (define-values (alls body)
    (let loop ([T T] [alls '()])
      (match T
        [`(all (,x ,k) ,B) (loop B (cons (list x k) alls))]
        [_ (values (reverse alls) T)])))
  (match-define `(-> ,Ps pure ,R) body)
  (define w0 (first (first alls)))
  (define has (make-hasheq))
  (define-values (params tmpl2)
    (match* (Ps rules)
      [(_ (list rule)) (elaborate-rule m w0 Ps lits rule has)]
      [((list `(alt . ,alts)) _)
       (unless (= (length alts) (length rules))
         (fail "~a rules, and ~a shapes to choose among" (length rules) (length alts)))
       (define arms
         (for/list ([alt alts] [rule rules])
           (define-values (ps b) (elaborate-rule m w0 (cdr alt) lits rule has))
           `((,(car alt) ,@(map first ps)) ,b)))
       (define args (elab-name 'args))
       (values (list (list args (first Ps))) `(alt-case ,args ,R ,@arms))]
      [(_ _) (fail "several rules need one parameter, a choice among shapes")]))
  (define has-params (for/list ([(x h) has]) (list h `(has ,w0 ,x))))
  (define Ps2 (append Ps (map second has-params)))
  (define (wrap-alls B) (for/foldr ([B B]) ([a alls]) `(all ,a ,B)))
  (define (wrap-Λs B) (for/foldr ([B B]) ([a alls]) `(Λ ,a ,B)))
  (values (wrap-alls `(-> ,Ps2 pure ,R))
          (wrap-Λs `(λ ,(append params has-params) ,tmpl2))))

;; One rule against parameters Ps: its pattern variables, named by the
;; parameters, and its template elaborated.
(define (elaborate-rule m w0 Ps lits rule has)
  (define (fail fmt . args)
    (error 'define-syntax "`~a`: ~a" m (apply format fmt args)))
  (match-define `((,_ . ,pats) ,tmpl) rule)
  (unless (= (length pats) (length Ps))
    (fail "its pattern has ~a operands, its signature ~a" (length pats) (length Ps)))
  ;; Pattern variables, each with its parameter's type; a keyword's place
  ;; gets a name of its own.
  (define params
    (for/list ([p pats] [P Ps])
      (match P
        [`(kw ,k) (unless (and (eq? p k) (memq k lits))
                    (fail "~s is where the keyword `~a` goes in its pattern" p k))
                  (list (elab-name 'kw) P)]
        [_ (unless (symbol? p) (fail "~s: a pattern of one rule is names" p))
           (list p P)])))
  (define pvars (for/hasheq ([p params]) (values (first p) (second p))))
  (define (binder-type x tb) (or (hash-ref tb x #f) (match (hash-ref pvars x #f)
                                                      [(and P `(binder . ,_)) P] [_ #f])))
  (define (target P) (match P [`(binder ,_ ,_ ,w2) w2]))
  ;; A template's own binder, made fresh in world `cur`.
  (define (own x σ cur k)
    (define x2 (elab-name x))
    (define w (elab-name 'w))
    `(fresh ,σ (,w ,x2) ,cur ,(k x2 `(binder ,σ ,cur ,w))))
  ;; tb: the template's own binders, name to (renamed . type).
  (define (ref x tb)
    (match (hash-ref tb x #f)
      [(cons x2 _) x2]
      [#f x]))
  (define (desc d tb)
    (match d
      ['int '(d-int)] ['bool '(d-bool)] ['pure '(d-pure)] ['io '(d-io)]
      [(? symbol? x)
       (cond [(hash-ref tb x #f) `(d-ref ,(ref x tb))]
             [(match (hash-ref pvars x #f) [`(binder ,σ . ,_) (not (equal? σ 'val))] [_ #f]) `(d-ref ,x)]
             [(match (hash-ref pvars x #f) [(or `(desc . ,_) `(tdesc . ,_)) #t] [_ #f]) x]
             [else (fail "`~a` is not a type here" x)])]
      [`(box ,r ,t) `(d-box ,(desc r tb) ,(desc t tb))]
      [`(-> (,a) ,e ,r) `(d-arrow ,(desc a tb) ,(desc e tb) ,(desc r tb))]
      [_ (fail "cannot elaborate the type ~s" d)]))
  ;; The template at world `cur`; tb maps the template's own binders.
  (define (el e cur tb)
    (define (bind x mk-own k)
      ;; x a pattern binder: k at its second world; else made fresh.
      (match (hash-ref pvars x #f)
        [(and P `(binder . ,_)) (k x (target P) tb)]
        [_ (mk-own (λ (x2 P) (k x2 (target P) (hash-set tb x (cons x2 P)))))]))
    (match e
      [(? exact-integer?) `(c-lit ,e)]
      [(? boolean?) `(c-lit ,e)]
      [(? symbol? x)
       (cond [(hash-ref tb x #f) `(c-ref ,(ref x tb))]
             [(hash-ref pvars x #f)
              => (λ (P) (match P
                          [`(binder ,(or 'val `(val ,_)) . ,_) `(c-ref ,x)]
                          [(or `(code . ,_) `(tcode . ,_)) x]
                          [_ (fail "`~a` is not an expression here" x)]))]
             [else (hash-ref! has x (λ () (elab-name 'has)))
                   `(c-name ,(hash-ref has x))])]
      [`(,(and op (or '+ '<)) ,a ,b) `(c-op ,op ,(el a cur tb) ,(el b cur tb))]
      [`(if ,c ,a ,b) `(c-if ,(el c cur tb) ,(el a cur tb) ,(el b cur tb))]
      [`(let ((,x ,init)) ,b)
       (define init2 (el init cur tb))
       ;; A temporary takes its init's type, when that is said.
       (define σ (match (hash-ref pvars init #f) [`(tcode ,_ ,d ,_) `(val ,d)] [_ 'val]))
       (bind x (λ (k) (own x σ cur k))
             (λ (x2 w2 tb) `(c-let ,x2 ,init2 ,(el b w2 tb))))]
      [`(λ ((,x ,t)) ,b)
       (define d (desc t tb))
       (bind x (λ (k) (own x 'val cur k))
             (λ (x2 w2 tb) `(c-λ ,x2 ,d ,(el b w2 tb))))]
      [`(Λ (,a ,k) ,b)
       (define σ (match k ['type 'ty] ['region 'rgn] ['effect 'eff]))
       (bind a (λ (kk) (own a σ cur kk))
             (λ (x2 w2 tb) `(c-Λ ,σ ,x2 ,(el b w2 tb))))]
      [`(letregion (,r) ,b)
       (bind r (λ (k) (own r 'rgn cur k))
             (λ (x2 w2 tb) `(c-letregion ,x2 ,(el b w2 tb))))]
      [`(new ,r ,a) `(c-new ,(desc r tb) ,(el a cur tb))]
      [`(get ,a) `(c-get ,(el a cur tb))]
      [`(inst ,a ,d) `(c-inst ,(el a cur tb) ,(desc d tb))]
      [`(block ,f) `(c-block ,(first (el-form f cur tb)))]
      [`(,(or 'seq 'define) . ,_) (first (el-form e cur tb))]
      [`(,f ,a) `(c-app ,(el f cur tb) ,(el a cur tb))]
      [_ (fail "cannot elaborate ~s" e)]))
  ;; Forms: the elaborated form and the world after it.
  (define (el-form f cur tb)
    (match f
      [`(define ,x ,e1)
       (match (hash-ref pvars x #f)
         [(and P `(binder . ,_)) (list `(c-define ,x ,(el e1 cur tb)) (target P))]
         [_ (fail "a template defines `~a`, which is not the use's" x)])]
      [`(seq ,f1) (el-form f1 cur tb)]
      [`(seq ,f1 . ,rest)
       (match-define (list a w1) (el-form f1 cur tb))
       (match-define (list b w2) (el-form `(seq . ,rest) w1 tb))
       (list `(c-seq ,a ,b) w2)]
      [_ (list (el f cur tb) cur)]))
  (values params (el tmpl w0 (hash))))

;; An operand made code a template can take apart: literals, `+`, `<`,
;; `if`, and a call of one argument; anything else is a leaf, opaque.
(define keywords '(λ Λ let seq block define print inst new get letregion if + < quoted))
(define (exp->code e)
  (match e
    [(? exact-integer? n) `(c-lit ,n)]
    [(? boolean? b) `(c-lit ,b)]
    [`(,(and op (or '+ '<)) ,a ,b) `(c-op ,op ,(exp->code a) ,(exp->code b))]
    [`(if ,c ,a ,b) `(c-if ,(exp->code c) ,(exp->code a) ,(exp->code b))]
    [`(,f ,a) #:when (not (memq f keywords)) `(c-app ,(exp->code f) ,(exp->code a))]
    [_ `(quoted ,e)]))

;; Code made a term again.
(define (code->exp c)
  (match c
    [`(c-lit ,n) n]
    [`(c-ref (bnd ,x)) x]
    [`(c-name (bnd ,x)) x]
    [`(c-let (bnd ,x) ,a ,b) `(let ((,x ,(code->exp a))) ,(code->exp b))]
    [`(c-app . ,cs) (map code->exp cs)]
    [`(c-if ,a ,b ,c) `(if ,(code->exp a) ,(code->exp b) ,(code->exp c))]
    [`(c-op ,op ,a ,b) `(,op ,(code->exp a) ,(code->exp b))]
    [`(c-define (bnd ,x) ,a) `(define ,x ,(code->exp a))]
    [`(c-seq ,a ,b) `(seq ,(code->exp a) ,(code->exp b))]
    [`(c-block ,a) `(block ,(code->exp a))]
    [`(c-λ (bnd ,x) ,d ,b) `(λ ((,x ,(code->exp d))) ,(code->exp b))]
    [`(c-Λ ,σ (bnd ,x) ,b) `(Λ (,x ,(sort-kind σ)) ,(code->exp b))]
    [`(c-letregion (bnd ,x) ,b) `(letregion (,x) ,(code->exp b))]
    [`(c-new ,d ,a) `(new ,(code->exp d) ,(code->exp a))]
    [`(c-get ,a) `(get ,(code->exp a))]
    [`(c-inst ,a ,d) `(inst ,(code->exp a) ,(code->exp d))]
    [`(d-ref (bnd ,x)) x]
    [`(d-int) 'int]
    [`(d-bool) 'bool]
    [`(d-pure) 'pure]
    [`(d-io) 'io]
    [`(d-box ,r ,t) `(box ,(code->exp r) ,(code->exp t))]
    [`(d-arrow ,a ,e ,r) `(-> (,(code->exp a)) ,(code->exp e) ,(code->exp r))]
    [`(quoted ,e) e]
    [_ (error 'code->exp "not code: ~s" c)]))

;; A whole program: expanded, checked by the same judgment, run.
(define (expand-program p)
  (expand p '() (make-hasheq)))

;; Free names of a core term, by its binders (a `seq`'s definitions bind
;; what follows them).
(define (free-names e)
  (match e
    [(? symbol? x) (if (memq x '(unit int bool pure io heap)) '() (list x))]
    [`(λ ,ps ,body) (append (append-map free-names (map second ps))
                            (remove* (map first ps) (free-names body)))]
    [`(Λ (,a ,_) ,body) (remq* (list a) (free-names body))]
    [`(all (,a ,_) ,body) (remq* (list a) (free-names body))]
    [`(letregion (,r) ,body) (remq* (list r) (free-names body))]
    [`(-> ,As ,E ,R) (append (append-map free-names As) (free-names E) (free-names R))]
    [`(,(or 'new 'box) ,ρ ,e1) (append (free-names ρ) (free-names e1))]
    [`(inst ,e1 ,A) (append (free-names e1) (free-names A))]
    [`(get ,e1) (free-names e1)]
    [`(let ((,x ,e1)) ,body) (append (free-names e1) (remq* (list x) (free-names body)))]
    [`(seq . ,forms)
     (let loop ([forms forms])
       (match forms
         ['() '()]
         [(cons `(define ,x ,e1) rest) (append (free-names e1) (remq* (list x) (loop rest)))]
         [(cons f rest) (append (free-names f) (loop rest))]))]
    [`(define ,x ,e1) (free-names e1)]
    [`(,(or 'if 'block 'print '+ '<) . ,es) (append-map free-names es)]
    [(? list?) (append-map free-names e)]
    [_ '()]))
