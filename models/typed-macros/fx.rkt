#lang racket
;; μFX: a model of one checker for values and macros (docs/requests/
;; macros-as-typed-procedures.md, the bridge; the user's "a unified system",
;; 2026-12-17).
;;
;; Ideas modelled together:
;;
;; 1. Definitions are an effect.  Checking a form gives, beside its type and
;;    its effect, the bindings it defines, X.  A `seq` checks what follows a
;;    form with X added (the effect is indexed: it takes the scope from Γ to
;;    Γ+X); a `block`, a `let`'s body and a `λ`'s body mask it, as a handler
;;    does.
;;
;; 2. A macro is an ordinary procedure over code indexed by worlds (scopes),
;;    after Pouillard and Pottier's "A fresh look at programming with names
;;    and binders" (ICFP 2010): a world is abstract; `(binder W1 W2)` is a
;;    name that, bound, takes code from world W1 to world W2; `(code W)` is
;;    an expression whose free names are W's; `(form W1 W2)` is code that,
;;    run in W1, leaves W2 -- definitions as an effect, one level up.
;;    Inclusion of worlds (W1 ⊆ W2) holds by a chain of binders in Γ, and
;;    is the only weakening: free, as names at run time are never shifted.
;;    `fresh` makes a world and its binder, as `letregion` makes a region,
;;    and the world may not escape.  Hygiene is parametricity in the world
;;    variables.
;;
;; 3. A binder is bound at most once on any path of the code made (the
;;    user's "Sure", 2026-12-17, to option 2): the judgment's last output,
;;    U, is the binders an expression may bind.  Code's parts that are
;;    siblings in what is made (an `if`'s arms, an operator's operands, a
;;    `let`'s init beside its body) may each bind one; a `let`'s body may not
;;    bind its own binder, and the meta level's sequencing (a call's
;;    operands, a `let`, a `seq`) shares none.
;;
;; 4. Clause lists: `(rib W0 W1 W2)`, clauses whose inits are code of W0 and
;;    whose binders chain from W1 to W2 (a parallel `let`), and
;;    `(tele W1 W2)`, each init in the world its clause starts at (`let*`).
;;    `rib-case` takes one apart: its empty case learns W1 = W2, the
;;    refinement a GADT's `tagcase` would give.  `fix` recurs, at a type
;;    said, so at another world each time.
;;
;; 5. Binders of descriptions.  A binder has a sort, `(binder σ W1 W2)`:
;;    `val` for a value, `ty`, `rgn` and `eff` for type, region and effect
;;    variables.  One world holds names of every sort; code of W may name
;;    any of them, in its place.  `(desc σ W)` is a description (a type, a
;;    region, an effect) whose free names are W's.  A template can bind
;;    them in what it makes: `c-Λ`, `c-letregion`, and `c-λ`'s annotation.
;;
;; 6. Layer 3: code that knows its type.  `(tcode W D E)` is code of world
;;    W whose object type is the description D, of effect at most E.  A
;;    description names a type, region or effect variable by the world its
;;    binder made, `(tvar W)`, `(rvar W)`, `(evar W)`, so a type never names
;;    a term, and a region's escape is a world's.  A value's binder may say
;;    its type, `(binder (val D) W1 W2)`.  Each code constructor makes typed
;;    code when its parts are typed and agree, else code of Layer 2:
;;    `(tcode W D E)` is a `(code W)`.  A signature is polymorphic in an
;;    operand's type by `(all (τ (dty W)) ...)`, a description of W's names.
;;
;; 7. Code taken apart: `(code-case e T arm ... (else e))`.  An arm names a
;;    constructor (`int-lit`, `bool-lit`, `plus`, `less`, `if`, `app`) and
;;    its parts.  On typed code an arm learns what the constructor says of
;;    the type, D = int in `plus`'s (GADT refinement), and `app`'s argument
;;    type is existential.  An arm whose constructor cannot have the
;;    scrutinee's type is checked at Layer 2 (scoping only).
;;
;; 8. Names of the definition site, and keywords.  `(has W x)` is evidence
;;    that `x`, as bound where the macro is defined, may be named in code of
;;    W; `(c-name h)` names it.  The expander hands it over (no operand)
;;    and refuses a definition whose `x` is not defined there.  `(kw x)`
;;    takes an operand that must be `x` meaning what it meant there.
;;
;; 9. A choice among shapes, and lists of them: `(alt (tag T ...) ...)` is
;;    an operand read by the first alternative it fits (as `syntax-rules`
;;    tries its rules), `(list-of T)` the operands left, each read as T.
;;    `alt-case` and `list-case` take them apart.  Ordinary sums and lists:
;;    nothing about worlds is learnt.
;;
;; The same judgment, `types`, checks a transformer at its definition and
;; the program its uses expand to.

(require redex/reduction-semantics)
(provide (all-defined-out))

(define-language FX
  (e ::= x n b unit
     (λ ((x T) ...) e) (e e ...) (if e e e) (op e e) (print e)
     (Λ (x κ) e) (inst e A) (fix (x T) e)
     (let ((x e)) e)
     (define x e) (seq e e ...) (block e)
     (letregion (x) e) (new ρ e) (get e)
     ;; code
     (c-lit e) (c-ref e) (c-let e e e) (c-app e e ...) (c-if e e e)
     (c-op op e e) (c-define e e) (c-seq e e) (c-block e)
     (c-λ e e e) (c-Λ σ e e) (c-letregion e e) (c-new e e) (c-get e) (c-inst e e)
     ;; descriptions
     (d-ref e) (d-int) (d-bool) (d-box e e) (d-arrow e e e) (d-pure) (d-io)
     (fresh σ (x x) W e)
     (rib-case e T e ((x x x x) e))
     (code-case e T (pat e) ... (else e))
     (c-name e)
     (alt-case e T ((variable x ...) e) ...)
     (list-case e T e ((x x) e))
     ;; run time only: a binder's name, an operand's code, clauses, a box,
     ;; a shape chosen, a list
     (bnd x) (quoted any) (rib-v any ...) (boxv e) (alt-v variable e ...) (list-v e ...))
  (n ::= integer)
  (b ::= boolean)
  (op ::= + <)
  (κ ::= type world region effect (dty W))
  (σ ::= val ty rgn eff (val D))
  (A ::= T W ρ E D)
  (T ::= int bool unit x (-> (T ...) E T) (all (x κ) T) (box ρ T)
     (code W) (form W W) (binder σ W W) (rib W W W) (tele W W) (desc σ W)
     (tcode W D D) (tdesc D) (has W x) (kw variable)
     (alt (variable T ...) ...) (list-of T))
  ;; Descriptions at the type level: Layer 3's index.
  (D ::= int bool unit heap pure io (tvar W) (rvar W) (evar W)
     (box D D) (-> (D ...) D D) (dall W D) x)
  (W ::= x empty)
  (ρ ::= x heap)
  (E ::= pure io x)
  (X ::= ((x T) ...))
  (U ::= (x ...))
  (γ ::= (x : T) (x :: κ))
  (Γ ::= (γ ...))
  (pat ::= (int-lit x) (bool-lit x) (plus x x) (less x x) (if x x x) (app (x) x x))
  (x ::= variable-not-otherwise-mentioned))

;; ------------------------------------------------------------ helpers

(define (lookup-type Γ x)
  (for/first ([g (in-list (reverse Γ))] #:when (and (eq? (first g) x) (eq? (second g) ':)))
    (third g)))
(define (lookup-kind Γ x)
  (for/first ([g (in-list (reverse Γ))] #:when (and (eq? (first g) x) (eq? (second g) '::)))
    (third g)))
(define (bound? Γ x) (for/or ([g Γ]) (eq? (first g) x)))

;; Effects: `pure` below everything, `io` above; an effect variable between.
;; Two variables joined are over-approximated by `io`.
(define (join-eff . es)
  (match (remove-duplicates (remq* '(pure) es))
    ['() 'pure]
    [(list e) e]
    [_ 'io]))
(define (sub-eff? e1 e2) (or (equal? e1 e2) (eq? e1 'pure) (eq? e2 'io)))

;; A description's sort, as the kind of what it names.
(define (sort-kind σ) (match σ ['ty 'type] ['rgn 'region] ['eff 'effect] [_ #f]))

;; Binders' uses: shared by none (#f if two share one), or by siblings.
(define (disj . Us)
  (define all (append* Us))
  (and (not (check-duplicates all)) all))
(define (unio . Us) (remove-duplicates (append* Us)))
(define (minus U xs) (remq* xs U))
;; A value whose binding is counted: a binder, clauses of them, or a choice
;; among shapes holding one.
(define (affine? T)
  (match T
    [`(,(or 'binder 'rib 'tele) . ,_) #t]
    [`(alt (,_ ,Ts ...) ...) (ormap (λ (Ts) (ormap affine? Ts)) Ts)]
    [`(list-of ,T) (affine? T)]
    [_ #f]))

;; W1 ⊆ W2: equal, empty, or by a chain of facts in Γ: a binder from W1 to
;; W2, or clauses (`rib` from W0 at W1 to W2: W0 ⊆ W1 ⊆ W2).
(define (incl? Γ w1 w2 [seen '()])
  (define (steps g)
    (match g
      [`(,_ : (binder ,_ ,a ,b)) (list (cons a b))]
      [`(,_ : (rib ,o ,a ,b)) (list (cons o a) (cons a b))]
      [`(,_ : (tele ,a ,b)) (list (cons a b))]
      [_ '()]))
  (cond [(equal? w1 w2) #t]
        [(eq? w1 'empty) #t]
        [(memq w1 seen) #f]
        [else (for*/or ([g Γ] [s (steps g)])
                (and (equal? (car s) w1) (incl? Γ (cdr s) w2 (cons w1 seen))))]))

;; Code's world, a `(form W W)` read as code of W.
(define (code-world T)
  (match T [`(code ,w) w] [`(tcode ,w ,_ ,_) w] [`(form ,w ,w) w] [_ #f]))
(define (as-form T)
  (match T [`(code ,w) `(form ,w ,w)] [`(tcode ,w ,_ ,_) `(form ,w ,w)] [`(form ,a ,b) T] [_ #f]))

;; ---- Layer 3's descriptions

(define (tcode-parts T) (match T [`(tcode ,w ,d ,e) (list w d e)] [_ #f]))

(define (desc-sort D)
  (match D
    [(or 'heap `(rvar ,_)) 'rgn]
    [(or 'pure 'io `(evar ,_)) 'eff]
    [_ 'ty]))

;; The worlds a description names: its variables' binders' and its
;; description variables' kinds'.
(define (desc-worlds Γ D)
  (match D
    [`(,(or 'tvar 'rvar 'evar) ,w) (list w)]
    [`(dall ,w ,B) (remove* (list w) (desc-worlds Γ B))]
    [(? symbol? x) (match (lookup-kind Γ x) [`(dty ,w) (list w)] [_ '()])]
    [(? list?) (append-map (λ (d) (desc-worlds Γ d)) D)]
    [_ '()]))
(define (desc-in? Γ D W) (andmap (λ (w) (incl? Γ w W)) (desc-worlds Γ D)))

;; W made by a binder of sort σ (#f: of a description's sort) in Γ.
(define (made-by? Γ σ w)
  (for/or ([g Γ])
    (match g
      [`(,_ : (binder ,s ,_ ,(== w))) (if σ (equal? s σ) (and (memq s '(ty rgn eff)) #t))]
      [_ #f])))

(define (wf-desc? Γ D)
  (define (of? d σ) (and (wf-desc? Γ d) (eq? (desc-sort d) σ)))
  (match D
    [(or 'int 'bool 'unit 'heap 'pure 'io) #t]
    [`(tvar ,w) (made-by? Γ 'ty w)]
    [`(rvar ,w) (made-by? Γ 'rgn w)]
    [`(evar ,w) (made-by? Γ 'eff w)]
    [`(box ,r ,t) (and (of? r 'rgn) (of? t 'ty))]
    [`(-> ,As ,e ,r) (and (andmap (λ (a) (of? a 'ty)) As) (of? e 'eff) (of? r 'ty))]
    [`(dall ,w ,B) (and (made-by? Γ #f w) (of? B 'ty))]
    [(? symbol? x) (match (lookup-kind Γ x) [`(dty ,_) #t] [_ #f])]
    [_ #f]))

;; Typed code if its type and effect are of W's names, else code of W.
(define (typed-result Γ W D E)
  (if (and (desc-in? Γ D W) (desc-in? Γ E W)) `(tcode ,W ,D ,E) `(code ,W)))

;; A description of sort σ: the least world of its names.
(define (desc-world Γ σ T)
  (match T
    [`(desc ,(== σ) ,w) w]
    [`(tdesc ,d) (and (eq? (desc-sort d) σ) (join-worlds Γ (desc-worlds Γ d)))]
    [_ #f]))

;; A value's binder bound to code of type T: an untyped binder takes any;
;; a typed one, code of its type only.
(define (binder-takes? σ T)
  (match σ
    ['val #t]
    [`(val ,d) (match T [`(tcode ,_ ,d2 ,_) (equal? d d2)] [_ #f])]
    [_ #f]))
(define (val-sort? σ) (match σ ['val #t] [`(val ,_) #t] [_ #f]))

;; Replacing a description variable (the one `w`'s binder made).
(define (subst-desc D w A)
  (match D
    [`(,(or 'tvar 'rvar 'evar) ,(== w)) A]
    [(? list?) (map (λ (d) (subst-desc d w A)) D)]
    [_ D]))

;; Code made of typed parts, typed when they agree: an application, an
;; `if`, an operator.
(define (app-type Γ Ts)
  (define W (join-worlds Γ (map code-world Ts)))
  (and W
       (match (map tcode-parts Ts)
         [(list (list _ `(-> ,As ,El ,R) Ef) (list _ Ds Es) ...)
          #:when (equal? As Ds)
          (typed-result Γ W R (apply join-eff El Ef Es))]
         [_ `(code ,W)])))
(define (if-type Γ Ts)
  (define W (join-worlds Γ (map code-world Ts)))
  (and W
       (match (map tcode-parts Ts)
         [(list (list _ 'bool E1) (list _ D E2) (list _ D E3)) (typed-result Γ W D (join-eff E1 E2 E3))]
         [_ `(code ,W)])))
(define (op-type Γ op Ts)
  (define W (join-worlds Γ (map code-world Ts)))
  (and W
       (match (map tcode-parts Ts)
         [(list (list _ 'int E1) (list _ 'int E2))
          `(tcode ,W ,(if (eq? op '+) 'int 'bool) ,(join-eff E1 E2))]
         [_ `(code ,W)])))

;; The least world including several, if they are ordered.
(define (join-worlds Γ ws)
  (and (andmap values ws)
       (let loop ([acc 'empty] [ws ws])
         (cond [(null? ws) acc]
               [(incl? Γ acc (car ws)) (loop (car ws) (cdr ws))]
               [(incl? Γ (car ws) acc) (loop acc (cdr ws))]
               [else #f]))))
(define (join-code Γ Ts)
  (define w (join-worlds Γ (map code-world Ts)))
  (and w `(code ,w)))

;; Substitution, of a value or a type argument, by the binders of both
;; levels.  The model keeps binders' names distinct (the expander renames
;; every binder of a program it expands), so it needs no renaming here.
(define (subst e x v)
  (match e
    [(? symbol?) (if (eq? e x) v e)]
    [`(quoted ,_) e]
    [`(λ ,ps ,body)
     `(λ ,(for/list ([p ps]) (list (first p) (subst (second p) x v)))
         ,(if (memq x (map first ps)) body (subst body x v)))]
    [`(,(and q (or 'Λ 'all)) (,y ,k) ,body) (if (eq? y x) e `(,q (,y ,k) ,(subst body x v)))]
    [`(fix (,y ,T) ,body) `(fix (,y ,(subst T x v)) ,(if (eq? y x) body (subst body x v)))]
    [`(let ((,y ,e1)) ,body) `(let ((,y ,(subst e1 x v))) ,(if (eq? y x) body (subst body x v)))]
    [`(fresh ,σ (,w ,y) ,W ,body)
     `(fresh ,σ (,w ,y) ,(subst W x v) ,(if (memq x (list w y)) body (subst body x v)))]
    [`(letregion (,r) ,body) (if (eq? r x) e `(letregion (,r) ,(subst body x v)))]
    [`(rib-case ,e0 ,T ,en ((,w ,xb ,xc ,xr) ,ec))
     `(rib-case ,(subst e0 x v) ,(subst T x v) ,(subst en x v)
                ((,w ,xb ,xc ,xr) ,(if (memq x (list w xb xc xr)) ec (subst ec x v))))]
    [`(define ,y ,e1) `(define ,y ,(subst e1 x v))]
    [`(seq . ,es) `(seq . ,(subst-seq es x v))]
    [`(,(and q (or 'alt-case 'list-case)) ,e0 ,T . ,arms)
     `(,q ,(subst e0 x v) ,(subst T x v)
          ,@(for/list ([a arms])
              (match a
                [`(,(? list? p) ,b) `(,p ,(if (memq x (flatten p)) b (subst b x v)))]
                [b (subst b x v)])))]
    [`(code-case ,e0 ,T . ,arms)
     `(code-case ,(subst e0 x v) ,(subst T x v)
                 ,@(for/list ([a arms])
                     (match a
                       [`(else ,b) `(else ,(subst b x v))]
                       [`(,p ,b) `(,p ,(if (memq x (flatten p)) b (subst b x v)))])))]
    [(? list?) (for/list ([s e]) (subst s x v))]
    [_ e]))
(define (subst-seq es x v)
  (match es
    ['() '()]
    [(cons `(define ,y ,e1) rest)
     (cons `(define ,y ,(subst e1 x v)) (if (eq? y x) rest (subst-seq rest x v)))]
    [(cons e1 rest) (cons (subst e1 x v) (subst-seq rest x v))]))

;; Well-formedness at a kind.
(define (wf-type? Γ T)
  (match T
    [(or 'int 'bool 'unit) #t]
    [(? symbol?) (eq? (lookup-kind Γ T) 'type)]
    ;; A transformer's binder parameters are facts for its other types.
    [`(-> ,Ts ,E ,R)
     (let ([Γ (append Γ (params-as-facts Ts))])
       (and (andmap (λ (t) (wf-type? Γ t)) Ts) (wf-eff? Γ E) (wf-type? Γ R)))]
    [`(all (,x (dty ,w)) ,B)
     (and (not (bound? Γ x)) (wf-world? Γ w) (wf-type? (append Γ `((,x :: (dty ,w)))) B))]
    [`(all (,x ,k) ,B) (and (not (bound? Γ x)) (wf-type? (append Γ `((,x :: ,k))) B))]
    [`(tcode ,w ,d ,e)
     (and (wf-world? Γ w) (wf-desc? Γ d) (eq? (desc-sort d) 'ty) (wf-desc? Γ e)
          (eq? (desc-sort e) 'eff) (desc-in? Γ d w) (desc-in? Γ e w))]
    [`(tdesc ,d) (wf-desc? Γ d)]
    [`(has ,w ,(? symbol?)) (wf-world? Γ w)]
    [`(alt (,(? symbol?) ,Ts ...) ...) (andmap (λ (Ts) (andmap (λ (t) (wf-type? Γ t)) Ts)) Ts)]
    [`(list-of ,T) (wf-type? Γ T)]
    [`(kw ,(? symbol?)) #t]
    [`(binder (val ,d) ,a ,b)
     (and (wf-world? Γ a) (wf-world? Γ b) (wf-desc? Γ d) (eq? (desc-sort d) 'ty) (desc-in? Γ d a))]
    [`(box ,ρ ,T) (and (wf-region? Γ ρ) (wf-type? Γ T))]
    [`(binder ,(or 'val 'ty 'rgn 'eff) ,a ,b) (and (wf-world? Γ a) (wf-world? Γ b))]
    [`(desc ,(or 'ty 'rgn 'eff) ,w) (wf-world? Γ w)]
    [`(,(or 'code 'form 'rib 'tele) . ,ws) (andmap (λ (w) (wf-world? Γ w)) ws)]
    [_ #f]))
(define (wf-world? Γ w) (or (eq? w 'empty) (eq? (lookup-kind Γ w) 'world)))
(define (wf-region? Γ ρ) (or (eq? ρ 'heap) (eq? (lookup-kind Γ ρ) 'region)))
(define (wf-eff? Γ E) (or (and (memq E '(pure io)) #t) (eq? (lookup-kind Γ E) 'effect)))
(define param-count 0)
(define (params-as-facts Ts)
  (for/list ([T Ts] #:when (and (pair? T) (memq (car T) '(binder rib tele))))
    (set! param-count (add1 param-count))
    (list (string->symbol (format "%param~a" param-count)) ': T)))
(define (wf-arg? Γ A k)
  (match k
    [`(dty ,w) (and (wf-desc? Γ A) (eq? (desc-sort A) 'ty) (desc-in? Γ A w))]
    ['world (wf-world? Γ A)]
    ['region (wf-region? Γ A)]
    ['effect (wf-eff? Γ A)]
    [_ (wf-type? Γ A)]))

(define (free-in-type? x T)
  (match T
    [(? symbol?) (eq? T x)]
    [`(all (,y ,_) ,B) (and (not (eq? y x)) (free-in-type? x B))]
    [(? list?) (ormap (λ (t) (free-in-type? x t)) T)]
    [_ #f]))

;; Subtyping: code is covariant in its world, by inclusion; the rest is
;; structural.
(define (sub? Γ S T)
  (match* (S T)
    [(_ _) #:when (equal? S T) #t]
    [(`(code ,a) `(code ,b)) (incl? Γ a b)]
    [(`(desc ,σ ,a) `(desc ,σ ,b)) (incl? Γ a b)]
    [(`(tcode ,a ,d ,e1) `(tcode ,b ,d ,e2)) (and (incl? Γ a b) (sub-eff? e1 e2))]
    [(`(tcode ,a ,_ ,_) `(code ,b)) (incl? Γ a b)]
    [(`(tcode ,a ,_ ,_) `(form ,b ,b)) (incl? Γ a b)]
    [(`(tdesc ,d) `(desc ,σ ,w)) (and (eq? (desc-sort d) σ) (desc-in? Γ d w))]
    [(`(binder (val ,_) ,a ,b) `(binder val ,a ,b)) #t]
    [(`(has ,a ,x) `(has ,b ,x)) (incl? Γ a b)]
    ;; Forms that define nothing are an expression.
    [(`(form ,a ,a) `(code ,b)) (incl? Γ a b)]
    [(`(-> ,As ,e1 ,R1) `(-> ,Bs ,e2 ,R2))
     (and (= (length As) (length Bs))
          (andmap (λ (a b) (sub? Γ b a)) As Bs)
          (sub-eff? e1 e2)
          (sub? (append Γ (params-as-facts Bs)) R1 R2))]
    [(`(all (,x ,k) ,B1) `(all (,y ,k) ,B2))
     (sub? (append Γ `((,x :: ,k))) B1 (if (eq? x y) B2 (subst B2 y x)))]
    [(_ _) #f]))

;; The empty case of clauses from W1 to W2: one world named for the other,
;; in Γ and in the type wanted.
(define (refine Γ w1 w2 T)
  (cond [(equal? w1 w2) (list Γ T)]
        [(and (symbol? w1) (not (eq? w1 'empty))) (list (subst Γ w1 w2) (subst T w1 w2))]
        [(and (symbol? w2) (not (eq? w2 'empty))) (list (subst Γ w2 w1) (subst T w2 w1))]
        [else #f]))

;; ------------------------------------------------------------ the judgment

(define-judgment-form FX
  #:mode (types I I O O O O)
  #:contract (types Γ e T E X U)

  [(where T ,(lookup-type (term Γ) (term x)))
   ------------------------------------------- var
   (types Γ x T pure () ,(if (affine? (term T)) (term (x)) '()))]

  [------------------------------- int
   (types Γ n int pure () ())]
  [------------------------------- bool
   (types Γ b bool pure () ())]
  [------------------------------- unit
   (types Γ unit unit pure () ())]

  ;; A λ's body is a block: what it defines stays in it.  It may bind only
  ;; the binders it is given: a closure may be called twice.
  [(where #t ,(let ([Γ (append (term (γ ...)) (params-as-facts (term (T ...))))])
                 (andmap (λ (t) (wf-type? Γ t)) (term (T ...)))))
   (where #t ,(not (check-duplicates (term (x ...)))))
   (types (γ ... (x : T) ...) e T_r E X U)
   (where () ,(minus (term U) (term (x ...))))
   ------------------------------------------- lam
   (types (γ ...) (λ ((x T) ...) e) (-> (T ...) E T_r) pure () ())]

  [(types Γ e_f (-> (T ...) E_f T_r) E_0 () U_f)
   (types* Γ (e ...) (T_a ...) (E ...) (U ...))
   (where #t ,(and (= (length (term (T ...))) (length (term (T_a ...))))
                   (andmap (λ (a p) (sub? (term Γ) a p)) (term (T_a ...)) (term (T ...)))))
   (where U_r ,(apply disj (term U_f) (term (U ...))))
   ------------------------------------------- app
   (types Γ (e_f e ...) T_r ,(apply join-eff (term (E_f E_0 E ...))) () U_r)]

  ;; Only one arm runs: each may use what the other does.
  [(types Γ e_1 bool E_1 () U_1)
   (types Γ e_2 T_2 E_2 () U_2)
   (types Γ e_3 T_3 E_3 () U_3)
   (where T ,(cond [(sub? (term Γ) (term T_3) (term T_2)) (term T_2)]
                   [(sub? (term Γ) (term T_2) (term T_3)) (term T_3)]
                   [else #f]))
   (where U ,(disj (term U_1) (unio (term U_2) (term U_3))))
   ------------------------------------------- if
   (types Γ (if e_1 e_2 e_3) T ,(join-eff (term E_1) (term E_2) (term E_3)) () U)]

  [(types Γ e_1 int E_1 () U_1)
   (types Γ e_2 int E_2 () U_2)
   (where U ,(disj (term U_1) (term U_2)))
   ------------------------------------------- op
   (types Γ (op e_1 e_2) ,(if (eq? (term op) '+) 'int 'bool)
          ,(join-eff (term E_1) (term E_2)) () U)]

  [(types Γ e int E () U)
   ------------------------------------------- print
   (types Γ (print e) unit io () U)]

  [(where #f ,(bound? (term (γ ...)) (term x)))
   (types (γ ... (x :: κ)) e T pure () ())
   ------------------------------------------- tlam
   (types (γ ...) (Λ (x κ) e) (all (x κ) T) pure () ())]

  [(types Γ e (all (x κ) T) E () U)
   (where #t ,(wf-arg? (term Γ) (term A) (term κ)))
   ------------------------------------------- inst
   (types Γ (inst e A) ,(subst (term T) (term x) (term A)) E () U)]

  ;; Recursion, at the type said: a procedure that binds nothing free.
  [(where #t ,(wf-type? (term (γ ...)) (term T)))
   (where #t ,(and (pair? (term e)) (memq (car (term e)) '(λ Λ)) #t))
   (types (γ ... (x : T)) e T_e pure () ())
   (where #t ,(sub? (term (γ ... (x : T))) (term T_e) (term T)))
   ------------------------------------------- fix
   (types (γ ...) (fix (x T) e) T pure () ())]

  ;; A `let`'s body is a block.
  [(types (γ ...) e_1 T_1 E_1 () U_1)
   (types (γ ... (x : T_1)) e_2 T_2 E_2 X U_2)
   (where U ,(disj (term U_1) (minus (term U_2) (list (term x)))))
   ------------------------------------------- let
   (types (γ ...) (let ((x e_1)) e_2) T_2 ,(join-eff (term E_1) (term E_2)) () U)]

  ;; Definitions as an effect: a `define` defines; a `seq` checks what
  ;; follows with it; a `block` masks it.
  [(types Γ e T E () U)
   ------------------------------------------- define
   (types Γ (define x e) unit E ((x T)) U)]

  [(types Γ e T E X U)
   ------------------------------------------- seq-1
   (types Γ (seq e) T E X U)]

  [(types (γ ...) e_1 T_1 E_1 ((x_1 T_x1) ...) U_1)
   (types (γ ... (x_1 : T_x1) ...) (seq e_2 e ...) T E ((x_2 T_x2) ...) U_2)
   (where U ,(disj (term U_1) (term U_2)))
   ------------------------------------------- seq-n
   (types (γ ...) (seq e_1 e_2 e ...) T ,(join-eff (term E_1) (term E))
          ((x_1 T_x1) ... (x_2 T_x2) ...) U)]

  [(types Γ e T E X U)
   ------------------------------------------- block
   (types Γ (block e) T E () U)]

  ;; ---- code over worlds

  [(types Γ e int E () U)
   ------------------------------------------- c-lit
   (types Γ (c-lit e) (tcode empty int pure) E () U)]
  [(types Γ e bool E () U)
   ------------------------------------------- c-lit-bool
   (types Γ (c-lit e) (tcode empty bool pure) E () U)]

  ;; A name of the definition site, by its evidence.
  [(types Γ e (has W x) E () U)
   ------------------------------------------- c-name
   (types Γ (c-name e) (code W) E () ())]

  ;; A choice among shapes taken apart: an arm for each alternative, its
  ;; parts named.  Only one runs: the arms are siblings.
  [(types Γ e_s (alt (variable_t T_p ...) ...) E_s () U_s)
   (where #t ,(wf-type? (term Γ) (term T)))
   (where #t ,(equal? (sort (map car (term ((variable_a x_v ...) ...))) symbol<?)
                      (sort (term (variable_t ...)) symbol<?)))
   (where ((Γ_a e_a) ...)
          ,(for/list ([a (term (((variable_a x_v ...) e_b) ...))])
             (match-define `((,tag . ,xs) ,b) a)
             (define Ts (cdr (assq tag (term ((variable_t T_p ...) ...)))))
             (unless (= (length xs) (length Ts)) (error 'alt-case "`~a` has ~a parts" tag (length Ts)))
             (list (append (term Γ) (map (λ (x t) `(,x : ,t)) xs Ts)) b)))
   (body Γ_a e_a T E_a U_a) ...
   (where U ,(disj (term U_s)
                   (apply unio '() (for/list ([u (term (U_a ...))] [xs (term ((x_v ...) ...))])
                                     (minus u xs)))))
   ------------------------------------------- alt-case
   (types Γ (alt-case e_s T ((variable_a x_v ...) e_b) ...) T
          ,(apply join-eff (term E_s) (term (E_a ...))) () U)]

  ;; A list taken apart: empty, or a first and the rest.
  [(types Γ e_s (list-of T_0) E_s () U_s)
   (where #t ,(wf-type? (term Γ) (term T)))
   (body Γ e_n T E_n U_n)
   (body ,(append (term Γ) (term ((x_1 : T_0) (x_r : (list-of T_0))))) e_c T E_c U_c)
   (where U ,(disj (term U_s) (unio (term U_n) (minus (term U_c) (term (x_1 x_r))))))
   ------------------------------------------- list-case
   (types Γ (list-case e_s T e_n ((x_1 x_r) e_c)) T ,(join-eff (term E_s) (term E_n) (term E_c)) () U)]

  ;; Code taken apart, to type T: each arm with what its constructor
  ;; teaches.  Only one runs, so they are siblings.
  [(types Γ e_s T_s E_s () U_s)
   (where #t ,(and (code-world (term T_s)) (not (form-only? (term T_s)))))
   (where #t ,(wf-type? (term Γ) (term T)))
   (arm Γ T_s T (pat e_a) E_a U_a) ...
   (arm Γ T_s T (else e_e) E_e U_e)
   (where U ,(disj (term U_s) (apply unio (term U_e) (term (U_a ...)))))
   ------------------------------------------- code-case
   (types Γ (code-case e_s T (pat e_a) ... (else e_e)) T
          ,(apply join-eff (term E_s) (term E_e) (term (E_a ...))) () U)]

  ;; A reference names the binder; it does not bind it.
  [(types Γ e (binder σ W_1 W_2) E () U)
   (where T ,(match (term σ)
               ['val (term (code W_2))]
               [`(val ,d) `(tcode ,(term W_2) ,d pure)]
               [_ #f]))
   ------------------------------------------- c-ref
   (types Γ (c-ref e) T E () ,(if (symbol? (term e)) '() (term U)))]

  ;; The init in the binder's first world, or in one that includes it, a
  ;; template's own binders' (made after the use's binder, as for a
  ;; temporary), never one that has the binder; the body in the binder's
  ;; second world, or in the init's.  The body may not bind it again.
  [(types Γ e_b (binder σ W_1 W_2) E_b () U_b)
   (types Γ e_1 T_1 E_1 () U_1)
   (where #t ,(binder-takes? (term σ) (term T_1)))
   (types Γ e_2 T_2 E_2 () U_2)
   (where W_i ,(code-world (term T_1)))
   (where W_r ,(cond [(incl? (term Γ) (term W_i) (term W_1)) (term W_1)]
                     [(incl? (term Γ) (term W_1) (term W_i)) (term W_i)]
                     [else #f]))
   ;; Not where the binder is already in scope: that is binding it again.
   (where #f ,(incl? (term Γ) (term W_2) (term W_r)))
   (where #t ,(let ([wb (code-world (term T_2))])
                (and wb (or (incl? (term Γ) wb (term W_2)) (incl? (term Γ) wb (term W_r))))))
   (where () ,(filter (λ (x) (memq x (term U_2))) (term U_b)))
   (where T ,(match* ((tcode-parts (term T_1)) (tcode-parts (term T_2)))
               [((list _ _ E1) (list _ D E2)) (typed-result (term Γ) (term W_r) D (join-eff E1 E2))]
               [(_ _) (term (code W_r))]))
   ------------------------------------------- c-let
   (types Γ (c-let e_b e_1 e_2) T ,(join-eff (term E_b) (term E_1) (term E_2)) ()
          ,(unio (term U_b) (term U_1) (term U_2)))]

  [(types* Γ (e ...) (T ...) (E ...) (U ...))
   (where T_r ,(app-type (term Γ) (term (T ...))))
   ------------------------------------------- c-app
   (types Γ (c-app e ...) T_r ,(apply join-eff 'pure (term (E ...))) ()
          ,(apply unio (term (U ...))))]

  [(types* Γ (e_1 e_2 e_3) (T ...) (E ...) (U ...))
   (where T_r ,(if-type (term Γ) (term (T ...))))
   ------------------------------------------- c-if
   (types Γ (c-if e_1 e_2 e_3) T_r ,(apply join-eff (term (E ...))) ()
          ,(apply unio (term (U ...))))]

  [(types* Γ (e_1 e_2) (T ...) (E ...) (U ...))
   (where T_r ,(op-type (term Γ) (term op) (term (T ...))))
   ------------------------------------------- c-op
   (types Γ (c-op op e_1 e_2) T_r ,(apply join-eff (term (E ...))) ()
          ,(apply unio (term (U ...))))]

  ;; A definition of code: from the binder's first world to its second.
  [(types Γ e_b (binder σ W_1 W_2) E_b () U_b)
   (types Γ e_1 T_1 E_1 () U_1)
   (where #t ,(binder-takes? (term σ) (term T_1)))
   (where #t ,(and (code-world (term T_1)) (incl? (term Γ) (code-world (term T_1)) (term W_1))))
   ------------------------------------------- c-define
   (types Γ (c-define e_b e_1) (form W_1 W_2) ,(join-eff (term E_b) (term E_1)) ()
          ,(unio (term U_b) (term U_1)))]

  ;; Forms in sequence: the second starts where the first ends (code of a
  ;; world it includes, starting and ending there).  What the first defines
  ;; is in scope in the second, so they share no binder.
  [(types Γ e_1 T_1 E_1 () U_1)
   (where (form W_1 W_2) ,(as-form (term T_1)))
   (types Γ e_2 T_2 E_2 () U_2)
   (where W_3 ,(match (as-form (term T_2))
                 [`(form ,a ,c) #:when (equal? a (term W_2)) c]
                 [_ (let ([w (code-world (term T_2))])
                      (and w (incl? (term Γ) w (term W_2)) (term W_2)))]))
   (where U ,(disj (term U_1) (term U_2)))
   ------------------------------------------- c-seq
   (types Γ (c-seq e_1 e_2) (form W_1 W_3) ,(join-eff (term E_1) (term E_2)) () U)]

  [(types Γ e T E () U)
   (where (form W_1 W_2) ,(as-form (term T)))
   ------------------------------------------- c-block
   (types Γ (c-block e) (code W_1) E () U)]

  ;; A world and its binder, of a sort, made new; the world may not escape.
  [(where #t ,(wf-world? (term (γ ...)) (term W)))
   (where #f ,(or (bound? (term (γ ...)) (term x_w)) (bound? (term (γ ...)) (term x_b))))
   (where #t ,(wf-type? (term (γ ... (x_w :: world))) (term (binder σ W x_w))))
   (types (γ ... (x_w :: world) (x_b : (binder σ W x_w))) e T E () U)
   (where #f ,(free-in-type? (term x_w) (term T)))
   ------------------------------------------- fresh
   (types (γ ...) (fresh σ (x_w x_b) W e) T E () ,(minus (term U) (list (term x_b))))]

  ;; ---- binders of descriptions in code

  ;; A λ of one parameter, annotated: the annotation is a type of the
  ;; binder's first world (it cannot name the value it annotates), the body
  ;; of its second.  The body may not bind the parameter again.
  ;; A typed parameter's annotation is its type.
  [(types Γ e_b (binder σ W_1 W_2) E_b () U_b)
   (where #t ,(val-sort? (term σ)))
   (types Γ e_d T_d E_d () U_d)
   (where #t ,(let ([w (desc-world (term Γ) 'ty (term T_d))]) (and w (incl? (term Γ) w (term W_1)))))
   (where #t ,(match (term σ) [`(val ,d) (equal? (term T_d) `(tdesc ,d))] [_ #t]))
   (types Γ e_2 T_2 E_2 () U_2)
   (where #t ,(let ([w (code-world (term T_2))]) (and w (incl? (term Γ) w (term W_2)))))
   (where () ,(filter (λ (x) (memq x (term U_2))) (term U_b)))
   (where T ,(match* ((term σ) (tcode-parts (term T_2)))
               [(`(val ,d) (list _ Db Eb)) (typed-result (term Γ) (term W_1) `(-> (,d) ,Eb ,Db) 'pure)]
               [(_ _) (term (code W_1))]))
   ------------------------------------------- c-λ
   (types Γ (c-λ e_b e_d e_2) T ,(join-eff (term E_b) (term E_d) (term E_2)) ()
          ,(unio (term U_b) (term U_d) (term U_2)))]

  ;; A Λ over a type, region or effect variable, and `letregion`: a binder
  ;; of a description's sort, its body in the second world.
  [(types Γ e_b (binder σ W_1 W_2) E_b () U_b)
   (where #t ,(and (sort-kind (term σ)) #t))
   (types Γ e_2 T_2 E_2 () U_2)
   (where #t ,(let ([w (code-world (term T_2))]) (and w (incl? (term Γ) w (term W_2)))))
   (where () ,(filter (λ (x) (memq x (term U_2))) (term U_b)))
   ;; A Λ's body is pure; its type is over the variable that made W_2.
   (where T ,(match (tcode-parts (term T_2))
               [(list _ Db 'pure) (typed-result (term Γ) (term W_1) `(dall ,(term W_2) ,Db) 'pure)]
               [_ (term (code W_1))]))
   ------------------------------------------- c-Λ
   (types Γ (c-Λ σ e_b e_2) T ,(join-eff (term E_b) (term E_2)) ()
          ,(unio (term U_b) (term U_2)))]

  [(types Γ e_b (binder rgn W_1 W_2) E_b () U_b)
   (types Γ e_2 T_2 E_2 () U_2)
   (where #t ,(let ([w (code-world (term T_2))]) (and w (incl? (term Γ) w (term W_2)))))
   (where () ,(filter (λ (x) (memq x (term U_2))) (term U_b)))
   ;; The region's escape: a type naming it is not of W_1's names.
   (where T ,(match (tcode-parts (term T_2))
               [(list _ Db Eb) (typed-result (term Γ) (term W_1) Db Eb)]
               [_ (term (code W_1))]))
   ------------------------------------------- c-letregion
   (types Γ (c-letregion e_b e_2) T ,(join-eff (term E_b) (term E_2)) ()
          ,(unio (term U_b) (term U_2)))]

  [(types Γ e_r T_r E_r () U_r)
   (types Γ e_1 T_1 E_1 () U_1)
   (where W ,(join-worlds (term Γ) (list (desc-world (term Γ) 'rgn (term T_r)) (code-world (term T_1)))))
   (where T ,(match* ((term T_r) (tcode-parts (term T_1)))
               [(`(tdesc ,r) (list _ D E)) `(tcode ,(term W) (box ,r ,D) ,E)]
               [(_ _) (term (code W))]))
   ------------------------------------------- c-new
   (types Γ (c-new e_r e_1) T ,(join-eff (term E_r) (term E_1)) ()
          ,(unio (term U_r) (term U_1)))]

  [(types Γ e T E () U)
   (where W ,(code-world (term T)))
   (where T_r ,(match (tcode-parts (term T))
                 [(list _ `(box ,_ ,D) Ed) `(tcode ,(term W) ,D ,Ed)]
                 [_ (term (code W))]))
   ------------------------------------------- c-get
   (types Γ (c-get e) T_r E () U)]

  [(types Γ e_1 T_1 E_1 () U_1)
   (types Γ e_d T_d E_d () U_d)
   (where W_d ,(for/or ([σ '(ty rgn eff)]) (desc-world (term Γ) σ (term T_d))))
   (where W ,(join-worlds (term Γ) (list (code-world (term T_1)) (term W_d))))
   ;; Instantiated at a description of the sort its variable is.
   (where T ,(match* ((tcode-parts (term T_1)) (term T_d))
               [((list _ `(dall ,w ,D) Ed) `(tdesc ,A))
                #:when (made-by? (term Γ) (desc-sort A) w)
                (typed-result (term Γ) (term W) (subst-desc D w A) Ed)]
               [(_ _) (term (code W))]))
   ------------------------------------------- c-inst
   (types Γ (c-inst e_1 e_d) T ,(join-eff (term E_1) (term E_d)) ()
          ,(unio (term U_1) (term U_d)))]

  ;; Descriptions: a binder of a description's sort named; constants, of
  ;; no world; and types built of descriptions.
  [(types Γ e (binder σ W_1 W_2) E () U)
   (where #t ,(and (sort-kind (term σ)) #t))
   (where D ,(match (term σ) ['ty (term (tvar W_2))] ['rgn (term (rvar W_2))] ['eff (term (evar W_2))]))
   ------------------------------------------- d-ref
   (types Γ (d-ref e) (tdesc D) E () ,(if (symbol? (term e)) '() (term U)))]

  [------------------------------- d-int
   (types Γ (d-int) (tdesc int) pure () ())]
  [------------------------------- d-bool
   (types Γ (d-bool) (tdesc bool) pure () ())]
  [------------------------------- d-pure
   (types Γ (d-pure) (tdesc pure) pure () ())]
  [------------------------------- d-io
   (types Γ (d-io) (tdesc io) pure () ())]

  [(types Γ e_r T_r E_r () U_r)
   (types Γ e_t T_t E_t () U_t)
   (where W ,(join-worlds (term Γ) (list (desc-world (term Γ) 'rgn (term T_r))
                                         (desc-world (term Γ) 'ty (term T_t)))))
   (where T ,(match* ((term T_r) (term T_t))
               [(`(tdesc ,r) `(tdesc ,t)) `(tdesc (box ,r ,t))]
               [(_ _) (term (desc ty W))]))
   ------------------------------------------- d-box
   (types Γ (d-box e_r e_t) T ,(join-eff (term E_r) (term E_t)) ()
          ,(unio (term U_r) (term U_t)))]

  [(types Γ e_a T_a E_a () U_a)
   (types Γ e_e T_e E_e () U_e)
   (types Γ e_r T_r E_r () U_r)
   (where W ,(join-worlds (term Γ) (list (desc-world (term Γ) 'ty (term T_a))
                                         (desc-world (term Γ) 'eff (term T_e))
                                         (desc-world (term Γ) 'ty (term T_r)))))
   (where T ,(match* ((term T_a) (term T_e) (term T_r))
               [(`(tdesc ,a) `(tdesc ,e) `(tdesc ,r)) `(tdesc (-> (,a) ,e ,r))]
               [(_ _ _) (term (desc ty W))]))
   ------------------------------------------- d-arrow
   (types Γ (d-arrow e_a e_e e_r) T ,(join-eff (term E_a) (term E_e) (term E_r)) ()
          ,(unio (term U_a) (term U_e) (term U_r)))]

  ;; ---- regions, at the value level

  ;; A region for `e` alone: `e`'s type may not name it.
  [(where #f ,(bound? (term (γ ...)) (term x)))
   (types (γ ... (x :: region)) e T E X U)
   (where #f ,(free-in-type? (term x) (term T)))
   (where #f ,(free-in-type? (term x) (term E)))
   ------------------------------------------- letregion
   (types (γ ...) (letregion (x) e) T E () U)]

  [(where #t ,(wf-region? (term Γ) (term ρ)))
   (types Γ e T E () U)
   ------------------------------------------- new
   (types Γ (new ρ e) (box ρ T) E () U)]

  [(types Γ e (box ρ T) E () U)
   ------------------------------------------- get
   (types Γ (get e) T E () U)]

  ;; Clauses taken apart, to type T: empty, where W1 is W2; or a first
  ;; clause's binder, its init, and the rest, from a new world.
  [(types Γ e_s T_s E_s () U_s)
   (where (W_0 W_1 W_2 T_c) ,(match (term T_s)
                               [`(rib ,o ,a ,b) (list o a b `(code ,o))]
                               [`(tele ,a ,b) (list a a b `(code ,a))]
                               [_ #f]))
   (where #t ,(wf-type? (term Γ) (term T)))
   (where (Γ_n T_n) ,(refine (term Γ) (term W_1) (term W_2) (term T)))
   (types Γ_n e_n T_ni E_n () U_n)
   (where #t ,(sub? (term Γ_n) (term T_ni) (term T_n)))
   (where #f ,(ormap (λ (y) (bound? (term Γ) y)) (term (x_w x_b x_c x_r))))
   (where Γ_c ,(append (term Γ)
                       (term ((x_w :: world) (x_b : (binder val W_1 x_w)) (x_c : T_c)))
                       (list (list (term x_r) ':
                                   (match (term T_s)
                                     [`(rib ,o ,_ ,b) `(rib ,o ,(term x_w) ,b)]
                                     [`(tele ,_ ,b) `(tele ,(term x_w) ,b)])))))
   (types Γ_c e_c T_ci E_c () U_c)
   (where #t ,(sub? (term Γ_c) (term T_ci) (term T)))
   (where #f ,(free-in-type? (term x_w) (term T)))
   (where U ,(disj (term U_s) (unio (term U_n) (minus (term U_c) (term (x_b x_r))))))
   ------------------------------------------- rib-case
   (types Γ (rib-case e_s T e_n ((x_w x_b x_c x_r) e_c)) T
          ,(join-eff (term E_s) (term E_n) (term E_c)) () U)])

(define-judgment-form FX
  #:mode (body I I I O O)
  #:contract (body Γ e T E U)
  [(types Γ e T_e E () U)
   (where #t ,(sub? (term Γ) (term T_e) (term T)))
   ------------------------------------------- body
   (body Γ e T E U)])

(define-judgment-form FX
  #:mode (arm I I I I O O)
  #:contract (arm Γ T T any E U)
  [(where (Γ_a T_a e) ,(arm-env (term Γ) (term T_s) (term T) (term any_arm)))
   (types Γ_a e T_e E () U)
   (where #t ,(sub? (term Γ_a) (term T_e) (term T_a)))
   ------------------------------------------- arm
   (arm Γ T_s T any_arm E U)])

(define-judgment-form FX
  #:mode (types* I I O O O)
  #:contract (types* Γ (e ...) (T ...) (E ...) (U ...))
  [------------------------------- nil
   (types* Γ () () () ())]
  [(types Γ e_1 T_1 E_1 () U_1)
   (types* Γ (e ...) (T ...) (E ...) (U ...))
   ------------------------------- cons
   (types* Γ (e_1 e ...) (T_1 T ...) (E_1 E ...) (U_1 U ...))])

;; ---- code taken apart

(define (form-only? T) (match T [`(form ,a ,b) (not (equal? a b))] [_ #f]))

;; Code's type with its type forgotten: what an arm that cannot be reached
;; is checked against.
(define (erase T) (match T [`(tcode ,w ,_ ,_) `(code ,w)] [_ T]))

;; D learnt to be the constant C: Γ and T with it, or 'absurd.  A
;; description variable is refined; a rigid one, `(tvar W)`, or another
;; constant, cannot be C.
(define (refine-desc Γ D C T)
  (cond [(equal? D C) (list Γ T)]
        [(and (symbol? D) (match (lookup-kind Γ D) [`(dty ,_) #t] [_ #f]))
         (list (subst (filter (λ (g) (not (eq? (first g) D))) Γ) D C) (subst T D C))]
        [else 'absurd]))

;; An arm: its environment, the type its body must have, and its body.
(define (arm-env Γ T_s T arm)
  (define (bound-ok? xs) (not (ormap (λ (x) (bound? Γ x)) xs)))
  (define (with Γ1 T1 binds b)
    (list (append Γ1 binds) T1 b))
  (match* (T_s arm)
    [(_ `(else ,b)) (list Γ T b)]
    ;; Layer 2: parts are code of the world; nothing is learnt.
    [(`(,(or 'code 'form) ,w . ,_) `(,p ,b))
     (define C `(code ,w))
     (and (bound-ok? (flatten (cdr p)))
          (match p
            [`(int-lit ,x) (with Γ T `((,x : int)) b)]
            [`(bool-lit ,x) (with Γ T `((,x : bool)) b)]
            [`(,(or 'plus 'less) ,x ,y) (with Γ T `((,x : ,C) (,y : ,C)) b)]
            [`(if ,c ,x ,y) (with Γ T `((,c : ,C) (,x : ,C) (,y : ,C)) b)]
            [`(app (,τ) ,f ,a) (with Γ T `((,f : ,C) (,a : ,C)) b)]))]
    ;; Layer 3: the constructor's type, learnt.
    [(`(tcode ,w ,D ,E) `(,p ,b))
     (define (part d) `(tcode ,w ,d ,E))
     (define (learn C binds)
       (match (refine-desc Γ D C T)
         ['absurd (list (append Γ (erase-binds binds w)) (erase T) b)]
         [(list Γ1 T1) (with Γ1 T1 (subst binds D C) b)]))
     (and (bound-ok? (flatten (cdr p)))
          (match p
            [`(int-lit ,x) (learn 'int `((,x : int)))]
            [`(bool-lit ,x) (learn 'bool `((,x : bool)))]
            [`(plus ,x ,y) (learn 'int `((,x : ,(part 'int)) (,y : ,(part 'int))))]
            [`(less ,x ,y) (learn 'bool `((,x : ,(part 'int)) (,y : ,(part 'int))))]
            [`(if ,c ,x ,y) (with Γ T `((,c : ,(part 'bool)) (,x : ,(part D)) (,y : ,(part D))) b)]
            ;; The argument's type is existential: a description variable
            ;; of the arm alone, which may not leave it.
            [`(app (,τ) ,f ,a)
             (and (not (free-in-type? τ T))
                  (with Γ T `((,τ :: (dty ,w)) (,f : ,(part `(-> (,τ) ,E ,D))) (,a : ,(part τ))) b))]))]
    [(_ _) #f]))
(define (erase-binds binds w)
  (for/list ([g binds]) (match g [`(,x : (tcode ,_ ,_ ,_)) `(,x : (code ,w))] [_ g])))

;; The type of closed `e`, its effect and what it defines, or #f; the
;; judgment is deterministic, so at most one.
(define (type-of e [Γ '()])
  (match (judgment-holds (types ,Γ ,e T E X U) (T E X))
    [(list r) r]
    ['() #f]
    [rs (error 'type-of "more than one derivation: ~s" rs)]))

;; ------------------------------------------------------------ running

(define-extended-language FX-run FX
  (v ::= n b unit (λ ((x T) ...) e) (Λ (x κ) e) (bnd x) cv dv (boxv v)
     (alt-v variable v ...) (list-v v ...)
     (rib-v ((bnd x) (quoted any)) ...))
  (cv ::= (c-lit n) (c-lit b) (c-ref (bnd x)) (c-name (bnd x)) (c-let (bnd x) cv cv) (c-app cv ...)
      (c-if cv cv cv) (c-op op cv cv) (c-define (bnd x) cv) (c-seq cv cv)
      (c-block cv) (quoted any)
      (c-λ (bnd x) dv cv) (c-Λ σ (bnd x) cv) (c-letregion (bnd x) cv)
      (c-new dv cv) (c-get cv) (c-inst cv dv))
  (dv ::= (d-ref (bnd x)) (d-int) (d-bool) (d-pure) (d-io) (d-box dv dv)
      (d-arrow dv dv dv) (quoted any))
  (C ::= hole (v ... C e ...) (if C e e) (op C e) (op v C) (print C)
     (inst C A) (let ((x C)) e) (define x C) (seq C e ...) (block C)
     (new ρ C) (get C)
     (c-lit C) (c-ref C) (c-let C e e) (c-let v C e) (c-let v v C)
     (c-app v ... C e ...) (c-if v ... C e ...) (c-op op C e) (c-op op v C)
     (c-define C e) (c-define v C) (c-seq C e) (c-seq v C) (c-block C)
     (c-λ C e e) (c-λ v C e) (c-λ v v C) (c-Λ σ C e) (c-Λ σ v C)
     (c-letregion C e) (c-letregion v C) (c-new C e) (c-new v C) (c-get C)
     (c-inst C e) (c-inst v C)
     (d-ref C) (d-box C e) (d-box v C) (d-arrow C e e) (d-arrow v C e) (d-arrow v v C)
     (rib-case C T e ((x x x x) e))
     (code-case C T any ...) (c-name C)
     (alt-case C T any ...) (list-case C T e any)))

(define name-count 0)
(define (fresh-name base)
  (set! name-count (add1 name-count))
  (string->symbol (format "~a#~a" base name-count)))

(define red
  (reduction-relation
   FX-run #:domain e
   (--> (in-hole C ((λ ((x T) ...) e) v ...))
        (in-hole C ,(for/fold ([e (term e)]) ([x (term (x ...))] [v (term (v ...))]) (subst e x v)))
        (side-condition (= (length (term (x ...))) (length (term (v ...)))))
        β)
   (--> (in-hole C (inst (Λ (x κ) e) A)) (in-hole C ,(subst (term e) (term x) (term A))) inst)
   (--> (in-hole C (fix (x T) v)) (in-hole C ,(subst (term v) (term x) (term (fix (x T) v)))) fix)
   (--> (in-hole C (if #t e_1 e_2)) (in-hole C e_1) if-t)
   (--> (in-hole C (if #f e_1 e_2)) (in-hole C e_2) if-f)
   (--> (in-hole C (+ n_1 n_2)) (in-hole C ,(+ (term n_1) (term n_2))) plus)
   (--> (in-hole C (< n_1 n_2)) (in-hole C ,(< (term n_1) (term n_2))) less)
   (--> (in-hole C (print n)) (in-hole C unit) print)
   (--> (in-hole C (let ((x v)) e)) (in-hole C ,(subst (term e) (term x) (term v))) let)
   (--> (in-hole C (seq (define x v) e_1 e ...))
        (in-hole C (seq ,@(subst-seq (term (e_1 e ...)) (term x) (term v)))) define)
   (--> (in-hole C (seq (define x v))) (in-hole C unit) define-last)
   (--> (in-hole C (seq v e_1 e ...)) (in-hole C (seq e_1 e ...)) seq)
   (--> (in-hole C (seq v)) (in-hole C v) seq-1)
   (--> (in-hole C (block v)) (in-hole C v) block)
   ;; Regions are erased: every region is the heap at run time.
   (--> (in-hole C (letregion (x) e)) (in-hole C ,(subst (term e) (term x) 'heap)) letregion)
   (--> (in-hole C (new ρ v)) (in-hole C (boxv v)) new)
   (--> (in-hole C (get (boxv v))) (in-hole C v) get)
   (--> (in-hole C (fresh σ (x_w x_b) W e))
        (in-hole C ,(subst (subst (term e) (term x_b) `(bnd ,(fresh-name (term x_b))))
                           (term x_w) 'empty))
        fresh)
   (--> (in-hole C (code-case v T any ...)) (in-hole C ,(code-case-step (term v) (term (any ...))))
        code-case)
   (--> (in-hole C (alt-case (alt-v variable_t v ...) T any ...))
        (in-hole C ,(match (assq (term variable_t) (map (λ (a) (cons (car (car a)) a)) (term (any ...))))
                      [(cons _ `((,_ . ,xs) ,b))
                       (for/fold ([b b]) ([x xs] [v (term (v ...))]) (subst b x v))]))
        alt-case)
   (--> (in-hole C (list-case (list-v) T e_n any)) (in-hole C e_n) list-nil)
   (--> (in-hole C (list-case (list-v v_1 v ...) T e_n ((x_1 x_r) e_c)))
        (in-hole C ,(subst (subst (term e_c) (term x_1) (term v_1)) (term x_r) (term (list-v v ...))))
        list-cons)
   (--> (in-hole C (rib-case (rib-v) T e_n any)) (in-hole C e_n) rib-nil)
   (--> (in-hole C (rib-case (rib-v (v_b v_c) any_r ...) T e_n ((x_w x_b x_c x_r) e_c)))
        (in-hole C ,(for/fold ([e (term e_c)])
                              ([x (term (x_w x_b x_c x_r))]
                               [v (term (empty v_b v_c (rib-v any_r ...)))])
                      (subst e x v)))
        rib-cons)))

;; The arm a code value takes, its parts put for its names.  Description
;; variables are erased at run time, as `inst`'s arguments are.
(define (code-case-step v arms)
  (define (find tag) (for/first ([a arms] #:when (and (pair? (car a)) (eq? (caar a) tag))) a))
  (define (put b xs vs) (for/fold ([b b]) ([x xs] [v vs]) (subst b x v)))
  (define else-body (for/first ([a arms] #:when (eq? (car a) 'else)) (second a)))
  (define (try tag parts)
    (match (find tag)
      [`((,_ (,τ) . ,xs) ,b) #:when (eq? tag 'app) (put (subst b τ 'int) xs parts)]
      [`((,_ . ,xs) ,b) (put b xs parts)]
      [#f else-body]))
  (match v
    [`(c-lit ,(? exact-integer? n)) (try 'int-lit (list n))]
    [`(c-lit ,(? boolean? b)) (try 'bool-lit (list b))]
    [`(c-op + ,a ,b) (try 'plus (list a b))]
    [`(c-op < ,a ,b) (try 'less (list a b))]
    [`(c-if ,c ,a ,b) (try 'if (list c a b))]
    [`(c-app ,f ,a) (try 'app (list f a))]
    [_ else-body]))

;; A `seq` in a `seq`'s place spliced into it: what it defines is defined
;; for what follows (a `seq` is associative); a macro's forms arrive so.
(define (flatten-seqs e)
  (match e
    [`(quoted ,_) e]
    [`(seq . ,es)
     `(seq . ,(append* (for/list ([f es])
                         (match (flatten-seqs f) [`(seq . ,in) in] [g (list g)]))))]
    [(? list?) (map flatten-seqs e)]
    [_ e]))

;; The value of `e`, or an error if it is stuck or not one.
(define (run e)
  (let loop ([e (flatten-seqs e)] [fuel 100000])
    (define next (apply-reduction-relation red e))
    (cond [(null? next)
           (if (redex-match? FX-run v e) e (error 'run "stuck: ~s" e))]
          [(> (length next) 1) (error 'run "not deterministic at ~s" e)]
          [(zero? fuel) (error 'run "out of fuel")]
          [else (loop (car next) (sub1 fuel))])))
