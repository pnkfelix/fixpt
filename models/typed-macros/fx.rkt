#lang racket
;; μFX: a model of one checker for values and macros (docs/requests/
;; macros-as-typed-procedures.md, the bridge; the user's "a unified system",
;; 2026-12-17).
;;
;; Two ideas are modelled together:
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
;; The same judgment, `types`, checks a transformer at its definition and
;; the program its uses expand to.

(require redex/reduction-semantics)
(provide (all-defined-out))

(define-language FX
  (e ::= x n b unit
     (λ ((x T) ...) e) (e e ...) (if e e e) (op e e) (print e)
     (Λ (x κ) e) (inst e A)
     (let ((x e)) e)
     (define x e) (seq e e ...) (block e)
     ;; code
     (c-lit e) (c-ref e) (c-let e e e) (c-app e e ...) (c-if e e e)
     (c-op op e e) (c-define e e) (c-seq e e) (c-block e)
     (fresh (x x) W e)
     ;; run time only: a binder's name, an operand's code
     (bnd x) (quoted any))
  (n ::= integer)
  (b ::= boolean)
  (op ::= + <)
  (κ ::= type world)
  (A ::= T W)
  (T ::= int bool unit x (-> (T ...) E T) (all (x κ) T)
     (code W) (form W W) (binder W W))
  (W ::= x empty)
  (E ::= pure io)
  (X ::= ((x T) ...))
  (γ ::= (x : T) (x :: κ))
  (Γ ::= (γ ...))
  (x ::= variable-not-otherwise-mentioned))

;; ------------------------------------------------------------ helpers

(define (lookup-type Γ x)
  (for/first ([g (in-list (reverse Γ))] #:when (and (eq? (first g) x) (eq? (second g) ':)))
    (third g)))
(define (lookup-kind Γ x)
  (for/first ([g (in-list (reverse Γ))] #:when (and (eq? (first g) x) (eq? (second g) '::)))
    (third g)))
(define (bound? Γ x) (for/or ([g Γ]) (eq? (first g) x)))

(define (join-eff . es) (if (memq 'io es) 'io 'pure))

;; W1 ⊆ W2: equal, empty, or by a chain of binders in Γ.
(define (incl? Γ w1 w2 [seen '()])
  (cond [(equal? w1 w2) #t]
        [(eq? w1 'empty) #t]
        [(memq w1 seen) #f]
        [else (for/or ([g Γ])
                (match g
                  [`(,_ : (binder ,a ,b)) (and (equal? a w1) (incl? Γ b w2 (cons w1 seen)))]
                  [_ #f]))]))

;; Code's world, a `(form W W)` read as code of W.
(define (code-world T)
  (match T [`(code ,w) w] [`(form ,w ,w) w] [_ #f]))
(define (as-form T)
  (match T [`(code ,w) `(form ,w ,w)] [`(form ,a ,b) T] [_ #f]))

;; The least of several codes' worlds, if they are ordered.
(define (join-code Γ Ts)
  (define ws (map code-world Ts))
  (and (andmap values ws)
       (let loop ([acc 'empty] [ws ws])
         (cond [(null? ws) `(code ,acc)]
               [(incl? Γ acc (car ws)) (loop (car ws) (cdr ws))]
               [(incl? Γ (car ws) acc) (loop acc (cdr ws))]
               [else #f]))))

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
    [`(let ((,y ,e1)) ,body) `(let ((,y ,(subst e1 x v))) ,(if (eq? y x) body (subst body x v)))]
    [`(fresh (,w ,y) ,W ,body)
     `(fresh (,w ,y) ,(subst W x v) ,(if (memq x (list w y)) body (subst body x v)))]
    [`(define ,y ,e1) `(define ,y ,(subst e1 x v))]
    [`(seq . ,es) `(seq . ,(subst-seq es x v))]
    [(? list?) (for/list ([s e]) (subst s x v))]
    [_ e]))
(define (subst-seq es x v)
  (match es
    ['() '()]
    [(cons `(define ,y ,e1) rest)
     (cons `(define ,y ,(subst e1 x v)) (if (eq? y x) rest (subst-seq rest x v)))]
    [(cons e1 rest) (cons (subst e1 x v) (subst-seq rest x v))]))

;; Free variables of a type, and well-formedness at a kind.
(define (wf-type? Γ T)
  (match T
    [(or 'int 'bool 'unit) #t]
    [(? symbol?) (eq? (lookup-kind Γ T) 'type)]
    [`(-> ,Ts ,_ ,R) (and (andmap (λ (t) (wf-type? Γ t)) Ts) (wf-type? Γ R))]
    [`(all (,x ,k) ,B) (and (not (bound? Γ x)) (wf-type? (append Γ `((,x :: ,k))) B))]
    [`(code ,w) (wf-world? Γ w)]
    [`(form ,a ,b) (and (wf-world? Γ a) (wf-world? Γ b))]
    [`(binder ,a ,b) (and (wf-world? Γ a) (wf-world? Γ b))]
    [_ #f]))
(define (wf-world? Γ w) (or (eq? w 'empty) (eq? (lookup-kind Γ w) 'world)))
(define (wf-arg? Γ A k) (if (eq? k 'world) (wf-world? Γ A) (wf-type? Γ A)))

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
    ;; Forms that define nothing are an expression.
    [(`(form ,a ,a) `(code ,b)) (incl? Γ a b)]
    [(`(-> ,As ,e1 ,R1) `(-> ,Bs ,e2 ,R2))
     (and (= (length As) (length Bs))
          (andmap (λ (a b) (sub? Γ b a)) As Bs)
          (or (eq? e1 'pure) (eq? e2 'io))
          (sub? Γ R1 R2))]
    [(`(all (,x ,k) ,B1) `(all (,y ,k) ,B2))
     (sub? (append Γ `((,x :: ,k))) B1 (if (eq? x y) B2 (subst B2 y x)))]
    [(_ _) #f]))

;; ------------------------------------------------------------ the judgment

(define-judgment-form FX
  #:mode (types I I O O O)
  #:contract (types Γ e T E X)

  [(where T ,(lookup-type (term Γ) (term x)))
   ------------------------------------------- var
   (types Γ x T pure ())]

  [------------------------------- int
   (types Γ n int pure ())]
  [------------------------------- bool
   (types Γ b bool pure ())]
  [------------------------------- unit
   (types Γ unit unit pure ())]

  ;; A λ's body is a block: what it defines stays in it.
  [(where #t ,(andmap (λ (t) (wf-type? (term (γ ...)) t)) (term (T ...))))
   (where #t ,(not (check-duplicates (term (x ...)))))
   (types (γ ... (x : T) ...) e T_r E X)
   ------------------------------------------- lam
   (types (γ ...) (λ ((x T) ...) e) (-> (T ...) E T_r) pure ())]

  [(types Γ e_f (-> (T ...) E_f T_r) E_0 ())
   (types* Γ (e ...) (T_a ...) (E ...))
   (where #t ,(and (= (length (term (T ...))) (length (term (T_a ...))))
                   (andmap (λ (a p) (sub? (term Γ) a p)) (term (T_a ...)) (term (T ...)))))
   ------------------------------------------- app
   (types Γ (e_f e ...) T_r ,(apply join-eff (term (E_f E_0 E ...))) ())]

  [(types Γ e_1 bool E_1 ())
   (types Γ e_2 T_2 E_2 ())
   (types Γ e_3 T_3 E_3 ())
   (where T ,(cond [(sub? (term Γ) (term T_3) (term T_2)) (term T_2)]
                   [(sub? (term Γ) (term T_2) (term T_3)) (term T_3)]
                   [else #f]))
   ------------------------------------------- if
   (types Γ (if e_1 e_2 e_3) T ,(join-eff (term E_1) (term E_2) (term E_3)) ())]

  [(types Γ e_1 int E_1 ())
   (types Γ e_2 int E_2 ())
   ------------------------------------------- op
   (types Γ (op e_1 e_2) ,(if (eq? (term op) '+) 'int 'bool)
          ,(join-eff (term E_1) (term E_2)) ())]

  [(types Γ e int E ())
   ------------------------------------------- print
   (types Γ (print e) unit io ())]

  [(where #f ,(bound? (term (γ ...)) (term x)))
   (types (γ ... (x :: κ)) e T pure ())
   ------------------------------------------- tlam
   (types (γ ...) (Λ (x κ) e) (all (x κ) T) pure ())]

  [(types Γ e (all (x κ) T) E ())
   (where #t ,(wf-arg? (term Γ) (term A) (term κ)))
   ------------------------------------------- inst
   (types Γ (inst e A) ,(subst (term T) (term x) (term A)) E ())]

  ;; A `let`'s body is a block.
  [(types (γ ...) e_1 T_1 E_1 ())
   (types (γ ... (x : T_1)) e_2 T_2 E_2 X)
   ------------------------------------------- let
   (types (γ ...) (let ((x e_1)) e_2) T_2 ,(join-eff (term E_1) (term E_2)) ())]

  ;; Definitions as an effect: a `define` defines; a `seq` checks what
  ;; follows with it; a `block` masks it.
  [(types Γ e T E ())
   ------------------------------------------- define
   (types Γ (define x e) unit E ((x T)))]

  [(types Γ e T E X)
   ------------------------------------------- seq-1
   (types Γ (seq e) T E X)]

  [(types (γ ...) e_1 T_1 E_1 ((x_1 T_x1) ...))
   (types (γ ... (x_1 : T_x1) ...) (seq e_2 e ...) T E ((x_2 T_x2) ...))
   ------------------------------------------- seq-n
   (types (γ ...) (seq e_1 e_2 e ...) T ,(join-eff (term E_1) (term E))
          ((x_1 T_x1) ... (x_2 T_x2) ...))]

  [(types Γ e T E X)
   ------------------------------------------- block
   (types Γ (block e) T E ())]

  ;; ---- code over worlds

  [(types Γ e int E ())
   ------------------------------------------- c-lit
   (types Γ (c-lit e) (code empty) E ())]

  [(types Γ e (binder W_1 W_2) E ())
   ------------------------------------------- c-ref
   (types Γ (c-ref e) (code W_2) E ())]

  ;; The init in the binder's first world, the body in its second.
  [(types Γ e_b (binder W_1 W_2) E_b ())
   (types Γ e_1 T_1 E_1 ())
   (types Γ e_2 T_2 E_2 ())
   (where #t ,(and (code-world (term T_1)) (incl? (term Γ) (code-world (term T_1)) (term W_1))))
   (where #t ,(and (code-world (term T_2)) (incl? (term Γ) (code-world (term T_2)) (term W_2))))
   ------------------------------------------- c-let
   (types Γ (c-let e_b e_1 e_2) (code W_1) ,(join-eff (term E_b) (term E_1) (term E_2)) ())]

  [(types* Γ (e ...) (T ...) (E ...))
   (where (code W) ,(join-code (term Γ) (term (T ...))))
   ------------------------------------------- c-app
   (types Γ (c-app e ...) (code W) ,(apply join-eff 'pure (term (E ...))) ())]

  [(types* Γ (e_1 e_2 e_3) (T ...) (E ...))
   (where (code W) ,(join-code (term Γ) (term (T ...))))
   ------------------------------------------- c-if
   (types Γ (c-if e_1 e_2 e_3) (code W) ,(apply join-eff (term (E ...))) ())]

  [(types* Γ (e_1 e_2) (T ...) (E ...))
   (where (code W) ,(join-code (term Γ) (term (T ...))))
   ------------------------------------------- c-op
   (types Γ (c-op op e_1 e_2) (code W) ,(apply join-eff (term (E ...))) ())]

  ;; A definition of code: from the binder's first world to its second.
  [(types Γ e_b (binder W_1 W_2) E_b ())
   (types Γ e_1 T_1 E_1 ())
   (where #t ,(and (code-world (term T_1)) (incl? (term Γ) (code-world (term T_1)) (term W_1))))
   ------------------------------------------- c-define
   (types Γ (c-define e_b e_1) (form W_1 W_2) ,(join-eff (term E_b) (term E_1)) ())]

  ;; Forms in sequence: the second starts where the first ends (code of a
  ;; world it includes, starting and ending there).
  [(types Γ e_1 T_1 E_1 ())
   (where (form W_1 W_2) ,(as-form (term T_1)))
   (types Γ e_2 T_2 E_2 ())
   (where W_3 ,(match (as-form (term T_2))
                 [`(form ,a ,c) #:when (equal? a (term W_2)) c]
                 [_ (let ([w (code-world (term T_2))])
                      (and w (incl? (term Γ) w (term W_2)) (term W_2)))]))
   ------------------------------------------- c-seq
   (types Γ (c-seq e_1 e_2) (form W_1 W_3) ,(join-eff (term E_1) (term E_2)) ())]

  [(types Γ e T E ())
   (where (form W_1 W_2) ,(as-form (term T)))
   ------------------------------------------- c-block
   (types Γ (c-block e) (code W_1) E ())]

  ;; A world and its binder, made new; the world may not escape.
  [(where #t ,(wf-world? (term (γ ...)) (term W)))
   (where #f ,(or (bound? (term (γ ...)) (term x_w)) (bound? (term (γ ...)) (term x_b))))
   (types (γ ... (x_w :: world) (x_b : (binder W x_w))) e T E ())
   (where #f ,(free-in-type? (term x_w) (term T)))
   ------------------------------------------- fresh
   (types (γ ...) (fresh (x_w x_b) W e) T E ())])

(define-judgment-form FX
  #:mode (types* I I O O)
  #:contract (types* Γ (e ...) (T ...) (E ...))
  [------------------------------- nil
   (types* Γ () () ())]
  [(types Γ e_1 T_1 E_1 ())
   (types* Γ (e ...) (T ...) (E ...))
   ------------------------------- cons
   (types* Γ (e_1 e ...) (T_1 T ...) (E_1 E ...))])

;; The type of closed `e`, its effect and what it defines, or #f; the
;; judgment is deterministic, so at most one.
(define (type-of e [Γ '()])
  (match (judgment-holds (types ,Γ ,e T E X) (T E X))
    [(list r) r]
    ['() #f]
    [rs (error 'type-of "more than one derivation: ~s" rs)]))

;; ------------------------------------------------------------ running

(define-extended-language FX-run FX
  (v ::= n b unit (λ ((x T) ...) e) (Λ (x κ) e) (bnd x) cv)
  (cv ::= (c-lit n) (c-ref (bnd x)) (c-let (bnd x) cv cv) (c-app cv ...)
      (c-if cv cv cv) (c-op op cv cv) (c-define (bnd x) cv) (c-seq cv cv)
      (c-block cv) (quoted any))
  (C ::= hole (v ... C e ...) (if C e e) (op C e) (op v C) (print C)
     (inst C A) (let ((x C)) e) (define x C) (seq C e ...) (block C)
     (c-lit C) (c-ref C) (c-let C e e) (c-let v C e) (c-let v v C)
     (c-app v ... C e ...) (c-if v ... C e ...) (c-op op C e) (c-op op v C)
     (c-define C e) (c-define v C) (c-seq C e) (c-seq v C) (c-block C)))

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
   (--> (in-hole C (fresh (x_w x_b) W e))
        (in-hole C ,(subst (subst (term e) (term x_b) `(bnd ,(fresh-name (term x_b))))
                           (term x_w) 'empty))
        fresh)))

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
