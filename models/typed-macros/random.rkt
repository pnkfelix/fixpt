#lang racket
;; Random templates against the claims (README.md, "Claims"):
;;
;;   scoping: a template the judgment accepts at its signature expands every
;;     use to a term whose free names are the use's, and a form defines what
;;     its signature says it does (the forms after it see those names);
;;   and, measured: how many refused templates would have expanded well
;;     scoped anyway (what the types cost), and how often an accepted one
;;     binds one binder twice on a path (the one place names and de Bruijn
;;     indices read a template differently).
;;
;; Run: racket random.rkt [tries]

(require redex/reduction-semantics "fx.rkt" "expand.rkt")
(provide sorts-ok?)

(define-extended-language Tmpl FX
  (t ::= o o (c-ref β) (c-lit 0) (c-let β t t) (c-op + t t) (c-if t t t)
     (fresh σ (w y) W t) (c-define β t) (c-seq t t) (c-block t)
     (c-λ β d t) (c-Λ σ β t) (c-letregion β t) (c-get (c-new d t)))
  (d ::= (d-ref β) (d-int) (d-box d d) (d-arrow d (d-pure) d))
  (β ::= y z1 z2)
  (W ::= s s1 s2 w empty)
  (o ::= i bo))

;; Five signatures: an expression (`let1`'s), forms (`define-chain`'s), an
;; expression binding a type variable, then a value (`poly-λ`'s); and, at
;; Layer 3, typed: an `int` expression binding an `int` and a `bool`, and
;; the identity over a type variable.  For the typed, the type the use's
;; program has when the claim holds.
(define sigs
  (list
   (list 'expr
         '(all (s world) (all (s1 world) (all (s2 world)
            (-> ((binder val s s1) (binder val s1 s2) (code s) (code s1)) pure (code s)))))
         #f)
   (list 'form
         '(all (s world) (all (s1 world) (all (s2 world)
            (-> ((binder val s s1) (binder val s1 s2) (code s) (code s1)) pure (form s s2)))))
         #f)
   (list 'poly
         '(all (s world) (all (s1 world) (all (s2 world)
            (-> ((binder ty s s1) (binder val s1 s2) (code s) (code s2)) pure (code s)))))
         #f)
   (list 'typed
         '(all (s world) (all (s1 world) (all (s2 world)
            (-> ((binder (val int) s s1) (binder (val bool) s1 s2) (tcode s int io) (tcode s1 bool io))
                pure (tcode s int io)))))
         'int)
   (list 'poly3
         '(all (s world) (all (s1 world) (all (s2 world)
            (-> ((binder ty s s1) (binder (val (tvar s1)) s1 s2) (tcode s int io) (tcode s2 (tvar s1) io))
                pure (tcode s (dall s1 (-> ((tvar s1)) io (tvar s1))) pure)))))
         'int)
   ;; A name of the definition site, `u`, which the use shadows.
   (list 'mod
         '(all (s world) (all (s1 world) (all (s2 world)
            (-> ((binder val s s1) (binder val s1 s2) (code s) (code s1) (has s u)) pure (code s)))))
         #f)
   ;; Code taken apart: polymorphic in the operand's type, used at `int`
   ;; and `bool`.
   (list 'fold
         '(all (s world) (all (τ (dty s)) (-> ((tcode s τ io)) pure (tcode s τ io))))
         'int)))

;; The transformer at a signature: parameters `z1 z2 i bo`, of its types.
(define (transformer sig body)
  (match sig
    [`(all (s world) (all (τ (dty s)) (-> ,Ps pure ,_)))
     `(Λ (s world) (Λ (τ (dty s)) (λ ((i ,(first Ps))) ,body)))]
    [`(all (s world) (all (s1 world) (all (s2 world) (-> ,Ps pure ,_))))
     `(Λ (s world) (Λ (s1 world) (Λ (s2 world)
        (λ ,(map list (take '(z1 z2 i bo h) (length Ps)) Ps) ,body))))]))

;; A use in a program with `u` defined; for a form, what follows names both
;; of its binders.
(define (use-program kind)
  (match kind
    ['typed '(seq (define u 5) (m p q (+ u 1) (< p u)))]
    ['poly3 '(seq (define u 5) ((inst (m p q (+ u 1) q) int) 3))]
    ['mod '(seq (define u 5) (let ((u #t)) (m p q 1 (+ p 1))))]
    ['fold '(seq (define u 5)
                 (+ (m (+ 1 (+ u 2)))
                    (+ (m (if (< 1 2) u 4))
                       (if (m (< 1 u)) (m 1) 0))))]
    [_ `(seq (define u 5)
             (m p q (+ u 1) ,(if (eq? kind 'poly) '(+ ((λ ((v p)) v) q) u) '(+ p u)))
             ,@(if (eq? kind 'form) '((+ p q)) '()))]))

;; Rebinding: a `let` or `define` of a name some enclosing binding has.
(define (rebinds? e [bound '()])
  (match e
    [`(let ((,x ,e1)) ,b) (or (memq x bound) (rebinds? e1 bound) (rebinds? b (cons x bound)))]
    [`(λ ((,x ,_)) ,b) (or (memq x bound) (rebinds? b (cons x bound)))]
    [`(,(or 'Λ 'letregion) (,x . ,_) ,b) (or (memq x bound) (rebinds? b (cons x bound)))]
    [`(seq . ,fs)
     (let loop ([fs fs] [bound bound])
       (match fs
         ['() #f]
         [(cons `(define ,x ,e1) rest)
          (or (memq x bound) (rebinds? e1 bound) (loop rest (cons x bound)))]
         [(cons f rest) (or (rebinds? f bound) (loop rest bound))]))]
    [(? list?) (ormap (λ (s) (rebinds? s bound)) e)]
    [_ #f]))

;; Every name used at its sort: a value where a value goes, a type, region
;; or effect variable where one of those goes.
(define (sorts-ok? e [env '()])
  (define (at x want) (match (assq x env) [#f #t] [(cons _ σ) (memq σ want)]))
  (define (desc d want)
    (match d
      [(? symbol? x) (at x want)]
      [`(-> ,As ,E ,R) (and (andmap (λ (a) (desc a '(ty))) As) (desc E '(eff)) (desc R '(ty)))]
      [`(box ,ρ ,T) (and (desc ρ '(rgn)) (desc T '(ty)))]
      [_ #t]))
  (match e
    [(? symbol? x) (at x '(val))]
    [`(λ ,ps ,b) (and (andmap (λ (p) (desc (second p) '(ty))) ps)
                      (sorts-ok? b (append (map (λ (p) (cons (first p) 'val)) ps) env)))]
    [`(Λ (,a ,k) ,b) (sorts-ok? b (cons (cons a (match k ['type 'ty] ['region 'rgn] ['effect 'eff])) env))]
    [`(letregion (,r) ,b) (sorts-ok? b (cons (cons r 'rgn) env))]
    [`(let ((,x ,e1)) ,b) (and (sorts-ok? e1 env) (sorts-ok? b (cons (cons x 'val) env)))]
    [`(seq . ,fs)
     (let loop ([fs fs] [env env])
       (match fs
         ['() #t]
         [(cons `(define ,x ,e1) rest) (and (sorts-ok? e1 env) (loop rest (cons (cons x 'val) env)))]
         [(cons f rest) (and (sorts-ok? f env) (loop rest env))]))]
    [`(new ,ρ ,e1) (and (desc ρ '(rgn)) (sorts-ok? e1 env))]
    [`(inst ,e1 ,A) (and (sorts-ok? e1 env) (desc A '(ty rgn eff)))]
    [`(,(or 'if '+ '< 'get 'block 'print) . ,es) (andmap (λ (x) (sorts-ok? x env)) es)]
    [(? list?) (andmap (λ (x) (sorts-ok? x env)) e)]
    [_ #t]))

(define (well-scoped-expansion kind sig body #:check? check?)
  (with-handlers ([exn:fail? (λ (x) (if check? 'refused 'stuck))])
    (define def
      (if check?
          `(define-syntax m ,sig ,(transformer sig body))
          `(define-syntax m ,sig (Λ (s world) (Λ (s1 world) (Λ (s2 world) 0))))))
    ;; A macro naming `u` is defined after it.
    (define e (expand-program
               (match (use-program kind)
                 [`(seq ,d . ,rest) #:when (eq? kind 'mod) `(seq ,d ,def . ,rest)]
                 [`(seq . ,rest) `(seq ,def . ,rest)])))
    (let ([e (flatten-seqs e)]) (list (null? (free-names e)) (rebinds? e) e))))

;; Without the checker: the transformer run as it is, unchecked.
(define (unchecked-expansion kind sig body expect)
  (with-handlers ([exn:fail? (λ (x) 'stuck)])
    (when (eq? kind 'mod) (error 'unchecked "not measured: evidence needs the checker's expander"))
    (define macros (make-hasheq))
    (hash-set! macros 'm (macro sig (run (transformer sig body)) '()))
    (define e (expand (use-program kind) '() macros))
    (and (null? (free-names (flatten-seqs e)))
         (let ([t (type-of e)])
           (if (and t (or (not expect) (equal? (first t) expect))) 'checks #t)))))

;; Templates, by hand: Redex's own generator almost never makes a chain of
;; definitions, so forms are drawn here with a bias toward them.
(define (pick . xs) (list-ref xs (random (length xs))))
(define binders '(y z1 z2))
(define worlds '(s s1 s2 w empty))
(define sorts '(val val ty rgn eff (val int) (val bool)))
;; Descriptions, `(d-pure)` for an arrow's effect.
(define (gen-d d)
  (if (<= d 0)
      (pick `(d-ref ,(apply pick binders)) '(d-int))
      (case (random 4)
        [(0 1) `(d-ref ,(apply pick binders))]
        [(2) `(d-box (d-ref ,(apply pick binders)) ,(gen-d (sub1 d)))]
        [else `(d-arrow ,(gen-d (sub1 d)) (d-pure) ,(gen-d (sub1 d)))])))
(define extra-leaves (make-parameter '()))
(define (gen-t d)
  (if (<= d 0)
      (apply pick 'i 'bo `(c-ref ,(apply pick binders)) '(c-lit 0) (extra-leaves))
      (let ([d (sub1 d)])
        (case (random 13)
          [(0 1) (apply pick 'i 'bo `(c-ref ,(apply pick binders)) (extra-leaves))]
          [(2) `(c-let ,(apply pick binders) ,(gen-t d) ,(gen-t d))]
          [(3) `(c-op ,(pick '+ '+ '<) ,(gen-t d) ,(gen-t d))]
          [(4) `(c-if ,(gen-t d) ,(gen-t d) ,(gen-t d))]
          [(5) `(fresh ,(apply pick sorts) (w y) ,(apply pick worlds) ,(gen-t d))]
          [(6) `(c-block ,(gen-f d))]
          [(7) `(c-let y ,(gen-t d) ,(gen-t d))]
          [(8) `(c-λ ,(apply pick binders) ,(gen-d d) ,(gen-t d))]
          [(9) `(c-Λ ,(pick 'ty 'rgn 'eff) ,(apply pick binders) ,(gen-t d))]
          [(10) `(c-letregion ,(apply pick binders) ,(gen-t d))]
          [(11) `(c-get (c-new ,(gen-d d) ,(gen-t d)))]
          [else (gen-t d)]))))
;; Templates taking code apart: `code-case` on the operand or a part, arms
;; of every kind, bodies built of the names in scope.
(define arm-count 0)
(define (arm-name b)
  (set! arm-count (add1 arm-count))
  (string->symbol (format "~a~a" b arm-count)))
(define (gen-k d vars)
  (define (v) (apply pick vars))
  (if (<= d 0)
      (pick (v) (v) '(c-lit 1) '(c-lit #t))
      (let ([d (sub1 d)])
        (case (random 8)
          [(0 1 2) (gen-case d vars)]
          [(3) `(c-op ,(pick '+ '<) ,(gen-k d vars) ,(gen-k d vars))]
          [(4) `(c-if ,(gen-k d vars) ,(gen-k d vars) ,(gen-k d vars))]
          [(5) `(c-app ,(gen-k d vars) ,(gen-k d vars))]
          [else (v)]))))
(define (gen-case d vars)
  (define arms
    (for/list ([p '(int-lit bool-lit plus less if app)] #:when (zero? (random 2)))
      (define xs (match p
                   [(or 'int-lit 'bool-lit) (list (arm-name 'n))]
                   [(or 'plus 'less) (list (arm-name 'a) (arm-name 'b))]
                   ['if (list (arm-name 'c) (arm-name 'x) (arm-name 'y))]
                   ['app (list (arm-name 'f) (arm-name 'a))]))
      ;; A literal's name is a value, not code: put it in code.
      (define code-vars (if (memq p '(int-lit bool-lit)) '() xs))
      (define lits (if (memq p '(int-lit bool-lit)) (list `(c-lit ,(first xs))) '()))
      (list (if (eq? p 'app) `(app (,(arm-name 'σ)) ,@xs) `(,p ,@xs))
            (gen-k d (append vars code-vars lits)))))
  `(code-case ,(apply pick vars) ,(pick '(tcode s τ io) '(tcode s τ io) '(tcode s int io) '(tcode s bool io))
              ,@arms (else ,(gen-k d vars))))

;; Biased toward binding descriptions, then values annotated with them.
(define (gen-p d)
  (if (<= d 0)
      (pick 'bo 'bo (gen-t 1))
      (let ([d (sub1 d)])
        (case (random 6)
          [(0 1) `(c-Λ ,(pick 'ty 'ty 'rgn 'eff) ,(pick 'z1 'z1 'z2 'y) ,(gen-p d))]
          [(2 3) `(c-λ ,(pick 'z2 'z2 'z1 'y) ,(pick '(d-ref z1) '(d-ref z1) (gen-d 1)) ,(gen-p d))]
          [(4) `(fresh ,(apply pick '(val (val int) (val (tvar s1)) ty rgn)) (w y)
                       ,(apply pick worlds) ,(gen-p d))]
          [else (gen-t d)]))))
(define (gen-f d)
  (if (<= d 0)
      `(c-define ,(apply pick binders) ,(gen-t 0))
      (let ([d (sub1 d)])
        (case (random 6)
          [(0 1) `(c-seq ,(gen-f d) ,(gen-f d))]
          [(2 3) `(c-define ,(apply pick binders) ,(gen-t d))]
          [(4) `(fresh ,(apply pick sorts) (w y) ,(apply pick worlds) ,(gen-f d))]
          [else (gen-t d)]))))

(define show-refused-fine 6)

(define (main tries)
  (random-seed 26)
  (for ([s sigs])
    (match-define (list kind sig expect) s)
    (define wrong-type 0)
    (define accepted 0) (define bad 0) (define rebound 0) (define untyped 0) (define missorted 0)
    (define refused 0) (define refused-fine 0) (define refused-checks 0)
    (define seen (mutable-set))
    (for ([k tries])
      (define body
        (cond [(and (even? k) (not (memq kind '(fold mod)))) (generate-term Tmpl t (+ 2 (modulo k 5)) #:attempt-num (+ 10 (modulo k 400)))]
              [(eq? kind 'form) (gen-f (+ 1 (random 4)))]
              [(memq kind '(poly poly3)) (gen-p (+ 1 (random 4)))]
              [(eq? kind 'fold) (gen-case (+ 1 (random 3)) '(i))]
              [(eq? kind 'mod) (parameterize ([extra-leaves '((c-name h) (c-name h))])
                                 (gen-t (+ 1 (random 4))))]
              [else (gen-t (+ 1 (random 4)))]))
      (unless (set-member? seen body)
        (set-add! seen body)
        (match (well-scoped-expansion kind sig body #:check? #t)
          ['refused
           (set! refused (add1 refused))
           (define u (unchecked-expansion kind sig body expect))
           (when (memq u '(#t checks))
             (set! refused-fine (add1 refused-fine)))
           (when (eq? u 'checks)
             (set! refused-checks (add1 refused-checks))
             (when (<= refused-checks show-refused-fine)
               (printf "refused, its expansion checks (~a): ~s\n" kind body)))]
          [(list ok? rb? e)
           (set! accepted (add1 accepted))
           (when (getenv "SHOW_ACCEPTED") (printf "ACC ~a ~s\n" kind body))
           ;; Scoping is what is promised; a type error in what is made is
           ;; not (Layer 3's), but one of sort would be.
           (unless (sorts-ok? e)
             (set! missorted (add1 missorted))
             (printf "MISSORTED (~a): ~s\n  expands to ~s\n" kind body e))
           ;; Layer 3's claim: operands of their types make an expansion of
           ;; the type said.
           (when (eq? kind 'mod)
             (match e
               [`(seq (define ,_ 5) (let ((,ub #t)) ,body))
                (when (memq ub (flatten body))
                  (set! bad (add1 bad))
                  (printf "CAPTURED (mod): ~s\n  expands to ~s\n" body e))]
               [_ (set! bad (add1 bad)) (printf "UNEXPECTED (mod): ~s\n" e)]))
           (when expect
             (define t (type-of e))
             (unless (and t (equal? (first t) expect))
               (set! wrong-type (add1 wrong-type))
               (printf "TYPE-UNSOUND (~a): ~s\n  expands to ~s\n  of ~s\n" kind body e t)))
           (unless (type-of e)
             (set! untyped (add1 untyped))
             (when (getenv "SHOW_UNTYPED") (printf "UNTYPED ~a ~s\n  ~s\n" kind body e)))
           (when rb?
             (set! rebound (add1 rebound))
             (when (<= rebound 2) (printf "rebinding (~a): ~s\n  expands to ~s\n" kind body e)))
           (unless ok?
             (set! bad (add1 bad))
             (printf "UNSOUND (~a): ~s\n  expands to ~s\n" kind body e))])))
    (printf "~a: ~a distinct templates; accepted ~a, of them ill-scoped ~a, missorted ~a, rebinding ~a, not checking ~a; refused ~a, of them well-scoped unchecked ~a, and its expansion checking ~a\n"
            kind (set-count seen) accepted bad missorted rebound untyped refused refused-fine refused-checks)
    (when expect (printf "  ~a: accepted of the wrong type ~a\n" kind wrong-type))))

(module+ main
  (define tries
    (match (current-command-line-arguments)
      [(vector n) (string->number n)]
      [_ 3000]))
  (main tries))
