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

(define-extended-language Tmpl FX
  (t ::= o o (c-ref β) (c-lit 0) (c-let β t t) (c-op + t t) (c-if t t t)
     (fresh (w y) W t) (c-define β t) (c-seq t t) (c-block t))
  (β ::= y z1 z2)
  (W ::= s s1 s2 w empty)
  (o ::= i bo))

;; Two signatures: an expression (`let1`'s), and forms (`define-chain`'s).
(define sigs
  (list
   (list 'expr
         '(all (s world) (all (s1 world) (all (s2 world)
            (-> ((binder s s1) (binder s1 s2) (code s) (code s1)) pure (code s))))))
   (list 'form
         '(all (s world) (all (s1 world) (all (s2 world)
            (-> ((binder s s1) (binder s1 s2) (code s) (code s1)) pure (form s s2))))))))

(define (transformer body)
  `(Λ (s world) (Λ (s1 world) (Λ (s2 world)
     (λ ((z1 (binder s s1)) (z2 (binder s1 s2)) (i (code s)) (bo (code s1))) ,body)))))

;; A use in a program with `u` defined; for a form, what follows names both
;; of its binders.
(define (use-program kind)
  `(seq (define u 5)
        (m p q (+ u 1) (+ p u))
        ,@(if (eq? kind 'form) '((+ p q)) '())))

;; Rebinding: a `let` or `define` of a name some enclosing binding has.
(define (rebinds? e [bound '()])
  (match e
    [`(let ((,x ,e1)) ,b) (or (memq x bound) (rebinds? e1 bound) (rebinds? b (cons x bound)))]
    [`(seq . ,fs)
     (let loop ([fs fs] [bound bound])
       (match fs
         ['() #f]
         [(cons `(define ,x ,e1) rest)
          (or (memq x bound) (rebinds? e1 bound) (loop rest (cons x bound)))]
         [(cons f rest) (or (rebinds? f bound) (loop rest bound))]))]
    [(? list?) (ormap (λ (s) (rebinds? s bound)) e)]
    [_ #f]))

(define (well-scoped-expansion kind sig body #:check? check?)
  (with-handlers ([exn:fail? (λ (x) (if check? 'refused 'stuck))])
    (define e (expand-program
               `(seq ,(if check?
                          `(define-syntax m ,sig ,(transformer body))
                          `(define-syntax m ,sig (Λ (s world) (Λ (s1 world) (Λ (s2 world) 0)))))
                     ,@(cdr (use-program kind)))))
    (let ([e (flatten-seqs e)]) (list (null? (free-names e)) (rebinds? e) e))))

;; Without the checker: the transformer run as it is, unchecked.
(define (unchecked-expansion kind sig body)
  (with-handlers ([exn:fail? (λ (x) 'stuck)])
    (define macros (make-hasheq))
    (hash-set! macros 'm (macro sig (run (transformer body))))
    (define e (expand (use-program kind) '() macros))
    (null? (free-names (flatten-seqs e)))))

;; Templates, by hand: Redex's own generator almost never makes a chain of
;; definitions, so forms are drawn here with a bias toward them.
(define (pick . xs) (list-ref xs (random (length xs))))
(define binders '(y z1 z2))
(define worlds '(s s1 s2 w empty))
(define (gen-t d)
  (if (<= d 0)
      (pick 'i 'bo `(c-ref ,(apply pick binders)) '(c-lit 0))
      (let ([d (sub1 d)])
        (case (random 9)
          [(0 1) (pick 'i 'bo `(c-ref ,(apply pick binders)))]
          [(2) `(c-let ,(apply pick binders) ,(gen-t d) ,(gen-t d))]
          [(3) `(c-op + ,(gen-t d) ,(gen-t d))]
          [(4) `(c-if ,(gen-t d) ,(gen-t d) ,(gen-t d))]
          [(5) `(fresh (w y) ,(apply pick worlds) ,(gen-t d))]
          [(6) `(c-block ,(gen-f d))]
          [(7) `(c-let y ,(gen-t d) ,(gen-t d))]
          [else (gen-t d)]))))
(define (gen-f d)
  (if (<= d 0)
      `(c-define ,(apply pick binders) ,(gen-t 0))
      (let ([d (sub1 d)])
        (case (random 6)
          [(0 1) `(c-seq ,(gen-f d) ,(gen-f d))]
          [(2 3) `(c-define ,(apply pick binders) ,(gen-t d))]
          [(4) `(fresh (w y) ,(apply pick worlds) ,(gen-f d))]
          [else (gen-t d)]))))

(define show-refused-fine 6)

(define (main tries)
  (random-seed 26)
  (for ([s sigs])
    (match-define (list kind sig) s)
    (define accepted 0) (define bad 0) (define rebound 0)
    (define refused 0) (define refused-fine 0)
    (define seen (mutable-set))
    (for ([k tries])
      (define body
        (cond [(even? k) (generate-term Tmpl t (+ 2 (modulo k 5)) #:attempt-num (+ 10 (modulo k 400)))]
              [(eq? kind 'form) (gen-f (+ 1 (random 4)))]
              [else (gen-t (+ 1 (random 4)))]))
      (unless (set-member? seen body)
        (set-add! seen body)
        (match (well-scoped-expansion kind sig body #:check? #t)
          ['refused
           (set! refused (add1 refused))
           (when (eq? #t (unchecked-expansion kind sig body))
             (set! refused-fine (add1 refused-fine))
             (when (<= refused-fine show-refused-fine)
               (printf "refused, well-scoped unchecked (~a): ~s\n" kind body)))]
          [(list ok? rb? e)
           (set! accepted (add1 accepted))
           (when (getenv "SHOW_ACCEPTED") (printf "ACC ~a ~s\n" kind body))
           (when rb?
             (set! rebound (add1 rebound))
             (when (<= rebound 2) (printf "rebinding (~a): ~s\n  expands to ~s\n" kind body e)))
           (unless ok?
             (set! bad (add1 bad))
             (printf "UNSOUND (~a): ~s\n  expands to ~s\n" kind body e))])))
    (printf "~a: ~a distinct templates; accepted ~a, of them ill-scoped ~a, rebinding ~a; refused ~a, of them well-scoped unchecked ~a\n"
            kind (set-count seen) accepted bad rebound refused refused-fine)))

(module+ main
  (define tries
    (match (current-command-line-arguments)
      [(vector n) (string->number n)]
      [_ 3000]))
  (main tries))
