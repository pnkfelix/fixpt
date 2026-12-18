#lang racket
;; EMBEDDING.md, "Herman and Wand, in FX-26 as it is". Does expansion respect α-equivalence?  Templates drawn at random, run
;; checked or not; each used in two programs that differ only in bound
;; names; the outputs compared up to α.
(require "fx.rkt" "expand.rkt")

;; A canonical form: bound names numbered in order of binding.
(define (canon e)
  (define n 0)
  (define (new!) (set! n (add1 n)) (string->symbol (format "_~a" n)))
  (let c ([e e] [env '()])
    (match e
      [(? symbol? x) (cond [(assq x env) => cdr] [else x])]
      [`(λ ,ps ,b)
       (define new (map (λ (p) (cons (first p) (new!))) ps))
       `(λ ,(map (λ (p nw) (list (cdr nw) (c (second p) env))) ps new) ,(c b (append new env)))]
      [`(let ((,x ,e1)) ,b) (define x2 (new!)) `(let ((,x2 ,(c e1 env))) ,(c b (cons (cons x x2) env)))]
      [`(,(and q (or 'Λ 'all)) (,a ,k) ,b) (define a2 (new!)) `(,q (,a2 ,k) ,(c b (cons (cons a a2) env)))]
      [`(letregion (,r) ,b) (define r2 (new!)) `(letregion (,r2) ,(c b (cons (cons r r2) env)))]
      [`(seq . ,fs)
       `(seq . ,(let loop ([fs fs] [env env])
                  (match fs
                    ['() '()]
                    [(cons `(define ,x ,e1) rest)
                     (define x2 (new!))
                     (cons `(define ,x2 ,(c e1 env)) (loop rest (cons (cons x x2) env)))]
                    [(cons f rest) (cons (c f env) (loop rest env))])))]
      [(? list?) (map (λ (s) (c s env)) e)]
      [_ e])))

(define sig
  '(all (s world) (all (s1 world) (all (s2 world)
     (-> ((binder val s s1) (binder val s1 s2) (code s) (code s1)) pure (code s))))))
(define (transformer body)
  `(Λ (s world) (Λ (s1 world) (Λ (s2 world)
     (λ ((z1 (binder val s s1)) (z2 (binder val s1 s2)) (i (code s)) (bo (code s1))) ,body)))))
;; Two uses, α-variants: `u`, `p`, `q` and the `let`'s `t` renamed.
(define use1 '(seq (define u 5) (let ((t 1)) (m p q (+ u t) (+ p u)))))
(define use2 '(seq (define v 5) (let ((y 1)) (m a b (+ v y) (+ a v)))))

(define (expand-with body checked?)
  (with-handlers ([exn:fail? (λ (x) #f)])
    (define macros (make-hasheq))
    (if checked?
        (expand `(seq (define-syntax m ,sig ,(transformer body))) '() macros)
        (hash-set! macros 'm (macro sig (run (transformer body)) '())))
    (list (flatten-seqs (expand use1 '() macros)) (flatten-seqs (expand use2 '() macros)))))

(define (pick . xs) (list-ref xs (random (length xs))))
(define binders '(y z1 z2))
(define (gen-t d)
  (if (<= d 0)
      (pick 'i 'bo `(c-ref ,(apply pick binders)) '(c-lit 0))
      (let ([d (sub1 d)])
        (case (random 8)
          [(0 1) (pick 'i 'bo `(c-ref ,(apply pick binders)))]
          [(2 3) `(c-let ,(apply pick binders) ,(gen-t d) ,(gen-t d))]
          [(4) `(c-op + ,(gen-t d) ,(gen-t d))]
          [(5) `(c-if ,(gen-t d) ,(gen-t d) ,(gen-t d))]
          [(6) `(fresh val (w y) ,(pick 's 's1 'w 'empty) ,(gen-t d))]
          [else (gen-t d)]))))

(random-seed 26)
(define seen (mutable-set))
(define tally (make-hash))
(for ([k 4000])
  (define body (gen-t (+ 1 (random 4))))
  (unless (set-member? seen body)
    (set-add! seen body)
    (define checked (expand-with body #t))
    (define unchecked (expand-with body #f))
    (when unchecked
      (match-define (list o1 o2) unchecked)
      (define same (equal? (canon o1) (canon o2)))
      (define ok1 (null? (free-names o1)))
      (define key (list (if checked 'accepted 'refused) (if ok1 'well-scoped 'ill-scoped)
                        (if same 'α-respecting 'α-VIOLATED)))
      (hash-update! tally key add1 0)
      (unless same (printf "VIOLATED: ~s\n  ~s\n  ~s\n" body (canon o1) (canon o2))))))
(for ([(k v) tally]) (printf "~a ~a\n" k v))
