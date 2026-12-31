#lang racket
;; Random `syntax-rules` templates, elaborated and checked (README.md,
;; "`syntax-rules`"), against the claims, and against a naive expansion:
;; the pattern variables put into the template as text, as an unhygienic
;; macro would.
;;
;; The macro is `let1`'s two binders' shape,
;;   (m x y i bo)  with x from s to s1, y from s1 to s2, i code of s,
;;                 bo code of s1,
;; used where `step` is defined, inside a `let` that binds `step` again:
;;   (seq (define step 2) (define u 5) <macro>
;;        (let ((step #t)) (m p q (+ u 1) (+ p u))))
;;
;; Run: racket random-sr.rkt [tries]

(require "fx.rkt" "expand.rkt")

(define sig
  '(all (s world) (all (s1 world) (all (s2 world)
     (-> ((binder val s s1) (binder val s1 s2) (code s) (code s1)) pure (code s))))))

(define (program tmpl)
  `(seq (define step 2) (define u 5)
        (define-syntax m ,sig (syntax-rules () ((_ x y i bo) ,tmpl)))
        (let ((step #t)) (m p q (+ u 1) (+ p u)))))

;; Without the elaborator: the operands put in as text.
(define (naive tmpl)
  (define ops '((x . p) (y . q) (i . (+ u 1)) (bo . (+ p u))))
  (define (put e)
    (match e
      [(? symbol? v) (cond [(assq v ops) => cdr] [else v])]
      [(? list?) (map put e)]
      [_ e]))
  `(seq (define step 2) (define u 5) (let ((step #t)) ,(put tmpl))))

(define (pick . xs) (list-ref xs (random (length xs))))
(define (gen d)
  (if (<= d 0)
      (pick 'x 'y 'i 'bo 't 'step 0 'zz)
      (let ([d (sub1 d)])
        (case (random 6)
          [(0 1) `(let ((,(pick 'x 'y 't 't) ,(gen d))) ,(gen d))]
          [(2) `(if ,(gen d) ,(gen d) ,(gen d))]
          [(3) `(+ ,(gen d) ,(gen d))]
          [else (gen 0)]))))

;; The `let` that binds the use's `step`, and what is under it.
(define (under-use-step e)
  (match (flatten-seqs e)
    [`(seq (define ,_ 2) (define ,_ 5) (let ((,st #t)) ,body)) (values st body)]))

(define (rebinds? e [bound '()])
  (match e
    [`(let ((,x ,e1)) ,b) (or (memq x bound) (rebinds? e1 bound) (rebinds? b (cons x bound)))]
    [(? list?) (ormap (λ (s) (rebinds? s bound)) e)]
    [_ #f]))

(define (main tries)
  (random-seed 26)
  (define seen (mutable-set))
  (define accepted 0) (define bad 0) (define captured 0) (define rebound 0)
  (define refused 0) (define refused-fine 0)
  (define naive-capture 0) (define naive-ill 0)
  (for ([k tries])
    (define tmpl (gen (+ 1 (random 4))))
    (unless (set-member? seen tmpl)
      (set-add! seen tmpl)
      ;; Naive: is it well-scoped, and does the template's `step` mean the
      ;; use's?  (The operands do not name `step`.)
      (define-values (n-ok n-cap)
        (with-handlers ([exn:fail? (λ (x) (values #f #f))])
          (define e (expand-program (naive tmpl)))
          (define-values (st body) (under-use-step e))
          (values (null? (free-names (flatten-seqs e)))
                  (and (memq 'step (flatten tmpl)) #t))))
      (when (and n-ok n-cap) (set! naive-capture (add1 naive-capture)))
      (unless n-ok (set! naive-ill (add1 naive-ill)))
      (match (with-handlers ([exn:fail? (λ (x) 'refused)])
               (expand-program (program tmpl)))
        ['refused
         (set! refused (add1 refused))
         (when (and n-ok (not n-cap) (not (rebinds? (naive tmpl))))
           (set! refused-fine (add1 refused-fine))
           (when (<= refused-fine 6) (printf "refused, fine naively: ~s\n" tmpl)))]
        [e
         (set! accepted (add1 accepted))
         (define-values (st body) (under-use-step e))
         (unless (null? (free-names (flatten-seqs e)))
           (set! bad (add1 bad))
           (printf "UNSOUND: ~s\n  expands to ~s\n" tmpl e))
         (when (memq st (flatten body))
           (set! captured (add1 captured))
           (printf "CAPTURED: ~s\n  expands to ~s\n" tmpl e))
         (when (rebinds? e)
           (set! rebound (add1 rebound))
           (printf "REBINDS: ~s\n  expands to ~s\n" tmpl e))])))
  (printf "~a distinct templates; accepted ~a, of them ill-scoped ~a, capturing ~a, rebinding ~a; refused ~a, of them fine naively ~a\n"
          (set-count seen) accepted bad captured rebound refused refused-fine)
  (printf "naively: ill-scoped ~a, capturing the use's `step` ~a\n" naive-ill naive-capture))

(module+ main
  (main (match (current-command-line-arguments)
          [(vector n) (string->number n)]
          [_ 3000])))
