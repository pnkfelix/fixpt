;;; Cost predictions checked by fuel (`--cost-prediction-fuel N`): each
;;; predicted loop charged its own steps, against N per unit of its bound.
;;; Run by fixpt-cli's tests/cost_predictions.rs at N = 32, k = 1: `hidden`,
;;; whose iterations each scan the whole list, unpredicted, is reported;
;;; `charged`, whose scan states its own prediction, is not.

;; A loop of constant work per element.
(define* plain (subr (maxeff spin) ((xs : (listof int acyclic #:of-size n #:at-most 100000))) int)
  #:at-most n
  (lambda (xs) (if (null? xs) 0 (+ (car xs) (plain (cdr xs))))))

;; A scan of the whole list, stating no prediction.
(define scan
  (subr pure ((all : (listof int acyclic))) int)
  (lambda (all)
    (letrec ((go (subr pure ((listof int acyclic) int) int)
               (lambda (l s) (if (null? l) s (go (cdr l) (+ s 1))))))
      (go all 0))))

;; The same scan, stating its own prediction.
(define* scan-predicted (subr (maxeff spin)
  ((l : (listof int acyclic #:of-size m #:at-most 100000))) int)
  #:at-most m
  (lambda (l) (if (null? l) 0 (+ 1 (scan-predicted (cdr l))))))

;; A scan in each iteration: steps grow as n times the list.
(define* hidden (subr (maxeff spin (read (globals scan)))
  ((xs : (listof int acyclic #:of-size n #:at-most 100000)) (all : (listof int acyclic))) int)
  #:at-most n
  (lambda (xs all) (if (null? xs) 0 (+ (scan all) (hidden (cdr xs) all)))))

;; A predicted scan in each iteration: its steps are its own.
(define* charged (subr (maxeff spin (read (globals scan-predicted)))
  ((xs : (listof int acyclic #:of-size n #:at-most 100000)) (all : (listof int acyclic))) int)
  #:at-most n
  (lambda (xs all) (if (null? xs) 0 (+ (scan-predicted all) (charged (cdr xs) all)))))

(define upto
  (subr pure ((k : int)) (listof int acyclic))
  (lambda (k)
    (letrec ((up (subr pure (int (listof int acyclic)) (listof int acyclic))
               (lambda (i acc) (if (<= i 0) acc (up (- i 1) (cons i acc))))))
      (up k nil))))

(define l200 (listof int acyclic) (upto 200))
(plain l200)
(hidden l200 l200)
(charged l200 l200)
