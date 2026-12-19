;;; Cost predictions, step 3: each kind of site the lint finds, with a
;;; prediction and without (TODO.md §366; docs/research/cost-predictions.md
;;; §3). Its sites, listed, are `lint/lint-cases.txt`.

(define-type ints (listof int acyclic))

;; A loop over an array by an index it steps: the loop and its parameter.
(define* sum-from (subr (maxeff spin (read acyclic)) ((arrayof int acyclic) int int) int)
  (lambda (xs i acc)
    (if (= i (array-length xs)) acc (sum-from xs (+ i 1) (+ acc (array-ref xs i))))))

;; Procedures that call each other, walking a list: one loop.
(define-rec
  (evens (subr (maxeff (read @globals) spin) (ints) ints)
    (lambda (l) (if (null? l) '() (cons (car l) (odds (cdr l))))))
  (odds (subr (maxeff (read @globals) spin) (ints) ints)
    #:at-most 1000
    (lambda (l) (if (null? l) '() (evens (cdr l))))))

;; A loop that builds a list from a count walks none: its parameter only.
(define* count-down (subr (maxeff spin) (int ints) ints)
  (lambda (n acc) (if (= n 0) acc (count-down (- n 1) (cons n acc)))))

;; The outer level predicted, the inner not.
(define total
  (subr pure ((rows : (listof (listof int acyclic) acyclic #:of-size n #:at-most 100))) int)
  (lambda (rows) 0))

;; A `lambda`'s typed parameter, and walking calls with a bound and without.
(define shuffle
  (lambda ((xs (listof int acyclic)))
    (append (reverse xs #:at-most 64) (reverse xs))))

(list-length (shuffle (evens (count-down 10 '()))) #:at-most 32)
