;; Cost predictions' demo (docs/research/cost-predictions.md, §5): keep the
;; first of each int, in order, written for inputs of a few dozen.

;; A: the scan is a local loop; its prediction, 64, is a constant.
(define dedup-a
  (subr pure ((xs : (listof int acyclic #:of-size n #:at-most 100000))) (listof int acyclic))
  (lambda (xs)
    (letrec ((seen? (subr pure (int (listof int acyclic)) bool)
               #:at-most 64
               (lambda (x l) (if (null? l) #f (if (= x (car l)) #t (seen? x (cdr l))))))
             (go (subr pure ((listof int acyclic) (listof int acyclic)) (listof int acyclic))
               #:at-most n
               (lambda (l seen)
                 (if (null? l)
                     seen
                     (go (cdr l) (if (seen? (car l) seen) seen (cons (car l) seen)))))))
      (go xs nil))))

;; B: the scan is a procedure of its own; the assumption is its parameter's.
(define member?
  (subr pure ((x : int) (l : (listof int acyclic #:of-size m #:at-most 64))) bool)
  (lambda (x l)
    (letrec ((scan (subr pure ((listof int acyclic)) bool)
               #:at-most m
               (lambda (l) (if (null? l) #f (if (= x (car l)) #t (scan (cdr l)))))))
      (scan l))))

(define dedup-b
  (subr (read (globals member?))
        ((xs : (listof int acyclic #:of-size n #:at-most 100000)))
        (listof int acyclic))
  (lambda (xs)
    (letrec ((go (subr (read (globals member?))
                       ((listof int acyclic) (listof int acyclic))
                       (listof int acyclic))
               #:at-most n
               (lambda (l seen)
                 (if (null? l)
                     seen
                     (go (cdr l) (if (member? (car l) seen) seen (cons (car l) seen)))))))
      (go xs nil))))

;; (0 1 … k-1), and k ints of ten values.
(define distinct
  (subr pure ((k : int)) (listof int acyclic))
  (lambda (k)
    (letrec ((up (subr pure (int (listof int acyclic)) (listof int acyclic))
               (lambda (i acc) (if (<= i 0) acc (up (- i 1) (cons (- i 1) acc))))))
      (up k nil))))

(list-length (dedup-a (distinct 600)))
(list-length (dedup-b (distinct 600)))
