;;; Cost predictions, step 4: what check mode reports beyond the demo,
;;; `dedup.fx` (TODO.md §366; docs/research/cost-predictions.md §4). Run by
;;; fixpt-cli's tests/cost_predictions.rs, at k = 1 and k = 3.

;; A loop past a bound in terms of its input, whose size is known exactly
;; (an array's length): blame the procedure, not its caller.
(define square-steps
  (subr pure ((v : (arrayof int @heap #:of-size n #:at-most 1000))) int)
  (lambda (v)
    (letrec ((go (subr pure (int int) int)
               #:at-most n
               (lambda (i m) (if (>= i m) i (go (+ i 1) m)))))
      (go 0 (* (array-length v) (array-length v))))))

;; A walking call past its bound: measured, exactly, before it walks.
(define backwards
  (subr pure ((xs : (listof int acyclic #:of-size n #:at-most 1000))) (listof int acyclic))
  (lambda (xs) (reverse xs #:at-most 8)))

;; A loop whose bound names a size never found: left undecided, and counted.
(define spin-on
  (subr pure ((xs : (listof int acyclic #:of-size m #:at-most 1000))) int)
  (lambda (xs)
    (letrec ((go (subr pure (int) int)
               #:at-most m
               (lambda (i) (if (>= i 100) i (go (+ i 1))))))
      (go 0))))

;; A level followed into a helper that walks it by an operation: measured
;; there, for the caller's record.
(define count-of
  (subr pure ((l : (listof int acyclic))) int)
  (lambda (l) (list-length l)))
(define how-many
  (subr (read (globals count-of)) ((xs : (listof int acyclic #:at-most 4))) int)
  (lambda (xs) (count-of xs)))

;; A list a loop carries without taking it apart is not counted by it.
(define carry
  (subr pure ((xs : (listof int acyclic #:at-most 2))) int)
  (lambda (xs)
    (letrec ((go (subr pure ((listof int acyclic) int) int)
               #:at-most 1000
               (lambda (l i) (if (>= i 100) i (go l (+ i 1))))))
      (go xs 0))))

(define upto
  (subr pure ((k : int)) (listof int acyclic))
  (lambda (k)
    (letrec ((up (subr pure (int (listof int acyclic)) (listof int acyclic))
               (lambda (i acc) (if (<= i 0) acc (up (- i 1) (cons i acc))))))
      (up k nil))))

(square-steps (make-array 40 0))
(list-length (backwards (upto 40)))
(spin-on (upto 3))
(how-many (upto 40))
(carry (upto 3))
