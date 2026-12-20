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

;; `equal?` stops at the first difference: its cost is how far it compared,
;; and what it walks of a parameter is a least size, the whole size only if
;; it reached the end.
(define same?
  (subr pure ((xs : (listof int acyclic)) (ys : (listof int acyclic))) bool)
  (lambda (xs ys) (equal? xs ys #:at-most 4)))
(define starts?
  (subr pure ((xs : (listof int acyclic #:at-most 4)) (ys : (listof int acyclic))) bool)
  (lambda (xs ys) (equal? xs ys)))

;; A mapping's count is read at entry.
(define entries
  (subr pure ((m : (mapping int int @heap #:at-most 2))) int)
  (lambda (m) 0))
(define filled
  (subr (maxeff (alloc @heap) (read @heap) (write @heap)) ((k : int)) (mapping int int @heap))
  (lambda (k)
    (let ((m (the (mapping int int @heap) (make-mapping (identity-of int)))))
      (letrec ((fill (subr (maxeff (alloc @heap) (read @heap) (write @heap))
                           (int)
                           (mapping int int @heap))
                 (lambda (i) (if (<= i 0) m (begin (mapping-set! m i i) (fill (- i 1)))))))
        (fill k)))))

;; `string-append` walks each of its arguments whole, a literal too: its
;; cost is their sum, 80 here, where each alone is 40.
(define joined
  (subr pure ((s : string)) string)
  (lambda (s) (string-append s "0123456789012345678901234567890123456789" #:at-most 16)))

;; A loop within a loop, its bound a library procedure of its own size: the
;; inner loop's records are made at each of its activations.
(define* tails (subr (maxeff spin) ((listof int acyclic #:at-most 1000)) int)
  #:at-most 1000
  (lambda (l)
    (letrec ((count (subr (maxeff spin) ((listof int acyclic #:of-size m #:at-most 1000) int) int)
               #:at-most (arithmetic-shift m -2)
               (lambda (l i) (if (null? l) i (count (cdr l) (+ i 1))))))
      (if (null? l) 0 (+ (count l 0) (tails (cdr l)))))))

;; A tail handed to a helper that walks it: the walk's count and the pair
;; before it are the parameter's size, 40 here.
(define how-many-more
  (subr (read (globals count-of)) ((xs : (listof int acyclic #:at-most 4))) int)
  (lambda (xs) (count-of (cdr xs))))

;; A loop whose iterations do not step its list, so do not count it: its
;; first iteration's parameter is the list it was entered with, and the
;; tail it hands to a walk gives its size, which the bound names.
(define* thin (subr (maxeff spin) ((listof int acyclic #:of-size t #:at-most 1000)) int)
  #:at-most (arithmetic-shift t -3)
  (lambda (l) (if (null? l) 0 (+ (list-length (cdr l)) (thin (reverse (cdr l)))))))

;; A loop handed a list it passes on unchanged: each iteration's is the
;; entry's, so a walk of it in any iteration, here the last, measures it
;; for the records it was handed.
(define rescan
  (subr pure ((xs : (listof int acyclic #:at-most 4))) int)
  (lambda (xs)
    (letrec ((go (subr pure ((listof int acyclic) int) int)
               #:at-most 1000
               (lambda (l i) (if (>= i 3) (list-length l) (go l (+ i 1))))))
      (go xs 0))))

;; A loop handed a list it neither steps nor passes on: its first
;; iteration's is the entry's, measured there for the records it was handed.
(define first-pass
  (subr (maxeff spin) ((xs : (listof int acyclic #:at-most 4))) int)
  (lambda (xs)
    (letrec ((go (subr (maxeff spin) ((listof int acyclic)) int)
               #:at-most 1000
               (lambda (l) (if (null? l) 0 (+ (list-length l) (go (reverse (cdr l))))))))
      (go xs))))

;; A loop's parameter prediction holds at its iterations' calls too: here
;; each passes a list twice as long, checked at each, and the loop, which
;; passes it, is blamed.
(define doubling
  (subr (maxeff spin) ((xs : (listof int acyclic))) int)
  (lambda (xs)
    (letrec ((go (subr (maxeff spin) ((listof int acyclic #:at-most 4) int) int)
               #:at-most 1000
               (lambda (l i) (if (>= i 4) 0 (+ (list-length l) (go (append l l) (+ i 1)))))))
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
(same? (upto 40) (cons 1 (cons 2 nil)))
(same? (upto 40) (upto 40))
(starts? (upto 40) (cons 1 (cons 2 nil)))
(starts? (upto 40) (upto 40))
(entries (filled 20))
(string-length (joined "0123456789012345678901234567890123456789"))
(tails (upto 40))
(how-many-more (upto 40))
(thin (upto 40))
(rescan (upto 40))
(first-pass (upto 40))
(doubling (upto 3))
