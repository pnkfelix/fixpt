;;; Two members of one loop, predicted apart: refused by the lint, "one
;;; loop, two predictions" (docs/research/cost-predictions.md §2.3).

(define-rec
  (a (subr (maxeff (read @globals) spin) ((listof int acyclic)) int) #:at-most 3
    (lambda (l) (if (null? l) 0 (b (cdr l)))))
  (b (subr (maxeff (read @globals) spin) ((listof int acyclic)) int) #:at-most 4
    (lambda (l) (if (null? l) 0 (a (cdr l))))))

(a (list 1 2))
