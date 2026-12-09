;;; Pairs `placing-in` builds, as fields (`docs/fx26.md`, "Sums and products
;;; in a place"): a product's list of the place's type, made there, and one
;;; of the heap's, made in the heap, as its type says, so that it outlives
;;; the arena; a sum's list, nothing saying, at `(acyclic r)` as the sum is;
;;; a list `placing-in` gives, its pairs' tails fields of them.
(define-type (bag (r place))
  (productof (#:here (listof int (acyclic r))) (#:there (listof int)) #:at (acyclic r)))
(define* add-up
  (poly ((r region)) (subr (maxeff (read r) (read @globals) spin) ((listof int r)) int))
  (plambda ((r region))
    (lambda (xs) (if (null? xs) 0 (+ (car xs) (add-up (cdr xs)))))))
(define f (subr (maxeff (read @globals) spin) (int) (listof int))
  (lambda (n)
    (letrena r
      (let* ((b (the (bag r) (placing-in r (product (#:here (cons n (cons 2 nil)))
                                                    (#:there (cons 3 (cons n nil)))))))
             (s (placing-in r (sum #:two (cons 10 (cons 20 nil)))))
             (xs (placing-in r (cons 5 (cons 6 nil))))
             (k (+ (+ (add-up (extract b #:here)) (add-up xs))
                   (tagcase s (#:two ys (add-up ys))))))
        (cons k (extract b #:there))))))
(list (f 1) (f 4))
