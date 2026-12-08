;;; Sums and products in a place: a list of its own, each cell a sum and
;;; its product, both built by `placing-in` in the arena a `letrena` binds,
;;; never in the heap, summed and dropped with the arena; called many times,
;;; as `arena.fx` is, so that regions are entered, filled and ended again.
;;; Its end's empty product is the heap's, as its type says.
(define-type (ilist (r place))
  (sumof (#:nil (productof))
         (#:cons (productof (#:head int) (#:tail (ilist r)) #:at (acyclic r)))
         #:at (acyclic r)))
(define sum-to (subr spin (int) int)
  (lambda (n)
    (letrena r
      (letrec ((build (subr (maxeff (alloc r) spin) (int (ilist r)) (ilist r))
                 (lambda (i acc)
                   (if (= i 0)
                       acc
                       (build (- i 1)
                              (placing-in r (sum #:cons (product (#:head i) (#:tail acc))))))))
               (add-up (subr (maxeff (read (acyclic r)) spin) ((ilist r) int) int)
                 (lambda (xs acc)
                   (tagcase xs
                     (#:nil u acc)
                     (#:cons c (add-up (extract c #:tail) (+ acc (extract c #:head))))))))
        (add-up (build n (placing-in r (the (ilist r) (sum #:nil (product))))) 0)))))

(define* total (subr spin (int int) int)
  (lambda (i acc) (if (= i 0) acc (total (- i 1) (+ acc (sum-to 10))))))

(total 1000 0)
