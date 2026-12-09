;;; Pairs `placing-in` builds (`docs/fx26.md`, "Sums and products in a
;;; place"): a list of its own, each pair a plain `cons` that `placing-in`
;;; gives, of the place's type, so made in the arena a `letrena` binds, as
;;; `rcons`'s would be, never in the heap; summed and dropped with the arena,
;;; called many times, as `arena-data.fx` is.
(define sum-to (subr spin (int) int)
  (lambda (n)
    (letrena r
      (letrec ((build (subr (maxeff (alloc r) spin)
                            (int (listof int (acyclic r))) (listof int (acyclic r)))
                 (lambda (i acc) (if (= i 0) acc (build (- i 1) (placing-in r (cons i acc))))))
               (add-up (subr (maxeff (read (acyclic r)) spin) ((listof int (acyclic r)) int) int)
                 (lambda (xs acc) (if (null? xs) acc (add-up (cdr xs) (+ acc (car xs)))))))
        (add-up (build n nil) 0)))))

(define* total (subr spin (int int) int)
  (lambda (i acc) (if (= i 0) acc (total (- i 1) (+ acc (sum-to 10))))))

(total 1000 0)
