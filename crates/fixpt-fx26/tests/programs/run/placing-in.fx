;;; `placing-in` (`docs/fx26.md`, "Sums and products in a place"): sums and
;;; products built in a place, never copied there: each that is a value it
;;; gives, through `if`, `let`, `begin`, `tagcase` and `the`, and each that is
;;; a field of one so built, unless the field's type is the heap's (`#:nil`'s
;;; product here); by a procedure that takes the place; and with a
;;; `placing-in` inside another.
(define-type (ilist (r place))
  (sumof (#:nil (productof))
         (#:cons (productof (#:head int) (#:tail (ilist r)) #:at (acyclic r)))
         #:at (acyclic r)))
;; A list's cell, made in place `p` by whoever is given it.
(define icons (poly ((r place)) (subr (alloc r) ((place r) int (ilist r)) (ilist r)))
  (plambda ((r place))
    (lambda (p h t) (placing-in p (sum #:cons (product (#:head h) (#:tail t)))))))
(define sum-to (subr (maxeff (read @globals) spin) (int) int)
  (lambda (n)
    (letrena r
      (letrec ((build (subr (maxeff (alloc r) spin) (int (ilist r)) (ilist r))
                 (lambda (i acc)
                   (if (= i 0)
                       acc
                       (build (- i 1)
                              (placing-in r
                                (let ((h (* 2 i)))
                                  (if (= (modulo i 2) 0)
                                      (sum #:cons (product (#:head h) (#:tail acc)))
                                      (begin h (the (ilist r)
                                                    (sum #:cons (product (#:head (+ h 1))
                                                                         (#:tail acc))))))))))))
               (add-up (subr (maxeff (read (acyclic r)) spin) ((ilist r) int) int)
                 (lambda (xs acc)
                   (tagcase xs
                     (#:nil u acc)
                     (#:cons c (add-up (extract c #:tail) (+ acc (extract c #:head)))))))
               ;; Each cell's head doubled, the cells made in the place.
               (doubled (subr (maxeff (alloc r) (read (acyclic r)) spin) ((ilist r)) (ilist r))
                 (lambda (xs)
                   (placing-in r
                     (tagcase xs
                       (#:nil u (sum #:nil (product)))
                       (#:cons c (sum #:cons (product (#:head (* 2 (extract c #:head)))
                                                      (#:tail (doubled (extract c #:tail)))))))))))
        (let* ((none (the (ilist r) (placing-in r (sum #:nil (product)))))
               (built (build n none))
               (given (icons r 100 (icons r 200 none)))
               (inner (placing-in r
                        (the (ilist r)
                             (sum #:cons
                                  (product (#:head 7)
                                           (#:tail (placing-in r (sum #:nil (product))))))))))
          (+ (add-up built 0) (+ (add-up (doubled given) 0) (add-up inner 0))))))))
(sum-to 10)
