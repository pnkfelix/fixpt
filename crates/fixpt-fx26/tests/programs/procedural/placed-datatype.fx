;; => 55
;; A datatype a program defines for places, by a procedural macro, as
;; `define-datatype` does not yet (`TODO.md` §340, 4): `(define-placed-list
;; name element nil cons)`, a list of `element`s at any place, each part
;; `#:at` it, and the procedures that build its nil and cons in the place
;; they are given, by `placing-in`, never in the heap.
(define-syntax define-placed-list
  (er-macro-transformer
    (lambda (form rename compare)
      (let* ((name (car (cdr form))) (elt (car (cdr (cdr form))))
             (nil-name (car (cdr (cdr (cdr form)))))
             (cons-name (car (cdr (cdr (cdr (cdr form)))))))
        `(begin
           (define-type (,name (r place))
             (sumof (#:nil (productof #:at (acyclic r)))
                    (#:cons (productof (#:head ,elt) (#:tail (,name r)) #:at (acyclic r)))
                    #:at (acyclic r)))
           (define ,nil-name (poly ((r place)) (subr (alloc r) ((place r)) (,name r)))
             (plambda ((r place)) (lambda (p) (placing-in p (sum #:nil (product))))))
           (define ,cons-name
             (poly ((r place)) (subr (alloc r) ((place r) ,elt (,name r)) (,name r)))
             (plambda ((r place))
               (lambda (p h t) (placing-in p (sum #:cons (product (#:head h) (#:tail t))))))))))))
(define-placed-list ilist int ilist-nil ilist-cons)
(define total (subr (maxeff (read @globals) spin) (int) int)
  (lambda (n)
    (letrena r
      (letrec ((build (subr (maxeff (alloc r) (read @globals) spin) (int (ilist r)) (ilist r))
                 (lambda (i acc) (if (= i 0) acc (build (- i 1) (ilist-cons r i acc)))))
               (add-up (subr (maxeff (read (acyclic r)) spin) ((ilist r) int) int)
                 (lambda (xs acc)
                   (tagcase xs
                     (#:nil u acc)
                     (#:cons c (add-up (extract c #:tail) (+ acc (extract c #:head))))))))
        (add-up (build n (ilist-nil r)) 0)))))
(total 10)
