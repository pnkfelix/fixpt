;;; A region constant's place, `(place-of @c)` (`docs/fx26.md`, "A region
;;; constant's place"; Kayak's, 2026-12-08): a list built there by a builder
;;; polymorphic in its place, and by the same builder in a `letrena`'s place;
;;; what is built at the constant kept in a global, the heap's data, and read
;;; after; `(placing-in @c e)`, short for `(placing-in (place-of @c) e)`; and
;;; a frozen list `rcons` makes there, the heap's `(listof int acyclic)`.
(define-type (ilist (r place))
  (sumof (#:nil (productof))
         (#:cons (productof (#:head int) (#:tail (ilist r)) #:at (acyclic r)))
         #:at (acyclic r)))
;; A list's cell, made in place `p` by whoever is given it.
(define icons (poly ((r place)) (subr (alloc r) ((place r) int (ilist r)) (ilist r)))
  (plambda ((r place))
    (lambda (p h t) (placing-in p (sum #:cons (product (#:head h) (#:tail t)))))))
;; `n` cells, `n` down to 1, on `acc`.
(define* build
  (poly ((r place))
    (subr (maxeff (alloc r) (read @globals) spin) ((place r) int (ilist r)) (ilist r)))
  (plambda ((r place))
    (lambda (p n acc) (if (= n 0) acc (build p (- n 1) (icons p n acc))))))
(define* add-up
  (poly ((r place)) (subr (maxeff (read (acyclic r)) (read @globals) spin) ((ilist r)) int))
  (plambda ((r place))
    (lambda (xs)
      (tagcase xs (#:nil u 0) (#:cons c (+ (extract c #:head) (add-up (extract c #:tail))))))))
;; Built at `@db`: the heap's data, so a global may keep it.
(define kept (ilist @db)
  (build (place-of @db) 10 (placing-in @db (sum #:nil (product)))))
;; The same builder, in an arena.
(define in-arena (subr (maxeff (read @globals) spin) () int)
  (lambda () (letrena r (add-up (build r 5 (icons r 100 (placing-in r (sum #:nil (product)))))))))
;; Pairs at `@db`, frozen as they are made: the heap's finite list.
(define frozen (listof int acyclic) (rcons (place-of @db) 1 (rcons (place-of @db) 2 nil)))
(list (add-up kept) (in-arena) (length frozen) (add-up (icons (place-of @q) 7 kept)))
