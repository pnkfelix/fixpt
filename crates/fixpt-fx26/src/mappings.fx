;; Walks of a mapping's entries (`TODO.md` §324; `docs/fx26.md`,
;; "Mappings"), a library built in: a program loads it as `(load-module
;; "fx26:mappings.fx")`.
;;
;; Each is written with the standard `mapping-walk` and its steps, so each
;; gives the entries in a walk's order (for an ordered mapping, the order
;; their keys were added), and each fails, as the steps do, once the
;; mapping gains, loses or moves an entry while it walks: a procedure given
;; may read the mapping, or write a key's value, but not add or delete one.
;; A walk is made in a region of its own, so a fold allocates that and
;; nothing else; a list is made in the region its type names.
;;
;; - `mapping-fold`: `(f key value acc)` for each entry, `init` the first
;;   `acc`, the last one's value the fold's.
;; - `mapping-for-each`: `(f key value)` for each entry.
;; - `mapping-keys`, `mapping-values`, `mapping->list`: the keys, the
;;   values, and both as pairs, a list of them in a walk's order.
(hide
  (define* walk-fold
    (poly ((k type) (v type) (a type) (r region) (g region) (e effect))
      (subr (maxeff e (read r) (read g) (write g) spin)
            ((mapping-walk k v r g) (subr e (k v a) a) a)
            a))
    (plambda ((k type) (v type) (a type) (r region) (g region) (e effect))
      (lambda (w f acc)
        (if (mapping-walk-next! w)
            (walk-fold w f (f (mapping-walk-key w) (mapping-walk-value w) acc))
            acc)))))
(define* mapping-fold
  (poly ((k type) (v type) (a type) (r region) (e effect))
    (subr (maxeff e (read r) spin) ((mapping k v r) (subr e (k v a) a) a) a))
  (plambda ((k type) (v type) (a type) (r region) (e effect))
    (lambda (m f init)
      (letregion g (walk-fold (the (mapping-walk k v r g) (mapping-walk m)) f init)))))
(define* mapping-for-each
  (poly ((k type) (v type) (r region) (e effect))
    (subr (maxeff e (read r) spin) ((mapping k v r) (subr e (k v) unit)) unit))
  (plambda ((k type) (v type) (r region) (e effect))
    (lambda (m f) (mapping-fold m (lambda ((x k) (y v) (u unit)) (f x y)) #u))))
(define* mapping-keys
  (poly ((k type) (v type) (r region) (g region))
    (subr (maxeff (read r) (alloc g) spin) ((mapping k v r)) (listof k g)))
  (plambda ((k type) (v type) (r region) (g region))
    (lambda (m)
      (letregion b
        (the (listof k g)
             (reverse
               (mapping-fold m
                             (lambda ((x k) (y v) (xs (listof k b))) (the (listof k b) (cons x xs)))
                             (the (listof k b) nil))))))))
(define* mapping-values
  (poly ((k type) (v type) (r region) (g region))
    (subr (maxeff (read r) (alloc g) spin) ((mapping k v r)) (listof v g)))
  (plambda ((k type) (v type) (r region) (g region))
    (lambda (m)
      (letregion b
        (the (listof v g)
             (reverse
               (mapping-fold m
                             (lambda ((x k) (y v) (ys (listof v b))) (the (listof v b) (cons y ys)))
                             (the (listof v b) nil))))))))
(define* mapping->list
  (poly ((k type) (v type) (r region) (g region))
    (subr (maxeff (read r) (alloc g) spin) ((mapping k v r)) (listof (pairof k v g) g)))
  (plambda ((k type) (v type) (r region) (g region))
    (lambda (m)
      (letregion b
        (the (listof (pairof k v g) g)
             (reverse
               (mapping-fold m
                             (lambda ((x k) (y v) (ps (listof (pairof k v g) b)))
                               (the (listof (pairof k v g) b)
                                    (cons (the (pairof k v g) (cons x y)) ps)))
                             (the (listof (pairof k v g) b) nil))))))))
