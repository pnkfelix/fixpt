;;; Visit glue, typed: what early Rust compilers generated per type
;;; (`TyDesc`'s `visit_glue`, `TyVisitor`; read at 0.11), as FX-26 values. Each type has
;;; one glue, each generic operation is one visitor, and neither is copied
;;; for the other: `size` and `->datum` below are written once and run at
;;; `point`, at the recursive `tree`, and at a type shown by name alone.
;;; Glue is written by hand here, as the language would supply it.

;; What an operation does at each kind of type. A part comes with its own
;; type's glue, `a` unknown: enough to go on into it, no refinement needed.
(define-type (visitor (k type) (e effect))
  (productof (#:int (subr e (int) k))
             (#:string (subr e (string) k))
             (#:opaque (subr e (string) k))
             (#:variant (poly ((a type)) (subr e (string (visitable a) a) k)))
             (#:empty k)
             (#:field (poly ((a type)) (subr e (k string (visitable a) a) k)))
             (#:done (subr e (k) k))))

;; A type's glue: it hands a value's parts to any visitor. In a product, as
;; a generative type's conversions instantiate a bare `poly`.
(define-type (glue-of (t type))
  (productof (#:visit (poly ((k type) (e effect))
                        (subr (maxeff e spin (read @globals)) ((visitor k e) t) k)))))
(define-generative (visitable (t type)) (glue-of t) #:seal glue #:unseal unglue)
(define int-glue (visitable int)
  (glue (the (glue-of int) (product (#:visit
    (plambda ((k type) (e effect)) (lambda (v x) ((extract v #:int) x))))))))
(define string-glue (visitable string)
  (glue (the (glue-of string) (product (#:visit
    (plambda ((k type) (e effect)) (lambda (v x) ((extract v #:string) x))))))))
;; For a type whose module gives out no more than a name.
(define opaque-glue (poly ((t type)) (subr (read (globals glue)) (string) (visitable t)))
  (plambda ((t type)) (lambda (name) (glue (the (glue-of t) (product (#:visit
    (plambda ((k type) (e effect)) (lambda (v x) ((extract v #:opaque) name))))))))))

(define-type point (productof (#:x int) (#:name string)))
(define point-glue (visitable point)
  (glue (the (glue-of point) (product (#:visit
    (plambda ((k type) (e effect))
      (lambda (v p)
        (let* ((k1 ((proj (extract v #:field) int) (extract v #:empty)
                    "x" int-glue (extract p #:x)))
               (k2 ((proj (extract v #:field) string) k1 "name" string-glue (extract p #:name))))
          ((extract v #:done) k2)))))))))
(define-type tree (sumof (#:leaf point) (#:node (productof (#:l tree) (#:r tree)))))
(define-type node (productof (#:l tree) (#:r tree)))
;; A recursive type's glue is a procedure of no argument, asked for only
;; when a value has a part to visit: the knot.
(define-rec
  (tree-glue (subr (read (globals glue)) () (visitable tree))
    (lambda ()
      (glue (the (glue-of tree) (product (#:visit
        (plambda ((k type) (e effect))
          (lambda (v t)
            (tagcase t
              (#:leaf p ((proj (extract v #:variant) point) "leaf" point-glue p))
              (#:node n ((proj (extract v #:variant) node) "node" (node-glue) n)))))))))))
  (node-glue (subr (read (globals glue)) () (visitable node))
    (lambda ()
      (glue (the (glue-of node) (product (#:visit
        (plambda ((k type) (e effect))
          (lambda (v n)
            (let* ((k1 ((proj (extract v #:field) tree) (extract v #:empty)
                        "l" (tree-glue) (extract n #:l)))
                   (k2 ((proj (extract v #:field) tree) k1 "r" (tree-glue) (extract n #:r))))
              ((extract v #:done) k2)))))))))))

;; The operations, each written once.
(define-effect walk (maxeff spin (read @globals)))
(define size (poly ((t type)) (subr walk ((visitable t) t) int))
  (plambda ((t type))
    (lambda (g x)
      ((proj (extract (unglue g) #:visit) int walk)
        (product (#:int (lambda (n) 1)) (#:string (lambda (s) 1)) (#:opaque (lambda (s) 1))
          (#:variant (plambda ((a type)) (lambda (tag g x) (+ 1 ((proj size a) g x)))))
          (#:empty 0)
          (#:field (plambda ((a type)) (lambda (acc l g x) (+ acc ((proj size a) g x)))))
          (#:done (lambda (acc) acc)))
        x))))
;; A datum list reversed: the fields come one by one, in order.
(define* turned (subr spin (datum datum) datum)
  (lambda (l done) (if (pair? l) (turned (cdr l) (cons (car l) done)) done)))
(define ->datum (poly ((t type)) (subr walk ((visitable t) t) datum))
  (plambda ((t type))
    (lambda (g x)
      ((proj (extract (unglue g) #:visit) datum walk)
        (product (#:int (lambda (n) n)) (#:string (lambda (s) s))
          (#:opaque (lambda (s) (string->symbol s)))
          (#:variant (plambda ((a type)) (lambda (tag g x)
             (cons (string->symbol tag) (cons ((proj ->datum a) g x) nil)))))
          (#:empty nil)
          (#:field (plambda ((a type)) (lambda (acc l g x)
             (cons (cons (string->symbol l) (cons ((proj ->datum a) g x) nil)) acc))))
          (#:done (lambda (acc) (turned acc nil))))
        x))))

(define t1 tree (sum #:node (product (#:l (sum #:leaf (product (#:x 1) (#:name "a"))))
                                     (#:r (sum #:leaf (product (#:x 2) (#:name "b")))))))
(size point-glue (product (#:x 3) (#:name "p")))
(size (tree-glue) t1)
(->datum (tree-glue) t1)
(->datum ((proj opaque-glue int) "secret") 42)
