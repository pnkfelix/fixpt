;;; `placing-in`'s sums and products made inline by native code
;;; (`%region-make-frozen`): each round's tree in a region of its own, a
;;; chunk's fill bumped by each object's words, under collections too. A
;;; node's product has three fields, so five operands, past the registers
;;; x86_64's register code keeps in registers.
(define-type (tree (r place))
  (sumof (#:leaf int)
         (#:node (productof (#:left (tree r)) (#:key int) (#:right (tree r)) #:at (acyclic r)))
         #:at (acyclic r)))
(define one-round (subr spin (int) int)
  (lambda (depth)
    (letrena r
      (letrec ((build (subr (maxeff (alloc r) spin) (int int) (tree r))
                 (lambda (d k)
                   (placing-in r
                     (if (= d 0)
                         (sum #:leaf k)
                         (sum #:node (product (#:left (build (- d 1) (* 2 k)))
                                              (#:key k)
                                              (#:right (build (- d 1) (+ (* 2 k) 1)))))))))
               (add-up (subr (maxeff (read (acyclic r)) spin) ((tree r)) int)
                 (lambda (t)
                   (tagcase t
                     (#:leaf k k)
                     (#:node c (+ (add-up (extract c #:left))
                                  (+ (extract c #:key) (add-up (extract c #:right)))))))))
        (add-up (build depth 1))))))
(define* rounds (subr spin (int int) int)
  (lambda (k acc) (if (= k 0) acc (rounds (- k 1) (+ acc (one-round 12))))))
(rounds 40 0)
