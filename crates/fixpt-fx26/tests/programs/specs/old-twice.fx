; Refused
;;; `old` of a procedure that may return twice: `k`, kept by `f`, called
;;; again when `x` is something else (`docs/research/verified-specs.md`, §5).
(define bump!
  (poly ((e effect))
    (subr (maxeff e (read @a) (write @a))
          ((f : (subr e () unit)) (x : (ref int @a))) unit
          (ensures r (= (new (get x)) (+ (old (get x)) 1)))))
  (plambda ((e effect)) (lambda (f x) (begin (f) (set x (+ (get x) 1))))))
