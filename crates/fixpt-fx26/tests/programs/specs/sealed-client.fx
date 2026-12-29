; Unverified
;;; What a client proves of a sealed type through an abstraction function,
;;; `count`: `twice` from what `inc` ensures. (`inc`'s own is left open by
;;; the verifier's prover, which knows `count` as a function only.)
(define-generative tally int #:seal up #:unseal down)
(define count (subr pure ((c : tally)) int) (let ((down down)) (lambda (c) (down c))))
(define inc (subr pure ((c : tally)) tally (ensures r (= (count r) (+ (count c) 1))))
  (let ((up up) (down down)) (lambda (c) (up (+ (down c) 1)))))
(define twice (subr pure ((c : tally)) tally (ensures r (= (count r) (+ (count c) 2))))
  (let ((inc inc)) (lambda (c) (inc (inc c)))))
(assert (= (count (twice (up 1))) 3))
