; Unverified
;;; `sealed-inc.fx`'s `inc`, wrong: it adds 2. False, with a sealed value
;;; for its counterexample.
(define-generative tally int #:seal up #:unseal down)
(define count (subr (read (globals down)) ((c : tally)) int) (lambda (c) (down c)))
(define inc (subr (read (globals up down)) ((c : tally)) tally
              (ensures r (= (count r) (+ (count c) 1))))
  (lambda (c) (up (+ (down c) 2))))
