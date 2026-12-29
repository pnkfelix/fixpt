; Refused
;;; A logic function may read a conversion's global, and no other's, which
;;; may be defined again.
(define-generative tally int #:seal up #:unseal down)
(define step int 1)
(define count (subr (read (globals down step)) ((c : tally)) int) (lambda (c) (+ step (down c))))
(define same (subr pure ((c : tally)) tally (ensures r (= (count r) (count c)))) (lambda (c) c))
