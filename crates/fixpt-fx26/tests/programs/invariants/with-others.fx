; Accepted: an invariant among the form's other words.
(define-generative t
  int
  #:seal
  up
  #:unseal
  down
  #:show
  "a count"
  #:invariant
  (x (<= 0 x))
  #:witness
  3
  #:identity-via-rep)
(define two t (up 2))
