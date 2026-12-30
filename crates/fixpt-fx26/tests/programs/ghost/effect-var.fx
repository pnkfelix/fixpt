; Rejected: an effect not known may be any.
(define moves (ref int @ghost) (new 0))
(define seen (ref int @tempest) (new 0))
(define real (ref int @r) (new 0))
(define* run
  (poly ((e effect)) (subr e ((f : (subr e () unit))) unit))
  (plambda ((e effect)) (lambda (f) (ghost (f)))))
