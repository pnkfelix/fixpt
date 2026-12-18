;; EMBEDDING.md, entry 14: typed code is code, by a lemma between nominal
;; families, used implicitly.  Checks, and runs to 9.
(define-generative (code (w type)) int #:seal mk-code #:unseal get-code)
(define-generative (tcode (w type) (t type)) int #:seal mk-t #:unseal get-t)
(define* forget (proves (poly ((w type) (t type)) (<= (tcode w t) (code w))))
  (lambda (x) ((proj mk-code w) ((proj get-t w t) x))))
(define* use (poly ((w type)) (subr pure ((code w)) int))
  (plambda ((w type)) (lambda (c) ((proj get-code w) c))))
((proj use int) ((proj mk-t int bool) 9))
