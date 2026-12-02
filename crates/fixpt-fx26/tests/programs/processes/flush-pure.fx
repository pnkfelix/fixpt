;; ! it has flush
;; A flush is an effect: a procedure said `pure` may not do one.
(define f (subr pure () unit) (lambda () (flush)))
