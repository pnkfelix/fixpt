;; ! `d` would hide a procedure that could be given itself, unseen: it must say `spin`
;; `d` hides a procedure that takes a `d`, which could be given itself: with
;; no store at all.
(define m
  (module
    (define-generative d (subr pure (d) d) #:seal mk #:unseal get)
    (define om
      (subr pure () d)
      (lambda () (let ((w (the (subr pure (d) d) (lambda (x) ((get x) x))))) (w (mk w)))))))
(with m (begin (om) 1))
