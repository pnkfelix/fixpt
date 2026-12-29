; Rejected: a module with a value that takes the module's own type could be
; given itself, so a call of that value says `spin`.
(define-type t (subr pure (mt) int))
(define-type mt (moduleof (val f t)))
(define go
  (subr pure () int)
  (lambda ()
    (let ((w (the t (lambda (m) (let ((m2 (the mt m))) (let ((g (with m2 f))) (g m2)))))))
      (let ((m3 (the mt (module (define f t w))))) (w m3)))))
(go)
