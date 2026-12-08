; Rejected: reading a product made in arena `a` is an effect on it, so a
; closure that does is not `pure` while `a` is seen; the place's end masks
; it, as `frozen-read-effect.fx` shows of a frozen list.
(define total (subr pure (int) int)
  (lambda (n)
    (letrena a
      (let ((p (placing-in a (product (#:x n)))))
        (let ((f (the (subr pure () int) (lambda () (extract p #:x)))))
          (f))))))
