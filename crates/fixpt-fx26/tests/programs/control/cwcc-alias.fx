; Rejected: `cwcc` named only to call it (F15). Bound to another name, its
; call escaped F3's rule, and this `pure` procedure looped forever. (Bound
; first: an I-cell of a continuation is refused too, since 2026-12-02, as
; one of what may not cross into a process, `make-icell`'s `sendable`.)
(define loop (subr pure () int)
  (lambda ()
    (let ((callcc cwcc)
          (c (the (icell (subr (goto @k) (int) void) @c) (make-icell))))
      (begin
        ((proj (proj (proj callcc @k) int) (write @c))
          (lambda ((k (subr (goto @k) (int) void))) (begin (icell-put! c k) 0)))
        ((icell-get c) 0)))))
