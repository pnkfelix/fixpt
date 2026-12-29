; Rejected: the receiver's effect is a variable, which may hide a `comefrom`:
; the `cwcc` call says `spin`, as `cwcc-captures.fx`'s does.
(define-effect D (maxeff (write @d) (read (globals leave))))
(define-type cc (composable int int D @p))
(define leave
  (poly ((e effect)) (subr e ((subr e () int)) int))
  (plambda ((e effect))
    (lambda (cb)
      ((proj (proj (proj cwcc @k) int) (maxeff e (goto @k)))
       (lambda ((k (subr (goto @k) (int) void))) (begin (cb) (k 0)))))))
(define loop
  (subr (read (globals leave)) () int)
  (lambda ()
    (let ((c (the (ref (listof cc acyclic) @d) (new nil)))
          (tag ((proj (proj make-continuation-prompt-tag @p) int int D))))
      (begin
        (prompt
          tag
          ((proj leave (maxeff (write @d) (comefrom @p)))
           (lambda ()
             ((proj (proj call-with-composable-continuation @p) int int D int (write @d))
              (lambda ((j cc)) (begin (set c (the (listof cc acyclic) (cons j nil))) 0))
              tag)))
          (lambda ((v int)) v))
        ((car (get c)) 0)))))
(loop)
