;; ! `f` would hide a procedure whose effect has `e`: kept where it reads, it could reach itself, unseen, so it must say `spin`
;; The effect of what `f` hides is not known, and may read where it is kept.
(define m (module (define-generative (f (e effect)) (subr e () int) #:seal up #:unseal run)))
(with m
  (let* ((run1 run)
         (up1 up)
         (r (the (ref (f (read @c)) @c) (new ((proj up1 (read @c)) (lambda () 1))))))
    (begin
      (set r ((proj up1 (read @c)) (lambda () (((proj run1 (read @c)) (get r))))))
      (((proj run1 (read @c)) (get r))))))
