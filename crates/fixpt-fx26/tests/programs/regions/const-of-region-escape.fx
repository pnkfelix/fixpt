;; ! the value of `letregion r` would outlive its region: its type is (subr (read (const r)) () int)
;; `(const r)` of any region, not only a place (`TODO.md` §367): its data
;; frozen, its lifetime `r`'s.
(define g (subr pure () (subr pure () int))
  (lambda ()
    (letregion r
      (let ((x (the (listof int (const r)) (list 1 2)))) (lambda () (car x))))))
((g))
