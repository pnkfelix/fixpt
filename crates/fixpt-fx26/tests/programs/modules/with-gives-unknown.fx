;; ! `if` is the kernel's form here, as outside this `with`, and `m` gives a value of that name
;; A module whose shape is not known where its `with`'s body is read (a
;; list's element): its names cannot bind a head there, so a kernel's word
;; is the form, refused where the module gives a value of its name
;; (`TODO.md` §341, 4 and 5).
(define-type sig (moduleof (val if (subr pure (int int int) int))))
(define k (lambda ((ms (listof sig))) (let ((m (car ms))) (with m (if 1 2 3)))))
1
