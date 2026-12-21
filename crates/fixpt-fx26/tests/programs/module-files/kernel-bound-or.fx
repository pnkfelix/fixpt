;;; A file of one expression, for `load-input`, whose parameter `or` is an
;;; `int`, written at a list's head: a call of it, refused
;;; (`modules/kernel-bound-input-refused.fx`).
(lambda ((or int)) (or #f (= or 1)))
