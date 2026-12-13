;; A module file that includes another's values and defines an item of one
;; of them (`TODO.md` §133): both compilers make the same words of it.
(include (load-module "included-maker.fx"))
(define z (subr (alloc @heap) () (ref int @heap)) mk)
(define y (lambda () (mk)))
