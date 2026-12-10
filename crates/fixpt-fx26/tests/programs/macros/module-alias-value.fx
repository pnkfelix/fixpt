;; ! `k` is a value of this module, which no macro's name stands for
;; An alias among a `module`'s items (`TODO.md` §341, 5, C) of a value of
;; the module's: as at the top level, no macro's name stands for a value.
(define m (module (define k int 1) (define-syntax a k)))
1
