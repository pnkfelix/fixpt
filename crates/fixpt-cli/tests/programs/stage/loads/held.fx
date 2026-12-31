;;; A module file naming a program's name written `¤k`, held as `¤¤k`
;;; (`TODO.md` §366), which a session's step reads back the same
;;; (`held-names.fx`), and a macro naming it, which a program imports
;;; (`held-import.fx`).
(define ¤k 5)
(define-syntax getk (syntax-rules ((_) ¤k)))
