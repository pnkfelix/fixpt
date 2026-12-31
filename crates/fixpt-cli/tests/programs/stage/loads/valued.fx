;;; A module file's macro naming its file's value, which a session's step
;;; imports (`session-macros.fx`, `TODO.md` §370).
(define k 5)
(define-syntax getk (syntax-rules ((_) k)))
