;; => 1
;; Nor a `define-rec`'s binding so spelled (`TODO.md` §366): its own.
(define-rec (|§shared:f| (subr pure () int) (lambda () 1)))
(|§shared:f|)
