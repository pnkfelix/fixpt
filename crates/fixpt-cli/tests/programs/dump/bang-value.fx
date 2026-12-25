;; A program whose last form's value is written `!!done`, dumped
;; (`TODO.md` §366): not a failure, which `fixpt dump` read from a written
;; value beginning `!!`.
(define main (subr pure () int) (lambda () 7))
'!!done
