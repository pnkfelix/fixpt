;; A program's global spelled as a standard binding of the front end's own,
;; `|§written|` (`TODO.md` §366): the program's, on every machine and
;; compiler, which find standard bindings by a name's text as held.
(define |§written| (subr pure (datum) string) (lambda (d) "mine"))
(|§written| 'a)
