;; `#t`, `#f` and `#u` told by datum, not by name (`TODO.md` §371, Kayak's
;; request): `|#t|`, `|#f|` and `|#u|` are names like any, a symbol quoted,
;; alone or in a list, and a variable in code; `#u` reads as unit's own
;; datum. Before, a quoted list's `|#t|` was the boolean, `'|#u|` and `'#u`
;; one symbol, and `(+ |#t| 1)` refused as a `bool`'s.
(define d datum '(#t |#t| |#f| #u |#u|))
(define |#t| int 5)
(write '|#t|)
(write d)
(write `(#t ,(if #f 1 2) |#f|))
(write (list (symbol? '#u) (symbol? '|#u|) (unit? '#u)))
(+ |#t| 1)
