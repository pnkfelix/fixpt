;;; `equal?` of a quoted symbol, which every compiler runs as `eq?`
;;; (`TODO.md` §326, 3): a symbol made from its name is the quoted one, a
;;; gensym of the same name is not, nor a string, a list or a number.
(define gen datum (gensym "" 'apple))
(define kind (subr (maxeff (read @globals) spin) (datum) int)
  (lambda (x)
    (cond ((equal? x 'apple) 1)
          ((equal? 'pear x) 2)
          ((equal? x gen) 3)
          (else 0))))
(define made datum (string->symbol (string-append "app" "le")))
(list (kind 'apple) (kind made) (kind 'pear) (kind gen) (kind "apple") (kind '(apple))
      (kind 7) (if (equal? 'apple made) 1 0) (if (equal? made 'apple) 1 0)
      (if (equal? gen 'apple) 1 0))
