;;; `(string->symbol "name")` of a literal, which every compiler makes as
;;; the quote `'name` (`TODO.md` §326, 2): the one symbol of the name, as
;;; one made at run time is; a name a quote writes with bars, and the empty
;;; one, too. A program's own `string->symbol` is called.
(define b (subr pure (bool) int) (lambda (x) (if x 1 0)))
(define op-of (subr (maxeff spin (read @globals)) (symbol) int)
  (lambda (op)
    (cond ((symbol=? op (string->symbol "=")) 1)
          ((eq? op (string->symbol "a b")) 2)
          ((equal? op (string->symbol "")) 3)
          (else 0))))
(define made (subr pure (string string) symbol)
  (lambda (x y) (string->symbol (string-append x y))))
(list (op-of '=) (op-of (made "a" " b")) (op-of (made "" "")) (op-of 'x)
      (b (eq? (string->symbol "abc") 'abc)) (b (eq? (string->symbol "abc") (made "ab" "c")))
      (b (eq? (string->symbol "abc") 'abd))
      (let ((string->symbol (lambda ((s string)) 'other))) (b (eq? (string->symbol "x") 'other))))
