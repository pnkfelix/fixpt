;; An imported macro's expansion holding `()`: given in its use, written by
;; its template, and in a type (Heist's report, 2026-12-16).
(define lib (load-module "empty-list.fx"))
(import-with-syntax lib (only same thunk loop))
(define seven (subr pure () int) (same (lambda () 7)))
(define eight (subr pure () int) (thunk 8))
(list (seven) (eight) (loop go pure () int 9)
      (loop go spin ((n int 3)) int (if (= n 0) 10 (go (- n 1)))))
