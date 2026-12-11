;; => (7 1 3)
;; A type form's word written by its kernel path, `#%fx::w`, as a renamed template writes one in a
;; `with`'s body (`TODO.md` §341): the word, in a type as in an expression; a `select`'s path's
;; `with` too. A type form no kernel word names (`listof`) has no such path.
(define o (module
  (define inner (module (define-type t int) (define-type (f (a type)) (listof a acyclic))))))
(list ((the (#%fx::subr pure () (#%fx::select (#%fx::with o inner) t)) (lambda () 7)))
      (car (the ((#%fx::select (with o inner) f) int) (list 1 2)))
      (extract (the (#%fx::productof (1 (#%fx::select (#%fx::with o inner) t))) (product (1 3))) 1))
