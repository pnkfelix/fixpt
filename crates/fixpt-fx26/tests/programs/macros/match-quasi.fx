;; => ((1 2 3) () (1 mul (2 3)) (3) (outer 1 (mul 2 3)) (x) (ok))
;; A typed `match` (`TODO.md` §319): a pattern's literals (`atom`, the
;; standard syntax type of any) match themselves, `,x` binds `x` for the
;; success branch; its last clause, any literal, quoted, its pattern
;; variable narrowed by the clauses before it to `atom`, which exports
;; nothing.
(define-syntax unquote (trailmark))
(define-syntax-rec
  (m1
   (macro/addressed
     (expr (mu pat (oneof (export () (cage)) (export atom (cage))
                          (export ((trailmark unquote) bvar) (cage (rho ((path #:d #:a) var))))
                          (export (pat . (import pat (cage (at (path #:a)))))
                                  (cage (at (path #:d)) (at (path #:a))))))
           (import expr (cage (at (path #:d #:a))))
           expr)
     expr)
   (syntax-rules #:trailmarks (unquote)
     ((_ t () k f) (if (null? t) k (f)))
     ((_ t (unquote x) k f) (let ((x t)) k))
     ((_ t (p . r) k f)
      (let ((v t) (g f)) (if (pair? v) (m1 (car v) p (m1 (cdr v) r k g) g) (g))))
     ((_ t a k f) (if (equal? t 'a) k (f))))))
(define d (the datum '(add 1 (mul 2 3))))
(define none (lambda () (the (listof datum acyclic) nil)))
(list (the datum (m1 d (add ,a (mul ,b ,c)) (list a b c) none))
      (the datum (m1 d (sub ,a ,b) (list a b) none))
      (the datum (m1 d (add ,a (,b . ,r)) (list a b r) none))
      (the datum (m1 d (add 1 (mul 2 ,c)) (list c) none))
      (the datum (let ((a 'outer)) (m1 d (add ,b ,c) (list a b c) none)))
      (the datum (m1 'x ,y (list y) none))
      ;; A string and a float, compared by `equal?`, as `eq?` would not.
      (the datum (m1 (the datum (list (the datum (string-append "a" "b")) (the datum 2.5)))
                     ("ab" 2.5) (list 'ok) none)))
