;; => (3 x)
;; Named syntax types (`TODO.md` §319, step 3): `atom`, the standard
;; environment's, a literal of any kind; `binder`, one this program defines,
;; `(define-syntax binder (syntax-type σ))`, bound as a trailmark is. A
;; `match` written with both.
(define-syntax unquote (trailmark))
(define-syntax binder
  (syntax-type (export ((trailmark unquote) bvar) (cage (rho ((path #:d #:a) var))))))
(define-syntax-rec
  (m1
   (macro/addressed
     (expr (mu pat (oneof (export () (cage)) (export atom (cage)) binder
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
     ((_ t a k f) (if (eq? t 'a) k (f))))))
(define d (the datum '(add #:k (mul #\c 3) x)))
(m1 d (add #:k (mul #\c ,n) ,y) (list n y) (lambda () nil))
