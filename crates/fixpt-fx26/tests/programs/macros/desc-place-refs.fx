;; => 7
;; A use's place binder, `letrena`'s, referred to in the template as a value and in a description,
;; and a use's description binder in a description: each a reference of its own (`m-pref`,
;; `m-pdref`, `m-dref`), a place's binder a sort of its own, `pbinder`, apart from a description's.
(define-syntax with-list
  (macro (_ p @ place body @ expr) expr (bind p in body))
  (syntax-rules ((_ p body) (letrena p (car (the (listof int p) (rcons p body nil)))))))
(define-syntax with-region
  (macro (_ t @ dvar body @ expr) expr (bind t in body))
  (syntax-rules ((_ t body) (letregion t (begin (the (listof int t) nil) body)))))
(+ (with-list a 3) (with-region r 4))
