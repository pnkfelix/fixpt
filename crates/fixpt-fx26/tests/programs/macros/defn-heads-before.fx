;; ! `lt` is not defined at the top level
;; A head read in order: `lt` heads a list before the use that defines it as a macro, so it is
;; read as an application, as the expander reads it, and is no binder at the top level. A
;; later use does not make an earlier list a use of the macro it defines.
(define-syntax def-adder
  (macro (_ name @ bvar (many expr)) (defn (name (macro (_ expr) expr))))
  (syntax-rules
    ((_ name k) (define-syntax name (syntax-rules ((_ e) (+ e k)))))))
(define-syntax def-mk
  (macro (_ name @ bvar)
         (defn (name (macro (_ n @ bvar)
                            (defn (n (macro (_ (x @ bvar e @ expr) body @ expr) expr
                                       (bind x in body))))))))
  (syntax-rules
    ((_ name)
     (define-syntax name
       (macro (_ n @ bvar)
              (defn (n (macro (_ (x @ bvar e @ expr) body @ expr) expr (bind x in body)))))
       (syntax-rules
         ((_ n) (define-syntax n (macro (_ (x @ bvar e @ expr) body @ expr) expr (bind x in body))
                  (syntax-rules ((_ (x e) body) (let ((x e)) body))))))))))
(define-syntax back
  (macro (_ v @ bvar) (defn v))
  (syntax-rules
    ((_ v) (begin (define v (lambda () (lt (y 1) (+ y 1)))) (def-mk mk) (mk lt)))))
(back six)
(six)
