;;; Staged code's module macros naming what the stage's module gives, its
;;; shape made from the type the code is checked as (`%stage-type`): a
;;; value, a type, a type function and an effect it defines (`open`), and
;;; an abstract type, an abstract type constructor and an effect a
;;; `moduleof` gives (`sealed`), each description carrying its kind. The
;;; same on every machine.
(define open
  (module (define-type t int)
          (define-type (f (a type)) (listof a acyclic))
          (define-effect e pure)
          (define x 41)))
(define sealed
  (the (moduleof (abs u type) (abs (g (a type)) type) (desc e pure)
                 (val v u) (val w (-> (u) int)) (val gv (g int)))
       (module (define-type u int) (define-type (g (a type)) (listof a acyclic))
               (define-effect e pure)
               (define v 7) (define w (lambda ((x u)) x)) (define gv (list 1)))))
(define failure (subr pure (stage-failure) string)
  (lambda (why) (string-append "refused: " (extract why message))))
(define in-open (subr (maxeff stage spin (read (globals open failure))) (datum) string)
  (lambda (code)
    (stage open pure int code (p (int->string (p))) (why (failure why)))))
(define in-sealed (subr (maxeff stage spin (read (globals sealed failure))) (datum) string)
  (lambda (code)
    (stage sealed pure int code (p (int->string (p))) (why (failure why)))))
(define line (subr (io stdout) (string) unit)
  (lambda (s) (begin (write-out (string-append s "\n")) #u)))
(line (in-open '(let ((m (module (define-syntax g (syntax-rules ((_) x))))))
                  (with m (g)))))
(line (in-open '(let ((m (module (define-syntax g (syntax-rules ((_ y) (the t y)))))))
                  (with m (g 3)))))
(line (in-open '(let ((m (module (define-syntax g
                                   (syntax-rules ((_ y) (car (the (f int) (list y)))))))))
                  (with m (g 4)))))
(line (in-open '(let ((m (module (define-syntax g
                                   (syntax-rules ((_ y) ((the (subr e () int) (lambda () y)))))))))
                  (with m (g 5)))))
(line (in-sealed '(let ((m (module (define-syntax g1 (syntax-rules ((_) (w (the u v))))))))
                    (with m (g1)))))
(line (in-sealed '(let ((m (module (define-syntax g2
                                     (syntax-rules ((_ y) (begin (the (g int) gv) y)))))))
                    (with m (g2 8)))))
(line (in-sealed '(let ((m (module (define-syntax g3
                                     (syntax-rules
                                      ((_ y) ((the (subr e () int) (lambda () y)))))))))
                    (with m (g3 9)))))
