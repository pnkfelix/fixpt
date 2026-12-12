;;; Staged code that needs what its checker found to run: a module's macro
;;; naming a value the module's `with` gives (the shape of `%stage-type`),
;;; `extend` and `include` (the modules reshaped). The same on every
;;; machine: on the evaluator, refused and wrong before its stage was
;;; checked by a front end of its own, whose facts go with the code.
(define api (module (define x 41)))
(define failure (subr pure (stage-failure) string)
  (lambda (why) (string-append "refused: " (extract why message))))
(define number (subr (maxeff stage spin (read (globals api failure))) (datum) string)
  (lambda (code)
    (stage api pure int code
      (p (int->string (p)))
      (why (failure why)))))
(define line (subr (io stdout) (string) unit)
  (lambda (s) (begin (write-out (string-append s "\n")) #u)))
(define main
  (subr (maxeff stage spin (io stdout) (read (globals api number line failure))) () int)
  (lambda ()
    (begin
      (line (number '(let ((m (module (define-syntax g (syntax-rules ((_) x)))))) (with m (g)))))
      (line (number '(let ((m (extend (module (define a 1) (define b 2))
                                      (module (define b 20) (define c 300)))))
                       (+ (with m a) (+ (with m b) (with m c))))))
      (line (number '(let ((m (module (define c 300)
                                      (include (module (define a 1) (define b 20))))))
                       (+ (with m a) (+ (with m b) (with m c))))))
      0)))
