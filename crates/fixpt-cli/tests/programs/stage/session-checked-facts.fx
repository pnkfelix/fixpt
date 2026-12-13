;;; A session's steps that need what its checker found to run: a module's
;;; macro naming a value of the session's module, `extend` (the module
;;; reshaped) in an expression and in a definition committed, and that
;;; definition used after. The same on every machine: on the evaluator,
;;; refused before its sessions' steps were run as the session's own front
;;; end checked them, not read and parsed again (`TODO.md` §346).
(define api (module (define x 41)))
(define-type api-type (moduleof (val x int)))
(define s (sessionof api-type @heap) (make-session api))
(define line (subr (io stdout) (string) unit)
  (lambda (s) (begin (write-out (string-append s "\n")) #u)))
(define number
  (subr (maxeff stage spin (read @heap) (write @heap) (read (globals s))) (datum) string)
  (lambda (code)
    (session-check s spin int code
      (c (tagcase c
           (expression p (int->string (p)))
           (definition d
             (tagcase (session-commit! s d (sum #:rerun #u))
               (defined n (string-append "defined " n))
               (failed why (string-append "not defined: " (extract why message)))))))
      (why (string-append "refused: " (extract why message))))))
(define main
  (subr (maxeff stage spin (io stdout) (read @heap) (write @heap) (read (globals s number line)))
        ()
        int)
  (lambda ()
    (begin
      (line (number '(let ((m (module (define-syntax g (syntax-rules ((_) x)))))) (with m (g)))))
      (line (number '(let ((m (extend (module (define a 1) (define b 2))
                                      (module (define b 20) (define c 300)))))
                       (+ (with m a) (+ (with m b) (with m c))))))
      (line (number '(define m (extend (module (define a 1) (define b 2))
                                      (module (define b 20) (define c 300))))))
      (line (number '(+ (with m a) (+ (with m b) (with m c)))))
      (line (number 'x))
      0)))
