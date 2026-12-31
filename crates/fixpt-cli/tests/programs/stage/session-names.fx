;; A session's step that defines syntax defines nothing else (`TODO.md`
;; §366): the session's own globals spelled as its steps once padded a
;; syntax step with, `%syntax-N` (`(define %syntax-N #u)`), and as an
;; import's hidden module was, `%import-N`, are the program's, which no
;; step takes over.
(define api (module (define one int 1)))
(define-type api-type (moduleof (val one int)))
(define s (sessionof api-type @heap) (make-session api))
(define-effect sessioning (maxeff stage spin (read @heap) (write @heap) (read (globals s message))))
(define message (subr pure (stage-failure) string) (lambda (why) (extract why message)))
(define form (subr sessioning (datum) string)
  (lambda (code)
    (session-check s spin int code
      (c (tagcase c
           (expression p (int->string (p)))
           (definition d
             (tagcase (session-commit! s d (sum shadow #u))
               (defined n (string-append "defined " n))
               (failed why (string-append "not defined: " (message why)))))))
      (why (string-append "refused: " (message why))))))
(define line (subr (io stdout) (string) unit)
  (lambda (x) (begin (write-out (string-append x "\n")) #u)))
(define main
  (subr (maxeff sessioning (io stdout) (read (globals form line))) () int)
  (lambda ()
    (begin
      (line (form '(define %syntax-0 int 7)))
      (line (form '(define %syntax-1 int 8)))
      (line (form '(define %import-1 int 9)))
      (line (form '(define-syntax twice (syntax-rules ((_ e) (+ e e))))))
      (line (form '(define kit (load-module "loads/macros.fx"))))
      (line (form '(import-with-syntax kit (only thrice))))
      (line (form '(+ (twice (thrice 1)) (+ %syntax-0 (+ %syntax-1 %import-1)))))
      0)))
