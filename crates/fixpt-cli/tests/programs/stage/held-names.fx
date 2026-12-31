;;; The names a stage's and a session's wrapping give the code's types,
;;; `§stage-type` and its kin (`TODO.md` §366), are the front end's own,
;;; which no program writes: the code's `%stage-type` and
;;; `%stage-result-type`, which were those names, are unbound (before, the
;;; stage's type and the session's). The wrapping is read as the front
;;; end's own text, the code written out from its datum; what the code
;;; loads, as a program's: a file's `¤k` is the program's `¤k`, both read
;;; and run (before, refused on the checker written in Rust, `¤¤¤k`, and
;;; unbound on the evaluator, written `¤k`).
(define api (module (define one int 1)))
(define-type api-type (moduleof (val one int)))
(define s (sessionof api-type @heap) (make-session api))
(define-effect sessioning (maxeff stage spin (read @heap) (write @heap) (read (globals s message))))
(define message (subr pure (stage-failure) string) (lambda (why) (extract why message)))
(define staged (subr (maxeff stage spin (read (globals api message))) (datum) string)
  (lambda (code)
    (stage api pure int code
      (p (int->string (p)))
      (why (string-append "refused: " (message why))))))
(define form (subr sessioning (datum) string)
  (lambda (code)
    (session-check s spin int code
      (c (tagcase c
           (expression p (int->string (p)))
           (definition d
             (tagcase (session-commit! s d (sum #:shadow #u))
               (defined n (string-append "defined " n))
               (failed why (string-append "not defined: " (message why)))))))
      (why (string-append "refused: " (message why))))))
(define line (subr (io stdout) (string) unit)
  (lambda (x) (begin (write-out (string-append x "\n")) #u)))
(define main
  (subr (maxeff sessioning (io stdout) (read (globals api staged form line))) () int)
  (lambda ()
    (begin
      (line (staged '(the %stage-type 5)))
      (line (staged '(with stage-module one)))
      (line (form '(the %stage-result-type 5)))
      (line (form '(define kit (load-module "loads/held.fx"))))
      (line (form '(with kit ¤k)))
      0)))
