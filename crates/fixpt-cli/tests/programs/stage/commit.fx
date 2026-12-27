;; A commit's initializer runs as the program commits the definition
;; (`session-commit!`), not as it is checked: its output follows what the
;; program writes between. (Before 2026-12-26 this called `session-commit!`'s
;; two halves apart, `%session-ready` and `%session-committed!`, now the front
;; end's own, `TODO.md` §366.)
(define api (module (define base 10)))
(define-type api-type (moduleof (val base int)))
(define s (sessionof api-type @heap) (make-session api))
(define line (subr (io stdout) (string) unit)
  (lambda (x) (begin (write-out (string-append x "\n")) #u)))
(define main
  (subr (maxeff stage spin (io stdout) (read @heap) (write @heap) (read (globals s line))) () int)
  (lambda ()
    (session-check s (io stdout) int
                   '(define k (begin (write-out "initializer\n") (+ base 1)))
      (c (tagcase c
           (expression p 1)
           (definition d
             (begin (line "checked")
                    (tagcase (session-commit! s d (sum #:shadow #u))
                      (defined n (begin (line (string-append "defined " n)) 0))
                      (failed why (begin (line (extract why message)) 3)))))))
      (why (begin (line (extract why message)) 4)))))
