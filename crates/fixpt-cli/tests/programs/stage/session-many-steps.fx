;; A session of 998 steps, then one that loads a file refused (`TODO.md` §366):
;; the session's texts and the files it loads are numbered apart. On
;; `rs-scheme-vm`, texts were numbered from 1 and loads from 1001, so the
;; text the last step made had the number of its load, whose refusal was
;; then placed in itself, and the run never ended.
(define api (module (define one int 1)))
(define-type api-type (moduleof (val one int)))
(define s (sessionof api-type @heap) (make-session api))
(define-effect sessioning (maxeff stage spin (read @heap) (write @heap) (read (globals s message))))
(define message (subr pure (stage-failure) string) (lambda (why) (extract why message)))
(define form (subr sessioning (datum) string)
  (lambda (code)
    (session-check s spin int code
      (c (tagcase c (expression p (int->string (p))) (definition d "pending")))
      (why (string-append "refused: " (message why))))))
(define-effect looping (maxeff sessioning (read (globals form fill))))
(define fill (subr looping (int) unit)
  (lambda (n) (if (= n 0) #u (begin (form '(+ 1 2)) (fill (- n 1))))))
(define main (subr (maxeff looping (io stdout)) () int)
  (lambda ()
    (begin (fill 998)
      (write-out (string-append (form '(define bad (load-module "loads/refused.fx"))) "\n"))
      0)))
