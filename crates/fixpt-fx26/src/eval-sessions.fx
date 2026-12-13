;;; A session's steps on the evaluator (`fx-ast-eval`; `TODO.md` §346):
;;; checked by the session's own front end (`sessions26.rs`, the
;;; conductor's `session-step`), and run by the evaluator as that checker
;;; found them, as `run-checked-more` runs a form's (`eval-core.fx`'s
;;; `ev-session-ran`), never read or parsed again. A file of one expression
;;; (`load-input`), which the conductor applies to how far its parser has
;;; numbered trees, and how to move that on: each front end has its own
;;; module of it. In a session's, what its steps run, kept until taken; in
;;; the program's, which the evaluator runs in, each session's front end,
;;; by the session's number, and what the evaluator asks of it.
(let* ((eval-types (load-module "fx26:eval-types.fx"))
       (check-resolve-types (load-module "fx26:check-resolve-types.fx"))
       (check-env-types (load-module "fx26:check-env-types.fx")))
  (lambda ((walked (subr (select eval-types evals) () int))
           (walk-to! (subr (select eval-types evals) (int) unit)))
    (module
(hide (include eval-types) (include check-resolve-types) (include check-env-types))
;; In a session's front end: what each step it kept and did not compile
;; runs (`checked-tops`), and what its checker found of it, oldest first,
;; until the evaluator takes them (`session-take`).
(define empty ev-ran (product (1 nil) (2 nil) (3 nil) (4 nil) (5 0)))
(define eval-taken (ref ev-ran @t) (new empty))
(define eval-keep!
  (->* ((listof k-run acyclic) k-facts k-with-list k-reshape-list) unit)
  (lambda (runs facts withs reshapes)
    (let ((t (get eval-taken)))
      (set eval-taken
           (product (1 (append (extract t 1) runs)) (2 (append facts (extract t 2)))
                    (3 (append withs (extract t 3))) (4 (append reshapes (extract t 4)))
                    (5 0))))))
;; Those taken, and how far this front end has numbered trees.
(define session-take ev-session-take
  (lambda ()
    (let ((t (get eval-taken)))
      (begin (set eval-taken empty)
             (product (1 (extract t 1)) (2 (extract t 2)) (3 (extract t 3)) (4 (extract t 4))
                      (5 (walked)))))))
;; Its trees numbered past the program's front end's, as `stage`'s are
;; (`stage-runs`): told how far that one has numbered, before each step
;; (`eval-session-sync!`).
(define session-walk! ev-session-walk (lambda (w) (walk-to! w)))

;; In the program's front end: each session's front end, by the session's
;; number, given when made (`eval-session!`, which tells it how far this
;; one has numbered).
(define-type ends (productof (1 int) (2 ev-session-take) (3 ev-session-walk)))
(define eval-sessions (ref (listof ends acyclic) @t) (new nil))
(define eval-session-of (->* (int) (listof ends acyclic))
  (lambda (n)
    (letrec ((find (subr (maxeff (read @t) spin) ((listof ends acyclic)) (listof ends acyclic))
               (lambda (es)
                 (cond ((null? es) nil)
                       ((= (extract (car es) 1) n) (list (car es)))
                       (else (find (cdr es)))))))
      (find (get eval-sessions)))))
(define eval-session! (->* (int ev-session-take ev-session-walk) unit)
  (lambda (n take walk)
    (begin (set eval-sessions (cons (product (1 n) (2 take) (3 walk)) (get eval-sessions)))
           (walk (walked)))))
;; Before each step of session `n`'s: its numbers past this one's.
(define eval-session-sync! (->* (int) unit)
  (lambda (n)
    (let ((e (eval-session-of n)))
      (if (null? e) #u ((extract (car e) 3) (walked))))))
;; What session `n`'s steps run, taken, for the evaluator; this front end's
;; numbers go on past theirs.
(define session-front ev-session-entry
  (lambda (n)
    (let ((e (eval-session-of n)))
      (if (null? e)
          (sum failed (product (kind (sum refused #u))
                               (message "this session's front end is not known here")
                               (start 0) (end 0)))
          (let ((r ((extract (car e) 2))))
            (begin (walk-to! (extract r 5)) (sum ran r))))))))))
