;;; Trailmarks and macros' names bound everywhere (`TODO.md` §341, 2; the
;;; user's, 2026-12-10: "make trailmarks and macro names bindable
;;; everywhere"): a trailmark the program writes under a binder of its name
;;; is the variable, no trailmark, in a use's pattern too (a template's is
;;; the trailmark, by hygiene); a use's binder may be one, and a template's
;;; value binder a trailmark or a macro's name.
(define-syntax mark (trailmark))
(define-syntax pick (macro (_ (oneof (trailmark mark) expr)) expr)
  (syntax-rules #:trailmarks (mark) ((_ mark) 1) ((_ e) e)))
(define-syntax pick-else (macro (_ (oneof (trailmark else) expr)) expr)
  (syntax-rules #:trailmarks (else) ((_ else) 2) ((_ e) e)))
(define-syntax via (macro (_) expr) (syntax-rules ((_) (pick-else else))))
(define-syntax plus-one (macro (_ expr) expr) (syntax-rules ((_ e) (+ e 1))))
(define-syntax my-let (macro (_ (x @ bvar e @ expr) body @ expr) expr (bind x in body))
  (syntax-rules ((_ (x e) body) (let ((x e)) body))))
(define-syntax marked (macro (_ expr) expr) (syntax-rules ((_ a) (let ((mark a)) (* mark 3)))))
(define-syntax shadow (macro (_ expr) expr)
  (syntax-rules ((_ a) (let ((plus-one a)) (- 0 plus-one)))))
(define* marks (subr spin (int) (listof int acyclic))
  (lambda (n)
    (list (pick mark) (let ((mark n)) (pick mark))
          (pick-else else) (let ((else (+ n 1))) (pick-else else))
          (let ((else (+ n 2))) (via)) (let ((else n)) (plus-one else))
          (my-let (else (* n 10)) (+ else 1)) (marked n) (shadow n))))
(marks 4)
