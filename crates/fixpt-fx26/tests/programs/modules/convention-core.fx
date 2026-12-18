;; => "core: target values closures code frames fuel; FX-26's: #t; variants apart: #t; read: #t"
;; An implementation's conformity (`fx26:convention.fx`'s `cv-core`, `cv-standard-core`,
;; `cv-variants`; `docs/fx26.md`, "A convention's core"; kayak's request, 2026-12-18), whatever
;; conventions it supports: its core, the roles FX-26 fixes, shared by every convention it
;; supports, is FX-26's for its target, clause for clause; each variant holds the rest of its
;; convention and none of the core, and the core with it is a convention, read as one.
(define cv (load-input "fx26:convention.fx"))
(define all (listof (listof string acyclic) acyclic)
  (the (listof (listof string acyclic) acyclic) (native-conventions)))
(define-type strs (listof string acyclic))
(define roles (subr (maxeff (read @globals) (alloc @heap) spin) (strs) string)
  (lambda (ts)
    (if (null? ts)
        ""
        (let ((r ((with cv cv-role-of) (car ts))))
          (if (null? (cdr ts)) r (string-append r " " (roles (cdr ts))))))))
(define none-core? (subr (maxeff (read @globals) spin) ((listof strs acyclic)) bool)
  (lambda (vs)
    (or (null? vs)
        (and (null? ((with cv cv-clauses-of) (car vs) #t)) (none-core? (cdr vs))))))
;; Each convention, as many clauses as its core and its variant, each of them its own.
(define each-whole?
  (subr (maxeff (read @globals) spin) (strs (listof strs acyclic) (listof strs acyclic)) bool)
  (lambda (core cs vs)
    (or (null? cs)
        (and (= (list-length (car cs)) (+ (list-length core) (list-length (car vs))))
             (string=? ((with cv cv-core-clause-differs) core ((with cv cv-clauses-of) (car cs) #t))
                       "")
             (each-whole? core (cdr cs) (cdr vs))))))
;; Each convention, read whole (`cv-read-clauses`): why the first is not, or "".
(define unread (subr (maxeff (read @globals) (alloc @heap) spin) ((listof strs acyclic)) string)
  (lambda (cs)
    (if (null? cs)
        ""
        (tagcase ((with cv cv-read-clauses) (car cs))
          (ok c (unread (cdr cs)))
          (refused why why)))))
(tagcase ((with cv cv-core))
  (ok core
    (let ((vs ((with cv cv-variants)))
          (standard ((with cv cv-core-clause-differs) ((with cv cv-standard-core)) core)))
      (string-append "core: " (roles core)
                     "; FX-26's: " (if (string=? standard "") "#t" standard)
                     "; variants apart: "
                     (if (and (none-core? vs) (= (list-length vs) (list-length all))
                              (each-whole? core all vs))
                         "#t" "#f")
                     "; read: " (let ((u (unread all))) (if (string=? u "") "#t" u)))))
  (refused why why))
