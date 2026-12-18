;; => "core: target values closures code frames fuel; variants none of it: #t; each whole: #t"
;; A convention's core apart from its variants (`fx26:convention.fx`'s `cv-core`, `cv-variants`;
;; `docs/fx26.md`, "A convention's core"; kayak's request, 2026-12-18): what holds of any
;; implementation, whatever conventions it supports. The core is the roles FX-26 fixes, shared by
;; every convention supported; each variant holds the rest of its convention, and none of the core.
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
(tagcase ((with cv cv-core))
  (ok core
    (let ((vs ((with cv cv-variants))))
      (string-append "core: " (roles core)
                     "; variants none of it: " (if (none-core? vs) "#t" "#f")
                     "; each whole: "
                     (if (and (= (list-length vs) (list-length all)) (each-whole? core all vs))
                         "#t" "#f"))))
  (refused why why))
