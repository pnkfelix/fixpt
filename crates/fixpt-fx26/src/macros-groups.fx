;;; Typed hygienic macros, in FX-26: one checker for macros, step 2b (the user's "Okay",
;;; 2026-12-18): a clause's pattern's lists by ellipsis under no other, each a group, one value of
;;; the signature's family there, whose elements' parts are the variables under it (`macros.rs`'s
;;; `pattern_vars` and `groups_under`). Part of the expander: loaded by `macros-match.fx`, and
;;; loading `macros-scopes.fx`, which it gives on.

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
(define scopes-module ((proj (load-module "fx26:macros-scopes.fx") rs re rm rc rp)))
(define align-module (with scopes-module align-module))
(define types-module (with align-module types-module))
(define parser-module (with types-module parser-module))
(define reader-types (with parser-module reader-types))
(import reader-types (type syn))
(import parser-module syn-symbol? syn-symbol)
(import types-module split (type fails))
(import align-module node-imports node-syn node-core node-kids k-pair k-form k-seq k-desc env-empty
        env-levels pvar? (type pvars env))
(import scopes-module imported)
(define worlds-module (with align-module worlds-module))
(import worlds-module (type group groups syms))

;; The groups of the pattern aligned at node `root`, its variables `ps`.
(define groups-of (->* (fails int pvars) groups)
  (lambda (fail root ps) (groups-made (groups-under fail root env-empty) ps)))
;; The lists by ellipsis under node `at` that no other is over (step 2b's groups, `macros.rs`'s
;; `groups_under`), each with the environment it is in, as `walk` finds it.
(define-type seq-envs (listof (tupleof int env) acyclic))
(define groups-under (->* (fails int env) seq-envs)
  (lambda (fail at env)
    (let ((env2 (imported fail (node-imports at) env (node-syn at))))
      (tagcase (node-kids at)
        (k-pair (x y) (let ((a (groups-under fail x env2))) (append a (groups-under fail y env2))))
        (k-form (x) (groups-under fail x env2))
        (k-seq (x) (the seq-envs (list (tuple at env2))))
        (k-desc (xs) (groups-each fail xs env2))
        (else y (the seq-envs nil))))))
(define groups-each (->* (fails (listof int acyclic) env) seq-envs)
  (lambda (fail xs env)
    (if (null? xs)
        nil
        (let ((a (groups-under fail (car xs) env))) (append a (groups-each fail (cdr xs) env))))))
;; Each of lists by ellipsis `ss` a group (`macros.rs`'s `pattern_vars`): its type, the environment
;; it is in, the pattern variables of its element's pattern, and that pattern.
(define groups-made (->* ((listof (tupleof int env) acyclic) pvars) groups)
  (lambda (ss ps)
    (if (null? ss)
        nil
        (let* ((at (extract (car ss) 1))
               (elem (node-syn (tagcase (node-kids at) (k-seq (x) x) (else y at)))))
          (cons (tuple (node-core at) (env-levels (extract (car ss) 2)) (pvars-in elem ps nil) elem)
                (groups-made (cdr ss) ps))))))
;; The pattern variables of `ps` in syntax `s`, in order, onto `out`, each once.
(define pvars-in (->* (syn pvars syms) syms)
  (lambda (s ps out)
    (if (syn-symbol? s)
        (let ((n (syn-symbol s)))
          (if (and (pvar? n ps) (not (sym-once? n out))) (append out (list n)) out))
        (let ((p (split s)))
          (if (null? p) out (pvars-in (car (cdr p)) ps (pvars-in (car p) ps out)))))))
(define sym-once? (->* (symbol syms) bool)
  (lambda (s ss) (and (not (null? ss)) (or (symbol=? s (car ss)) (sym-once? s (cdr ss))))))
