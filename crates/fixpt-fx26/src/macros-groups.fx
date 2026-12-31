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
(import scopes-module imported walk heads-read new-heads heads-decided
        (type head-readings))
(import align-module align nodes-reset! nnodes heads pending macro? k-binder (type found sty))
(import types-module fail-at name-in? reserved-sym? s-expr s-defn s-literal s-mark)
(import parser-module (type names))
(define nodes-module (with align-module nodes-module))
(import nodes-module mark-now)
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

;;; ------------------------------------------------------------ heads read in order

;; Template `template`, of type `made`, aligned and walked, each pending list
;; read by its scope in the order the template is written (`typed-macros.md`,
;; "Decided: a template's heads read in order"; `clause`'s): its root, what
;; the walk found, and each pending list's reading (`heads-read`). Each
;; decided once, first to last (`heads-decided`); at the first a macro's
;; use, aligned and walked again (`heads`).
(define aligned-heads (->* (fails pvars sty syn) (tupleof int found head-readings))
  (lambda (fail ps made template)
    (let* ((root (begin (if (null? (get heads)) (set heads-decided nil) #u) (nodes-reset!)
                        (align fail 1 ps made template -1 nil)))
           (found (walk fail root env-empty #f 0))
           (read (if (null? (get pending)) (the head-readings nil) (heads-read fail found)))
           (new (new-heads fail read)))
      (if (null? new)
          (begin (template-words-said fail) (tuple root found read))
          (begin (set heads (append (get heads) new)) (aligned-heads fail ps made template))))))
;; A kernel's word, a macro's name or a trailmark the template binds and
;; writes where a form or macro reads it by name: read by its spelling, not
;; as its binder, so refused (`macros.rs`'s `clause`, `TODO.md` §341, 2).
(define template-words-said (->* (fails) unit)
  (lambda (fail)
    (let ((ws (bound-words 0 (get nnodes) nil)))
      (if (null? ws) #u (words-read-said fail ws 0 (get nnodes))))))
(define bound-words (->* (int int names) names)
  (lambda (i n out)
    (if (>= i n)
        out
        (bound-words (+ i 1) n (tagcase (node-kids i)
                                 (k-binder (w d) (if (or d (not (spelt-word? w))) out (cons w out)))
                                 (else y out))))))
(define words-read-said (->* (fails names int int) unit)
  (lambda (fail ws i n)
    (cond ((>= i n) #u)
          ((null? (word-read-at i ws)) (words-read-said fail ws (+ i 1) n))
          (else (let ((w (§symbol->string (car (word-read-at i ws)))))
                  (fail-at fail (string-append "this template binds `" w "` and writes it where a "
                                               "form or a macro reads it by its name, which a "
                                               "template reads by its spelling, not as its "
                                               "binder: rename the binder") (node-syn i)))))))
(define word-read-at (->* (int names) names)
  (lambda (i ws)
    (let ((one (lambda ((n symbol)) (if (name-in? n ws) (list n) (the names nil)))))
      (tagcase (node-core i)
        (s-expr () (head-word (node-syn i) one)) (s-defn () (head-word (node-syn i) one))
        (s-literal (n) (one n)) (s-mark (n k) (one n)) (else y nil)))))
(define head-word (->* (syn (subr pure (symbol) names)) names)
  (lambda (s one)
    (let ((p (split s)))
      (if (and (not (null? p)) (syn-symbol? (car p))) (one (syn-symbol (car p))) nil))))
(define spelt-word? (->* (symbol) bool)
  (lambda (w) (or (reserved-sym? w) (macro? w) (> (mark-now w) 0))))
