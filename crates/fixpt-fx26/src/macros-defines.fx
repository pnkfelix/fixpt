;;; Typed hygienic macros, in FX-26: the macros a template defines (step 2f,
;;; `docs/research/macros-one-checker.md`), read as `macros.rs`'s `inner_sig` and `inner_fit` read
;;; them: each held to its signature where the macro whose template defines it is defined. Loaded
;;; by `macros.fx`, which gives it its alignment of a pattern; loads the rest, and gives it on.

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
(define procedural-module ((proj (load-module "fx26:macros-procedural.fx") rs re rm rc rp)))
(define solve-module (with procedural-module solve-module))
(define infer-module (with solve-module infer-module))
(define files-module (with infer-module files-module))
(define align-module (with files-module align-module))
(define nodes-module (with align-module nodes-module))
(define words-module (with nodes-module words-module))
(define types-module (with align-module types-module))
(define parser-module (with types-module parser-module))
(define reader-types (with parser-module reader-types))
(import reader-types lst dotted (type syn))
(import parser-module syn-symbol? syn-symbol syn-name len nth parse-tag p-ok p-err
        (type syns-a names presult) (effect parses))
(import types-module split s-export s-nil bind-rib fail-at (type sty entries fails))
(import files-module written-one signature-of)
(import nodes-module earlier-saved earlier-begin! earlier-restore! syntax-sig-read symbols-onto)
(import solve-module infer-caught)
(import types-module proper-items)
(import words-module rebuilt)
(import align-module node-export node-kids node-syn nnodes k-pvar k-form)
(import types-module delta=? syntax-sig-of show-syn)
(define scopes-module (with files-module scopes-module))
(import scopes-module nav)

(define transformer? (->* (syn) bool)
  (lambda (t)
    (let ((h (head-word t)))
      (or (string=? h "er-macro-transformer") (string=? h "sc-macro-transformer")
          (string=? h "rsc-macro-transformer")))))
(define rules? (->* (syn) bool) (lambda (t) (string=? (head-word t) "syntax-rules")))
(define head-word (->* (syn) string)
  (lambda (t)
    (tagcase t
      (lst (items d a b x)
        (if (and (not (null? items)) (syn-symbol? (car items))) (syn-name (car items)) ""))
      (else y ""))))
(define inner-fail (->* (string int int) void)
  (lambda (message a b) (abort-current-continuation parse-tag (p-err message a b))))
;; What a parse said, why it failed ("" if it did not).
(define-type written-got (tupleof string syns-a names syns-a))
(define inner-written (ref written-got rs) (new (tuple "" nil nil nil)))
;; `define-syntax` `items` read as the expander reads a macro's definition: why not, or its
;; signature, if written (in a list of one), its literals and its clauses.
(define written-read (->* (syns-a) written-got)
  (lambda (items)
    (tagcase (prompt parse-tag
                     (let ((w (written-one inner-fail (nth items 1) (cdr (cdr items)) (car items)
                                           "`(define-syntax name [signature] transformer)`")))
                       (begin (set inner-written (tuple "" (extract w 2) (extract w 3)
                                                        (extract w 4)))
                              (p-ok nil)))
                     (lambda ((r presult)) r))
      (p-err (why a b) (tuple why (the syns-a nil) (the names nil) (the syns-a nil)))
      (else y (get inner-written)))))
;; The defined macro's signature: its syntax type and what it makes (`signature-of`'s), or why
;; not.
(define-type signed-got (tupleof string sty int))
(define inner-signed-got (ref signed-got rs) (new (tuple "" (s-nil) 0)))
;; Signature `s` read: why not, or its syntax type and what it makes.
(define signature-read (->* (syn) signed-got)
  (lambda (s)
    (tagcase (prompt parse-tag
                     (let ((r (signature-of inner-fail s)))
                       (begin
                         (set inner-signed-got
                              (if (null? (extract r 1))
                                  (tuple "" (extract r 2) (extract r 3))
                                  (tuple (string-append "a macro a template defines, of a `poly` "
                                                        "signature: not yet")
                                         (s-nil) 0)))
                         (p-ok nil)))
                     (lambda ((r presult)) r))
      (p-err (why a b) (tuple (string-append "the signature of a macro a template defines: " why)
                              (s-nil) 0))
      (else y (get inner-signed-got)))))
;; The signature the clause's signature `sig` says a use defines by name `n`, a part of pattern
;; `pattern`, `(defn (ℓ (macro σ)))`: its syntax type and what it makes, in a list of one; none.
(define rib-sig (->* (sty syn symbol) (listof (tupleof sty int) acyclic))
  (lambda (sig pattern n)
    (tagcase sig
      (s-export (b x) (tagcase x (bind-rib (es) (rib-sig-in es pattern n)) (else y nil)))
      (else y nil))))
(define rib-sig-in (->* (entries syn symbol) (listof (tupleof sty int) acyclic))
  (lambda (es pattern n)
    (if (null? es)
        nil
        (let* ((d (extract (car es) 2)) (at (syn-at pattern (extract (car es) 1)))
               (read (if (>= d 100) (syntax-sig-read d) nil)))
          (if (and (not (null? read)) (not (null? at)) (syn-symbol? (car at))
                   (symbol=? (syn-symbol (car at)) n))
              read
              (rib-sig-in (cdr es) pattern n))))))
;; The part of `s` at address `a` (`#t` its car), in a list of one; none if it has none.
(define syn-at (->* (syn (listof bool acyclic)) (listof syn acyclic))
  (lambda (s a)
    (if (null? a)
        (list s)
        (let ((p (split s)))
          (if (null? p) nil (syn-at (if (car a) (car p) (car (cdr p))) (cdr a)))))))
;; Each of `cs`, each `(... ...)` in it the ellipsis it stands for; its unchanged parts kept.
(define map-unescaped (->* (syns-a) syns-a)
  (lambda (cs) (if (null? cs) nil (cons (unescaped (car cs)) (map-unescaped (cdr cs))))))
(define unescaped (->* (syn) syn)
  (lambda (s)
    (tagcase s
      (lst (items d a b x)
        (if (and (= (len items) 2) (dots? (car items)) (dots? (nth items 1)))
            (car items)
            (let ((new (map-unescaped items)))
              (if (same-syns? new items) s (rebuilt s new nil)))))
      (dotted (items t d a b x)
        (let ((new (map-unescaped items)) (u (unescaped t)))
          (if (and (same-syns? new items) (eq? u t)) s (rebuilt s new (list u)))))
      (else y s))))
(define dots? (->* (syn) bool) (lambda (x) (and (syn-symbol? x) (string=? (syn-name x) "..."))))
(define same-syns? (->* (syns-a syns-a) bool)
  (lambda (xs ys)
    (or (and (null? xs) (null? ys))
        (and (not (null? xs)) (not (null? ys)) (eq? (car xs) (car ys))
             (same-syns? (cdr xs) (cdr ys))))))
;; Each `define-syntax` by `syntax-rules` in template `t`, of a clause of pattern `pattern` and
;; signature `sig`, at any depth, whose macro's signature is said or written: its signature read,
;; and each of its clauses' patterns fitting it (`fit`, `macros.fx`'s `pattern-vars`), as a
;; macro's own are held to theirs (B, the user's "Let's try B for now", 2026-12-19). A clause whose
;; pattern names a name of the patterns around it, `outer`, is held to it where a use defines it.
(define-type fitter (subr (maxeff (read @globals) spin parses) (fails sty syn int names) unit))
(define inner-fit! (->* (fails syn syn sty names fitter) unit)
  (lambda (fail t pattern sig outer fit)
    (let ((items (tagcase t (lst (items d a b x) items) (else y nil))))
      (if (and (>= (len items) 3) (syn-symbol? (car items))
               (string=? (syn-name (car items)) "define-syntax"))
          (let ((w (written-read items)))
            (if (or (not (string=? (extract w 1) "")) (null? (extract w 4)))
                #u
                (fit-signed! fail w items pattern sig outer fit)))
          (fit-each! fail items pattern sig outer fit)))))
(define fit-each! (->* (fails syns-a syn sty names fitter) unit)
  (lambda (fail xs pattern sig outer fit)
    (if (null? xs)
        #u
        (begin (inner-fit! fail (car xs) pattern sig outer fit)
               (fit-each! fail (cdr xs) pattern sig outer fit)))))
(define fit-signed! (->* (fails written-got syns-a syn sty names fitter) unit)
  (lambda (fail w items pattern sig outer fit)
    (let* ((name (syn-name (nth items 1)))
           (said (rib-sig sig pattern (syn-symbol (nth items 1))))
           (got (cond ((not (null? said)) (tuple "" (extract (car said) 1) (extract (car said) 2)))
                      ((null? (extract w 2)) (tuple "-" (s-nil) 0))
                      (else (signature-read (car (extract w 2)))))))
      (cond
        ((string=? (extract got 1) "-") #u)
        ((not (string=? (extract got 1) ""))
         (fail-at fail (string-append "`" name "`, the macro this template defines: "
                                      (extract got 1))
                  (nth items 2)))
        (else
          (let ((saved (earlier-saved)))
            (begin
              (earlier-begin! (extract got 2))
              (fit-clauses! fail (map-unescaped (extract w 4)) name (extract got 2) (extract got 3)
                            (extract w 3) outer fit)
              (earlier-restore! saved))))))))
(define fit-clauses! (->* (fails syns-a string sty int names names fitter) unit)
  (lambda (fail cs name sig made lits outer fit)
    (if (null? cs)
        #u
        (let* ((parts (tagcase (car cs) (lst (items d a b x) items) (else y nil)))
               (whole (if (null? parts) nil (split (car parts)))))
          (if (or (not (= (len parts) 2)) (null? whole))
              (fail-at fail (string-append "`" name "`, the macro this template defines: a clause "
                                           "is `((_ . pattern) template)`")
                       (car cs))
              (let* ((p (car (cdr whole))) (mine (syn-names p nil)))
                (begin
                  (if (any-in? mine outer)
                      #u
                      (begin
                        (fit (lambda (m a b)
                               (fail (string-append "`" name "`, the macro this template "
                                                    "defines, its signature said: " m)
                                     a b))
                             sig p made lits)
                        (inner-fit! fail (nth parts 1) p sig (append outer mine) fit)))
                  (fit-clauses! fail (cdr cs) name sig made lits outer fit))))))))
;; The names in `s`, onto `out`.
(define syn-names (->* (syn names) names)
  (lambda (s out)
    (if (syn-symbol? s)
        (cons (syn-symbol s) out)
        (let ((p (split s)))
          (if (null? p) out (syn-names (car (cdr p)) (syn-names (car p) out)))))))
(define any-in? (->* (names names) bool)
  (lambda (xs ys) (and (not (null? xs)) (or (name-in? (car xs) ys) (any-in? (cdr xs) ys)))))
(define name-in? (->* (symbol names) bool)
  (lambda (x ys) (and (not (null? ys)) (or (symbol=? x (car ys)) (name-in? x (cdr ys))))))
;; Each name the clause's signature `sig` says a use defines as a macro of σ, a part of `pattern`,
;; bound by the template (its nodes, as aligned) only as one: by `define-syntax` (its clauses held
;; to σ by `inner-fit!`) or by a use whose signature says it defines a macro of σ there; refused
;; where the macro is defined, not at a use (`macros.rs`'s twin; B, extended, the user's "Let's
;; extend B to def-five", 2026-12-19).
(define syntax-kept! (->* (fails sty syn) unit)
  (lambda (fail sig pattern)
    (let ((es (tagcase sig
                (s-export (b x) (tagcase x (bind-rib (es) es) (else y (the entries nil))))
                (else y (the entries nil)))))
      (if (promised-any? es) (kept-from! fail es pattern 0 (get nnodes)) #u))))
(define promised-any? (->* (entries) bool)
  (lambda (es) (and (not (null? es)) (or (>= (extract (car es) 2) 100) (promised-any? (cdr es))))))
;; The δ `es` gives name `n`, a part of `pattern`, if a macro's binder's, in a list of one.
(define promised-delta (->* (entries syn symbol) (listof int acyclic))
  (lambda (es pattern n)
    (if (null? es)
        nil
        (let ((d (extract (car es) 2)) (at (syn-at pattern (extract (car es) 1))))
          (if (and (>= d 100) (not (null? at)) (syn-symbol? (car at))
                   (symbol=? (syn-symbol (car at)) n))
              (list d)
              (promised-delta (cdr es) pattern n))))))
(define kept-from! (->* (fails entries syn int int) unit)
  (lambda (fail es pattern i n)
    (if (= i n)
        #u
        (begin
          (let ((ex (node-export i)))
            (if (null? ex)
                #u
                (tagcase (extract (car ex) 1)
                  (bind-rib (xs) (kept-each! fail es pattern xs (extract (car ex) 2) (node-syn i)
                                             (form-head i 0 n)))
                  (else y #u))))
          (kept-from! fail es pattern (+ i 1) n)))))
;; The head of the form whose operands are node `o`, "" if none.
(define form-head (->* (int int int) string)
  (lambda (o j n)
    (cond ((= j n) "")
          ((tagcase (node-kids j) (k-form (x) (= x o)) (else y #f)) (head-word (node-syn j)))
          (else (form-head o (+ j 1) n)))))
(define kept-each! (->* (fails entries syn entries int syn string) unit)
  (lambda (fail es pattern xs root s head)
    (if (null? xs)
        #u
        (begin
          (tagcase (node-kids (nav fail root (extract (car xs) 1) s))
            (k-pvar (m)
              (let ((p (promised-delta es pattern m)) (d (extract (car xs) 2)))
                (if (or (null? p)
                        (if (= d 1)
                            (string=? head "define-syntax")
                            (and (>= d 100) (delta=? (car p) d))))
                    #u
                    (fail-at fail (string-append "`" (§symbol->string m) "`, which its signature "
                                                 "says a use defines as a macro of `"
                                                 (show-syn (syntax-sig-of (car p))) "`, bound by `"
                                                 head "` as no such macro")
                             s))))
            (else y #u))
          (kept-each! fail es pattern (cdr xs) root s head)))))
;; The signature of the macro a template defines, by `items`, written `w`, of none written, in a
;; clause of pattern `pattern`: inferred from its clauses, as a top-level macro's is, each name
;; `pattern` binds an opaque part, as a free name is to the inference (`macros.rs`'s
;; `inner_inferred`); not yet where a part a use gives could change its shape, in a pattern of
;; its or at a list's head in a template of its.
(define inner-inferred (->* (written-got syns-a syn) signed-got)
  (lambda (w items pattern)
    (let* ((cs (map-unescaped (extract w 4)))
           (outer (names-but-parts (symbols-onto (list pattern) nil)))
           (why (inner-given cs outer)))
      (if (not (string=? why ""))
          (tuple why (s-nil) 0)
          (let ((sigs (infer-caught (list (tuple (syn-symbol (nth items 1)) (extract w 3) cs
                                                 (car items))))))
            (if (null? sigs)
                (tuple (string-append "a macro a template defines, of no signature written, none "
                                      "inferred: not yet")
                       (s-nil) 0)
                (let ((got (signature-read (car sigs))))
                  (if (string=? (extract got 1) "")
                      got
                      (tuple (string-append "a macro a template defines, its signature inferred: "
                                            (extract got 1))
                             (s-nil) 0)))))))))
;; Of names `ns`, those no pattern's `_` or `...`.
(define names-but-parts (->* (names) names)
  (lambda (ns)
    (cond ((null? ns) nil)
          ((or (string=? (§symbol->string (car ns)) "_")
               (string=? (§symbol->string (car ns)) "..."))
           (names-but-parts (cdr ns)))
          (else (cons (car ns) (names-but-parts (cdr ns)))))))
;; Why clauses `cs` of a macro a template defines may not be inferred alone: a part a use gives,
;; of `outer`, in a pattern, or at a list's head in a template; "" if none.
(define inner-given (->* (syns-a names) string)
  (lambda (cs outer)
    (if (null? cs)
        ""
        (let* ((parts (proper-items (car cs)))
               (in-pattern (if (null? parts) nil
                               (names-in-of (reverse (symbols-onto (list (car parts)) nil)) outer)))
               (at-head (if (< (len parts) 2) nil (head-given (nth parts 1) outer))))
          (cond ((not (null? in-pattern))
                 (string-append "a macro a template defines, of no signature written, a part `"
                                (§symbol->string (car in-pattern)) "` a use gives in its pattern: "
                                "not yet"))
                ((not (null? at-head))
                 (string-append "a macro a template defines, of no signature written, a part `"
                                (§symbol->string (car at-head)) "` a use gives at a list's head: "
                                "not yet"))
                (else (inner-given (cdr cs) outer)))))))
;; The first of `ns` that `outer` has, in a list of one.
(define names-in-of (->* (names names) names)
  (lambda (ns outer)
    (cond ((null? ns) nil)
          ((name-in? (car ns) outer) (list (car ns)))
          (else (names-in-of (cdr ns) outer)))))
;; A name of `given` heading a list in template `t`, at any depth, in a list of one (`macros.rs`'s
;; `head_given`).
(define head-given (->* (syn names) names)
  (lambda (t given)
    (let ((items (tagcase t (lst (is d a b x) is) (dotted (is tl d a b x) (append is (list tl)))
                   (else y nil))))
      (cond ((null? items) nil)
            ((and (syn-symbol? (car items)) (name-in? (syn-symbol (car items)) given))
             (list (syn-symbol (car items))))
            (else (heads-given items given))))))
(define heads-given (->* (syns-a names) names)
  (lambda (xs given)
    (if (null? xs)
        nil
        (let ((h (head-given (car xs) given))) (if (null? h) (heads-given (cdr xs) given) h)))))
