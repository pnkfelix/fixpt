;;; Typed hygienic macros, in FX-26: the names a program's walk reads a
;;; list by, `#%fx::w` the kernel's `w` (`TODO.md` §341, 2; `macros.rs`'s
;;; `kernel_path`, `clause_word`, `Aligner::reads_word`). Part of the
;;; expander: loaded by `macros-nodes.fx`, which gives it on.

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
(define types-module ((proj (load-module "fx26:macros-types.fx") rs re rm rc rp)))
(define parser-module (with types-module parser-module))
(define reader-types (with parser-module reader-types))
(import reader-types lst dotted atom (type syn))
(import parser-module syn-symbol? syn-symbol syn-name syn-start syn-expansion (type syns-a names))
(import types-module split unfold reserved-sym? name-in? s-union s-pair s-literal s-mark s-expr
        s-bvar s-id (type sty stys))

;; `w` of `#%fx::w`, `w` a kernel's word (`macros.rs`'s `kernel_path`);
;; else `n`.
(define fx-word (->* (string) string)
  (lambda (n)
    (let ((k (string-length n)))
      (if (and (> k 6) (string=? (substring n 0 6) "#%fx::")
               (reserved-sym? (string->symbol (substring n 6 k))))
          (substring n 6 k)
          n))))
;; `w` of a list `(#%fx::w …)`, `w` a kernel's word; else "".
(define kernel-word (->* (syn) string)
  (lambda (s)
    (let* ((hd (car (split s))) (n (if (syn-symbol? hd) (syn-name hd) "")))
      (if (string=? (fx-word n) n) "" (fx-word n)))))
;; Whether `s` is a name `#%fx::w`, `w` a kernel's word.
(define fx-path? (->* (syn) bool)
  (lambda (s) (and (syn-symbol? s) (not (string=? (fx-word (syn-name s)) (syn-name s))))))
;; The name list `s` is read by (`macros.rs`'s `clause_word`): its head; or,
;; a list of clauses', its first clause's head; in a list of one, or none.
(define clause-word (->* (syn) syns-a)
  (lambda (s)
    (let ((parts (split s)))
      (cond ((null? parts) nil)
            ((syn-symbol? (car parts)) (list (car parts)))
            (else (let ((inner (split (car parts))))
                    (if (and (not (null? inner)) (syn-symbol? (car inner)))
                        (list (car inner))
                        nil)))))))
;; Whether member `m` writes word `w` where `clause-word` finds it.
(define reads-word? (->* (sty symbol bool) bool)
  (lambda (m w at-head)
    (tagcase (unfold m)
      (s-union (ms) (any-reads-word? ms w at-head))
      (s-pair (a d) (if at-head
                        (tagcase (unfold a) (s-literal (n) (symbol=? n w)) (else y #f))
                        (reads-word? a w #t)))
      (else y #f))))
(define any-reads-word? (->* (stys symbol bool) bool)
  (lambda (ms w at-head)
    (and (not (null? ms))
         (or (reads-word? (car ms) w at-head) (any-reads-word? (cdr ms) w at-head)))))
;; Whether a trailmark fits as a binder or an expression: in a use or a
;; template, but not where a union's members are told apart.
(define strict-marks (ref bool rs) (new #f))
(define mark-lenient? (->* (int) bool)
  (lambda (mode) (and (or (= mode 1) (= mode 2)) (not (get strict-marks)))))
;; The names bound around the use being aligned and matched (`macros.rs`'s
;; `Withs::use_bound`); whether `s`, a name the program wrote, is one.
(define use-bound (ref names rs) (new nil))
(define shadowed? (->* (syn) bool)
  (lambda (s)
    (and (syn-symbol? s) (= (syn-expansion s) 0) (< (syn-start s) 1125899906842624)
         (name-in? (syn-symbol s) (get use-bound)))))
(define shadow-said? (->* (sty) bool)
  (lambda (u)
    (tagcase u
      (s-union (ms) #t) (s-mark (n i) #t) (s-literal (n) #t) (s-expr () #t) (s-bvar () #t)
      (s-id () #t) (else y #f))))
;; Whether `n` is a standard name a file built in gives (`check.rs`'s
;; `MODULE_BINDINGS`, `TODO.md` §341, 3).
(define module-bound? (->* (symbol) bool)
  (lambda (n)
    (case n
      ((send receive self icell-get icell-put! mapping-update! session-commit!) #t)
      (else #f))))
;; The standard names files built in give written in `s`, outside a quoted
;; datum, onto `out` (`macros.rs`'s `bound_standards_written`).
(define standards-in (->* (syn names) names)
  (lambda (s out)
    (tagcase s
      (lst (items d a b x) (if (quoting? items) out (standards-each items out)))
      (dotted (items t d a b x)
        (if (quoting? items) out (standards-in t (standards-each items out))))
      (atom (d a b x)
        (if (and (syn-symbol? s) (module-bound? (syn-symbol s))) (cons (syn-symbol s) out) out))
      (else y out))))
(define standards-each (->* (syns-a names) names)
  (lambda (xs out) (if (null? xs) out (standards-each (cdr xs) (standards-in (car xs) out)))))
(define quoting? (->* (syns-a) bool)
  (lambda (items)
    (and (not (null? items)) (syn-symbol? (car items)) (string=? (syn-name (car items)) "quote"))))
;; Whether `s` has a `with` whose body a kernel's word heads a list in
;; (`inside`: in such a body), outside a quoted datum (`macros.rs`'s
;; `with_kernel_heads`, `TODO.md` §341, 4).
(define with-kernel-heads? (->* (syn bool) bool)
  (lambda (s inside)
    (tagcase s
      (lst (items d a b x) (heads-in? items inside))
      (dotted (items t d a b x) (or (heads-in? items inside) (with-kernel-heads? t inside)))
      (else y #f))))
(define heads-in? (->* (syns-a bool) bool)
  (lambda (items inside)
    (and (not (null? items)) (not (quoting? items))
         (or (and inside (syn-symbol? (car items)) (reserved-sym? (syn-symbol (car items))))
             (with-heads-each?
              items inside (and (syn-symbol? (car items)) (string=? (syn-name (car items)) "with"))
              0)))))
(define with-heads-each? (->* (syns-a bool bool int) bool)
  (lambda (xs inside with k)
    (and (not (null? xs))
         (or (with-kernel-heads? (car xs) (or inside (and with (>= k 2))))
             (with-heads-each? (cdr xs) inside with (+ k 1))))))
