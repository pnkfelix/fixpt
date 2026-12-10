;;; Typed hygienic macros, in FX-26: the names a program's walk reads a
;;; list by, `#%fx::w` the kernel's `w` (`TODO.md` §341, 2; `macros.rs`'s
;;; `kernel_path`, `clause_word`, `Aligner::reads_word`). Part of the
;;; expander: loaded by `macros-nodes.fx`, which gives it on.

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
(define types-module ((proj (load-module "fx26:macros-types.fx") rs re rm rc rp)))
(define parser-module (with types-module parser-module))
(define reader-types (with parser-module reader-types))
(import reader-types lst dotted atom (type syn))
(import parser-module syn-symbol? syn-symbol syn-name syn-start syn-end syn-expansion len nth
        (type syns-a names))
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
;; Whether member `m` writes word `w`, bound to trailmark `wm` (0 if none),
;; where `clause-word` finds it.
(define reads-word? (->* (sty symbol int bool) bool)
  (lambda (m w wm at-head)
    (tagcase (unfold m)
      (s-union (ms) (any-reads-word? ms w wm at-head))
      (s-pair (a d) (if at-head
                        (tagcase (unfold a) (s-literal (n) (lit-named? w wm n)) (else y #f))
                        (reads-word? a w wm #t)))
      (else y #f))))
(define any-reads-word? (->* (stys symbol int bool) bool)
  (lambda (ms w wm at-head)
    (and (not (null? ms))
         (or (reads-word? (car ms) w wm at-head) (any-reads-word? (cdr ms) w wm at-head)))))
;; The standard trailmark a kernel's form reads by its word `x`: `else` 1,
;; `=>` 2; else 0.
(define std-mark (->* (symbol) int)
  (lambda (x) (cond ((symbol=? x 'else) 1) ((symbol=? x '=>) 2) (else 0))))
;; Whether name `n`, bound to trailmark `m` (0 if none), is the word `x` a
;; kernel's form reads (`macros.rs`'s `literal_named`, `TODO.md` §341, 5,
;; B): by its spelling, as the parsers read it; or by its binding where `x`
;; is a standard trailmark, so an alias of `else` is `else`.
(define lit-named? (->* (symbol int symbol) bool)
  (lambda (n m x) (or (symbol=? n x) (and (> m 0) (= m (std-mark x))))))
;; Whether `n`, bound to trailmark `m`, is no kernel's word but an alias of
;; one a form reads, `else`: read by its scope as the word is
;; (`macros.rs`'s `literal_alias`).
(define alias-mark? (->* (symbol int) bool)
  (lambda (n m) (and (> m 0) (< m 3) (not (reserved-sym? n)))))
;; The kernel's form a macro's entry stands for, of its poly binders `poly`
;; and its clauses' count `k`: an alias's, `(define-syntax my-if #%fx::if)`,
;; whose entry has no clauses and the one binder `#%fx::if`; else ""
;; (`macros.rs`'s `Macro::kernel`, `TODO.md` §341, 5, B).
(define alias-word (->* (syns-a int) string)
  (lambda (poly k)
    (if (and (= k 0) (= (len poly) 1) (syn-symbol? (car poly)) (fx-path? (car poly)))
        (fx-word (syn-name (car poly)))
        "")))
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
;; What each module a program's top-level form opens gives, by the place of
;; its expression as the program wrote it: its values' names, where its
;; shape is known (`macros-shapes.fx`'s `modules-given!`; `macros/shapes.rs`'s
;; `Aligner::modules_given`, `TODO.md` §341, 5). A head a module opened
;; around it gives is bound there, as by a binder. On (`given-on`) only
;; while a program's top-level form is read.
(define-type given (listof (tupleof int int names) acyclic))
(define given-places (ref given rs) (new nil))
(define given-on (ref bool rs) (new #f))
;; Whether the module whose expression is `m` gives a value `n`.
(define gives-at? (->* (syn symbol) bool)
  (lambda (m n) (gives-in? (syn-start m) (syn-end m) n (get given-places))))
(define gives-in? (->* (int int symbol given) bool)
  (lambda (s e n gs)
    (cond ((null? gs) #f)
          ((and (= s (extract (car gs) 1)) (= e (extract (car gs) 2)))
           (name-in? n (extract (car gs) 3)))
          (else (gives-in? s e n (cdr gs))))))
;; The kernel's words heading a list in a `with`'s, an `extend`'s or an
;; `include`'s body in `s` (`inside`: in one), outside a quoted datum, onto
;; `out` (`macros.rs`'s `with_kernel_words`).
(define with-kernel-words (->* (syn bool names) names)
  (lambda (s inside out)
    (tagcase s
      (lst (items d a b x) (kernel-words-in items inside out))
      (dotted (items t d a b x) (kernel-words-in items inside (with-kernel-words t inside out)))
      (else y out))))
(define kernel-words-in (->* (syns-a bool names) names)
  (lambda (items inside out)
    (if (or (null? items) (quoting? items))
        out
        (let ((h (car items)))
          (with-words-each
           items inside
           (and (syn-symbol? h)
                (or (string=? (syn-name h) "with") (string=? (syn-name h) "extend")
                    (string=? (syn-name h) "include")))
           0
           (if (and inside (syn-symbol? h) (reserved-sym? (syn-symbol h))
                    (not (name-in? (syn-symbol h) out)))
               (cons (syn-symbol h) out)
               out))))))
(define with-words-each (->* (syns-a bool bool int names) names)
  (lambda (xs inside opens k out)
    (if (null? xs)
        out
        (with-words-each (cdr xs) inside opens (+ k 1)
                         (with-kernel-words (car xs) (or inside (and opens (>= k 2))) out)))))
;; `out`, with the kernel's words heading a list in what a module opens in
;; `s` while what modules give is read (`given-on`): read by their scopes.
(define with-words-on (->* (syn names) names)
  (lambda (s out) (if (get given-on) (with-kernel-words s #f out) out)))
;; Whether `with`, `extend` or `include` is named in `xs`.
(define opener-in? (->* (syns-a) bool)
  (lambda (xs) (and (not (null? xs)) (or (opener? (car xs)) (opener-in? (cdr xs))))))
(define opener? (->* (syn) bool)
  (lambda (s)
    (tagcase s
      (lst (items d a b x) (opener-in? items))
      (dotted (items t d a b x) (or (opener-in? items) (opener? t)))
      (else y (and (syn-symbol? s)
                   (let ((n (syn-name s)))
                     (or (string=? n "with") (string=? n "extend") (string=? n "include"))))))))
;; Whether `h` is the name `with`, `extend` or `include`.
(define opener-sym? (->* (syn) bool)
  (lambda (h)
    (and (syn-symbol? h)
         (let ((n (syn-name h)))
           (or (string=? n "with") (string=? n "extend") (string=? n "include"))))))
;; The names heading a list in `xs`, outside a quoted datum, onto `out`.
(define heads-in (->* (syns-a names) names)
  (lambda (xs out)
    (if (null? xs)
        out
        (heads-in (cdr xs)
                  (tagcase (car xs)
                    (lst (items d a b y)
                      (if (or (null? items) (quoting? items))
                          out
                          (heads-in items (head-named (car items) out))))
                    (dotted (items t d a b y) (heads-in items (head-named (car items) out)))
                    (else y out))))))
(define head-named (->* (syn names) names)
  (lambda (h out) (if (syn-symbol? h) (cons (syn-symbol h) out) out)))
;; How often name `n` is written in `s`; and where a module is opened.
(define written-count (->* (symbol syn) int)
  (lambda (n s)
    (tagcase s
      (lst (items d a b y) (written-each n items 0))
      (dotted (items t d a b y) (written-each n items (written-count n t)))
      (else y (if (and (syn-symbol? s) (symbol=? (syn-symbol s) n)) 1 0)))))
(define written-each (->* (symbol syns-a int) int)
  (lambda (n xs k) (if (null? xs) k (written-each n (cdr xs) (+ k (written-count n (car xs)))))))
(define module-count (->* (symbol syn) int)
  (lambda (n s)
    (tagcase s
      (lst (items d a b y) (module-each n items (module-here n items)))
      (dotted (items t d a b y) (module-each n items (+ (module-here n items) (module-count n t))))
      (else y 0))))
(define module-here (->* (symbol syns-a) int)
  (lambda (n items)
    (if (and (> (len items) 1) (opener-sym? (car items)) (syn-symbol? (nth items 1))
             (symbol=? (syn-symbol (nth items 1)) n))
        1
        0)))
(define module-each (->* (symbol syns-a int) int)
  (lambda (n xs k) (if (null? xs) k (module-each n (cdr xs) (+ k (module-count n (car xs)))))))
;; The names written in `xs`, onto `out`.
(define symbols-in (->* (syns-a names) names)
  (lambda (xs out)
    (if (null? xs)
        out
        (symbols-in (cdr xs)
                    (tagcase (car xs)
                      (lst (items d a b y) (symbols-in items out))
                      (dotted (items t d a b y) (symbols-in items (symbols-in (list t) out)))
                      (else y (if (syn-symbol? (car xs)) (cons (syn-symbol (car xs)) out) out)))))))
