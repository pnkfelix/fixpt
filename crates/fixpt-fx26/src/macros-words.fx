;;; Typed hygienic macros, in FX-26: the names a program's walk reads a
;;; list by, `#%fx::w` the kernel's `w` (`TODO.md` §341, 2; `macros.rs`'s
;;; `kernel_path`, `clause_word`, `Aligner::reads_word`). Part of the
;;; expander: loaded by `macros-nodes.fx`, which gives it on.

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
(define types-module ((proj (load-module "fx26:macros-types.fx") rs re rm rc rp)))
(define parser-module (with types-module parser-module))
(define reader-types (with parser-module reader-types))
(import reader-types lst dotted atom vec (type syn))
(import parser-module syn-symbol? syn-symbol syn-name syn-start syn-end syn-expansion len nth
        syn-datums syn->datum mk-symbol mk-list (type syns-a names))
(import types-module split unfold reserved-sym? name-in? s-union s-pair s-literal s-mark s-expr
        s-bvar s-id addr=? kernel-sigs kernel-definitions scope-sigs scope-definitions syn-nil?
        (type sty stys addr fails named))

;; `w` of `#%fx::w`, `w` a kernel's word (`macros.rs`'s `kernel_path`);
;; else `n`.
(define fx-word (->* (string) string)
  (lambda (n)
    (let ((k (string-length n)))
      (if (and (> k 6) (string=? (substring n 0 6) "#%fx::")
               (reserved-sym? (§string->symbol (substring n 6 k))))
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
;; while a program's top-level form is read. And its macros, each with the
;; name the expander has it by (`TODO.md` §341, 5, C); and its descriptions',
;; and the kinds of those whose kinds are known (`macros-tree.fx`'s
;; `binder-kind`), each a definition of no body (`desc-alias-item`).
(define-type given
  (listof (tupleof int int names (listof (tupleof symbol symbol) acyclic) names syns-a) acyclic))
(define given-places (ref given rs) (new nil))
(define given-on (ref bool rs) (new #f))
;; The name the expander has the macro `n` by that the module whose
;; expression is `m` gives, in a list of one; none if it gives none.
(define gives-macro-at (->* (syn symbol) names)
  (lambda (m n) (gives-macro-in (syn-start m) (syn-end m) n (get given-places))))
(define gives-macro-in (->* (int int symbol given) names)
  (lambda (s e n gs)
    (cond ((null? gs) nil)
          ((and (= s (extract (car gs) 1)) (= e (extract (car gs) 2)))
           (macro-by n (extract (car gs) 4)))
          (else (gives-macro-in s e n (cdr gs))))))
(define macro-by (->* (symbol (listof (tupleof symbol symbol) acyclic)) names)
  (lambda (n ms)
    (cond ((null? ms) nil)
          ((symbol=? n (extract (car ms) 1)) (list (extract (car ms) 2)))
          (else (macro-by n (cdr ms))))))
;; Each macro a module of `gs` gives, with the name the expander has it by.
(define given-macros (->* (given) (listof (tupleof symbol symbol) acyclic))
  (lambda (gs) (if (null? gs) nil (append (extract (car gs) 4) (given-macros (cdr gs))))))
;; Whether a module the form read now opens may give `n` as a macro: a
;; list it heads is read by its scope (`macros.rs`'s `Known::macro_names`).
(define given-macro-name? (->* (symbol) bool)
  (lambda (n)
    (or (name-in? n (get module-macro-names)) (not (null? (macro-by n (get given-around))))
        (given-macro-each? n (get given-places)))))
(define given-macro-each? (->* (symbol given) bool)
  (lambda (n gs)
    (and (not (null? gs))
         (or (not (null? (macro-by n (extract (car gs) 4)))) (given-macro-each? n (cdr gs))))))
;; The lists a name heads that a module opened around them gives as a
;; macro, nothing nearer binding it, by their paths, each with the name the
;; expander has it by (`macros.rs`'s `Scoped::given_uses`); and the macros
;; modules opened around the use being expanded give (`Withs::given_around`).
(define scoped-given (ref (listof (tupleof addr symbol) acyclic) rs) (new nil))
(define given-path (->* (addr (listof (tupleof addr symbol) acyclic)) names)
  (lambda (p gs)
    (cond ((null? gs) nil)
          ((addr=? p (extract (car gs) 1)) (list (extract (car gs) 2)))
          (else (given-path p (cdr gs))))))
(define given-around (ref (listof (tupleof symbol symbol) acyclic) rs) (new nil))
;; What modules opened around the use being aligned and matched give (`macros.rs`'s
;; `Withs::use_given`); `s`'s name there, the name the expander has the one a module gives where
;; the program wrote it, a trailmark's too.
(define use-given (ref (listof (tupleof symbol symbol) acyclic) rs) (new nil))
(define use-named (->* (syn) symbol)
  (lambda (s)
    (let ((by (if (and (= (syn-expansion s) 0) (< (syn-start s) 1125899906842624))
                  (macro-by (syn-symbol s) (get use-given))
                  nil)))
      (if (null? by) (syn-symbol s) (car by)))))
;; While a top-level `module`'s macros are defined, the name each is had by where the one defined
;; now is used, which a template's use of it names (`macros.rs`'s `Withs::module_internal`); and
;; the names top-level modules' macros are by, a list one heads read by its scope
;; (`Known::macro_names`, as `module_syntax_defined` adds to it).
(define module-internal (ref (listof (tupleof symbol symbol) acyclic) rs) (new nil))
(define module-macro-names (ref names rs) (new nil))
;; A module opened, by a `with`, an `extend` or an `include`, which gives a macro (`hygiene.rs`'s
;; `Opened`): the place of its expression, and its names outermost first if it is a path, `m`,
;; `a::b` or `(with a b)`, else none; none opened, of place -1.
(define-type opened (tupleof int int names))
(define opened-none (->* () opened) (lambda () (tuple -1 -1 (the names nil))))
(define opened-of (->* (syn) opened)
  (lambda (s) (tuple (syn-start s) (syn-end s) (path-names s))))
(define path-names (->* (syn) names)
  (lambda (s)
    (tagcase s
      (lst (items d a b x)
        (if (and (= (len items) 3) (syn-symbol? (car items))
                 (symbol=? (syn-symbol (car items)) 'with) (syn-symbol? (nth items 2)))
            (let ((p (path-names (nth items 1))))
              (if (null? p) nil (append p (list (syn-symbol (nth items 2))))))
            nil))
      (else y (if (syn-symbol? s) (list (syn-symbol s)) (the names nil))))))
(define-type openeds (listof (tupleof symbol opened) acyclic))
(define opened-by (->* (symbol openeds) (listof opened acyclic))
  (lambda (n os)
    (cond ((null? os) nil)
          ((symbol=? n (extract (car os) 1)) (list (extract (car os) 2)))
          (else (opened-by n (cdr os))))))
;; Of the macros `given-around` holds, each a module opened gives, with the module's expression
;; there (`Withs::opened_around`); the uses of modules' macros the expansion is inside, by the
;; paths they came by, innermost first, each its module's tag (`Withs::openings`).
(define opened-around (ref openeds rs) (new nil))
(define openings (ref openeds rs) (new nil))
(define opening-pushed! (->* (names (listof opened acyclic)) unit)
  (lambda (tag op)
    (if (or (null? tag) (null? op))
        #u
        (set openings (cons (tuple (car tag) (car op)) (get openings))))))
;; Each `module` of the form read now that is no top-level `define`'s, by the place of its form,
;; its macros by the names its items have them by (`Withs::module_scopes`); each module's macro's
;; name as its items have it, with the name what opens the module has it by, `-` a hidden one's
;; (`Withs::module_outside`).
(define module-scopes (ref (listof (tupleof int int (listof (tupleof symbol symbol) acyclic))
                                   acyclic)
                           rs)
  (new nil))
(define module-outside (ref (listof (tupleof symbol symbol) acyclic) rs) (new nil))
;; A `module`'s macro's name as its items have it, `§syntax:T.in:x`, made the name what opens the
;; module has it by, `§syntax:T:x`, as the shapes read it (`Withs::module_outside`); else itself.
(define outside-of (->* (symbol) symbol)
  (lambda (i)
    (let* ((n (§symbol->string i))
           (k (if (and (> (string-length n) 9) (string=? (substring n 0 9) "§syntax:m"))
                  (string-search n ":" 9)
                  -1)))
      (if (and (> k 12) (string=? (substring n (- k 3) k) ".in"))
          (§string->symbol (string-append (substring n 0 (- k 3))
                                         (substring n k (string-length n))))
          i))))
;; A `module`'s macro's used where its module is opened (`hygiene.rs`'s `DefEnv::Module`'s rest):
;; the names bound around the module, values' and descriptions', which it may not name there;
;; whether a module opened around it may give any; the path its use came by (in its items, kind 5,
;; the module's place); its frame's name, `-` if none, and the values it holds (C's rest, step 3);
;; the descriptions the module shows, `(select P t)`, and those its frame holds, by their aliases.
(define-type def-more (tupleof names names bool opened symbol names names names))
(define def-more-none (->* () def-more)
  (lambda () (tuple (the names nil) (the names nil) #f (opened-none) '- (the names nil)
                    (the names nil) (the names nil))))
;; The type of `macros-nodes.fx`'s `def-env`, which a tuple's type is.
(define-type def-env-w
  (tupleof int symbol names (listof (tupleof symbol symbol) acyclic) symbol names names def-more))
;; `h`, of a `module`'s macro used where its module is opened (kind 4, its tag its fifth), the
;; path its use came by filled in: the innermost of `openings` of its tag (`expansion_begun`).
(define opened-filled (->* (def-env-w) def-env-w)
  (lambda (h)
    (if (not (= (extract h 1) 4))
        h
        (let ((m (extract h 8)) (o (opened-by (extract h 5) (get openings))))
          (tuple 4 (extract h 2) (extract h 3) (extract h 4) (extract h 5) (extract h 6)
                 (extract h 7)
                 (tuple (extract m 1) (extract m 2) (extract m 3)
                        (if (null? o) (opened-none) (car o)) (extract m 5) (extract m 6)
                        (extract m 7) (extract m 8)))))))
;; The scopes of `module-scopes` around `s`, a list the program wrote, innermost first.
(define scopes-around (->* (syn) (listof (tupleof int int (listof (tupleof symbol symbol) acyclic))
                                         acyclic))
  (lambda (s)
    (if (and (= (syn-expansion s) 0) (< (syn-start s) 1125899906842624))
        (scopes-sorted (scopes-in (syn-start s) (syn-end s) (get module-scopes)) nil)
        nil)))
(define scopes-in (->* (int int (listof (tupleof int int (listof (tupleof symbol symbol) acyclic))
                                        acyclic))
                       (listof (tupleof int int (listof (tupleof symbol symbol) acyclic)) acyclic))
  (lambda (a b qs)
    (cond ((null? qs) nil)
          ((let ((q (car qs)))
             (and (<= (extract q 1) a) (<= b (extract q 2))
                  (not (and (= a (extract q 1)) (= b (extract q 2))))))
           (cons (car qs) (scopes-in a b (cdr qs))))
          (else (scopes-in a b (cdr qs))))))
;; `qs`, the innermost (the latest start) first.
(define scopes-sorted
  (->* ((listof (tupleof int int (listof (tupleof symbol symbol) acyclic)) acyclic)
        (listof (tupleof int int (listof (tupleof symbol symbol) acyclic)) acyclic))
       (listof (tupleof int int (listof (tupleof symbol symbol) acyclic)) acyclic))
  (lambda (qs out)
    (if (null? qs) out (scopes-sorted (cdr qs) (scope-placed (car qs) out)))))
(define scope-placed
  (->* ((tupleof int int (listof (tupleof symbol symbol) acyclic))
        (listof (tupleof int int (listof (tupleof symbol symbol) acyclic)) acyclic))
       (listof (tupleof int int (listof (tupleof symbol symbol) acyclic)) acyclic))
  (lambda (q out)
    (if (or (null? out) (> (extract q 1) (extract (car out) 1)))
        (cons q out)
        (cons (car out) (scope-placed q (cdr out))))))
;; `s`, an expansion `made` of a file's macro made, each list whose head its
;; template wrote, a kernel's form's word a macro is named here (`named`),
;; headed `#%fx::w`: that form, whatever binds the word where `s` is
;; (`macros.rs`'s `kernel_heads_fixed`).
(define kernel-heads-fixed (->* (fails syn int names) syn)
  (lambda (fail s made named)
    (tagcase s
      (lst (items d a b x)
        ;; `()`, a list of no items, as a template may write it: nothing to fix.
        (if (or (null? items)
                (and (syn-symbol? (car items))
                     (or (symbol=? (syn-symbol (car items)) 'quote)
                         (symbol=? (syn-symbol (car items)) 'quasiquote))))
            s
            (let ((xs (heads-fixed-each fail items made named)))
              (lst (if (and (kernel-head? fail (car xs) made)
                            (name-in? (syn-symbol (car xs)) named))
                       (cons (atom (§string->symbol (string-append "#%fx::" (syn-name (car xs))))
                                   (syn-start (car xs)) (syn-end (car xs)) made)
                             (cdr xs))
                       xs)
                   (syn-datums xs) a b x))))
      (else y s))))
(define heads-fixed-each (->* (fails syns-a int names) syns-a)
  (lambda (fail xs made named)
    (if (null? xs) nil (cons (kernel-heads-fixed fail (car xs) made named)
                             (heads-fixed-each fail (cdr xs) made named)))))
(define kernel-head? (->* (fails syn int) bool)
  (lambda (fail h made)
    (and (syn-symbol? h) (= (syn-expansion h) made) (reserved-sym? (syn-symbol h))
         (or (named-has? (syn-symbol h) (kernel-sigs fail))
             (named-has? (syn-symbol h) (kernel-definitions fail))
             (named-has? (syn-symbol h) (scope-sigs fail))
             (named-has? (syn-symbol h) (scope-definitions fail))))))
(define named-has? (->* (symbol named) bool)
  (lambda (n ts)
    (and (not (null? ts)) (or (symbol=? n (extract (car ts) 1)) (named-has? n (cdr ts))))))
;; Whether the shape of the module whose expression is `m` is known (`given-places` has it).
(define known-at? (->* (syn) bool)
  (lambda (m) (not (null? (given-of m)))))
;; What the module whose expression is `m` gives, its shape known, in a list of one; else none.
(define given-of (->* (syn) given)
  (lambda (m) (given-of-in (syn-start m) (syn-end m) (get given-places))))
(define given-of-in (->* (int int given) given)
  (lambda (s e gs)
    (cond ((null? gs) nil)
          ((and (= s (extract (car gs) 1)) (= e (extract (car gs) 2))) (list (car gs)))
          (else (given-of-in s e (cdr gs))))))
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
(define given-paths (->* ((listof (tupleof addr names) acyclic)) (listof addr acyclic))
  (lambda (gs) (if (null? gs) nil (cons (extract (car gs) 1) (given-paths (cdr gs))))))
(define given-toggled
  (->* ((listof (tupleof addr names) acyclic) (listof addr acyclic)
        (listof (tupleof addr symbol) acyclic))
       (listof (tupleof addr symbol) acyclic))
  (lambda (gs all now)
    (cond ((null? gs) now)
          ((around-any? (extract (car gs) 1) all) (given-toggled (cdr gs) all now))
          (else
           (let ((kept (given-without (extract (car gs) 1) now)) (g (extract (car gs) 2)))
             (given-toggled (cdr gs) all
                            (if (null? g)
                                kept
                                (cons (tuple (extract (car gs) 1) (car g)) kept))))))))
(define given-without (->* (addr (listof (tupleof addr symbol) acyclic))
                           (listof (tupleof addr symbol) acyclic))
  (lambda (p gs)
    (cond ((null? gs) nil)
          ((addr=? p (extract (car gs) 1)) (cdr gs))
          (else (cons (car gs) (given-without p (cdr gs)))))))
(define around-any? (->* (addr (listof addr acyclic)) bool)
  (lambda (p qs) (and (not (null? qs)) (or (addr-around? (car qs) p) (around-any? p (cdr qs))))))
;; Whether the list at path `q` is around another at `p`: a program walk's
;; paths are kept innermost step first, so `q` ends `p`.
(define addr-around? (->* (addr addr) bool)
  (lambda (q p)
    (let ((d (- (addr-len p) (addr-len q)))) (and (> d 0) (addr=? q (addr-drop p d))))))
(define addr-len (->* (addr) int) (lambda (p) (if (null? p) 0 (+ 1 (addr-len (cdr p))))))
(define addr-drop (->* (addr int) addr)
  (lambda (p k) (if (= k 0) p (addr-drop (cdr p) (- k 1)))))
(define addr-without (->* (addr (listof addr acyclic)) (listof addr acyclic))
  (lambda (p ps)
    (cond ((null? ps) nil)
          ((addr=? p (car ps)) (cdr ps))
          (else (cons (car ps) (addr-without p (cdr ps)))))))
;; Each name a module the form opens gives as a macro, onto `out`.
(define all-given-macros (->* (given names) names)
  (lambda (gs out)
    (if (null? gs) out (all-given-macros (cdr gs) (macro-names-onto (extract (car gs) 4) out)))))
(define macro-names-onto (->* ((listof (tupleof symbol symbol) acyclic) names) names)
  (lambda (ms out)
    (cond ((null? ms) out)
          ((name-in? (extract (car ms) 1) out) (macro-names-onto (cdr ms) out))
          (else (macro-names-onto (cdr ms) (cons (extract (car ms) 1) out))))))
;; Those of `ns` no macro of `g` is named.
(define names-ungiven (->* (names (listof (tupleof symbol symbol) acyclic)) names)
  (lambda (ns g)
    (cond ((null? ns) nil)
          ((null? (macro-by (car ns) g)) (cons (car ns) (names-ungiven (cdr ns) g)))
          (else (names-ungiven (cdr ns) g)))))
(define at-places (->* (syns-a int int) syns-a)
  (lambda (xs a b) (if (null? xs) nil (cons (at-place (car xs) a b 0) (at-places (cdr xs) a b)))))
;; `s` at `a`..`b`, of expansion `x`.
(define at-place (->* (syn int int int) syn)
  (lambda (s a b x)
    (tagcase s
      (atom (d c e y) (atom d a b x))
      (lst (items d c e y) (lst items d a b x))
      (dotted (items tail d c e y) (dotted items tail d a b x))
      (vec (items d c e y) (vec items d a b x)))))
;; `s`, a list, with items `xs` and, if it is dotted, tail `t`.
(define rebuilt (->* (syn syns-a syns-a) syn)
  (lambda (s xs t)
    (list-at (syn-start s) (syn-end s) (syn-expansion s) xs t)))
;; Items `xs` and a tail (none, or one), as one list at `a`..`b` of
;; expansion `x`: a tail that is a list joined to it, an empty one dropped.
(define list-at (->* (int int int syns-a syns-a) syn)
  (lambda (a b x xs t)
    (cond
      ;; `()`, as the reader reads it: a list of none.
      ((and (null? t) (null? xs)) (lst nil '() a b x))
      ((null? t) (lst xs (syn-datums xs) a b x))
      ((syn-nil? (car t)) (list-at a b x xs nil))
      (else
       (tagcase (car t)
         (lst (more d c e y) (list-at a b x (append xs more) nil))
         (dotted (more tail d c e y) (list-at a b x (append xs more) (list tail)))
         (else z
           (if (null? xs)
               (car t)
               (dotted xs (car t) (datum-dotted (syn-datums xs) (syn->datum (car t)))
                       a b x))))))))
(define-type ixs (listof int acyclic))
;; What is found at a place: a use of a macro, with the macros' names bound
;; around it; or a path, naming a description if `#t`, else a value (`macros.rs`'s `Part`).
;; A use's: and the name the expander has the macro by, a module's (in a
;; list of one), and the macros modules opened around it give.
;; And, of those a module opened gives, the module's expression there (`opened-around`).
(define-datatype part (pt-use names names (listof (tupleof symbol symbol) acyclic) openeds)
  (pt-path bool) (pt-app))
(define-type uses (listof (tupleof ixs part) acyclic))
;; Whether `n` is a path, `a::b::c`: a program's, not a name of the expander's own (`%…`, `§…`).
(define path-named? (->* (string) bool)
  (lambda (n)
    (and (> (string-length n) 0)
         (not (char=? (string-ref n 0) #\§))
         (>= (string-search n "::" 0) 0))))
;; The part found here, of uses `us` from here: in a list of one.
(define part-here (->* (uses) (listof part acyclic))
  (lambda (us)
    (if (and (not (null? us)) (null? (extract (car us) 1)))
        (list (extract (car us) 2))
        nil)))
;; Path `p`, a program walk's (innermost step first), as the indices of the
;; items it goes through, list by list, outermost first; a list's tail
;; after `k` items, `-1 - k`.
(define index-path (->* (addr) ixs) (lambda (p) (indices (reverse p) 0)))
(define indices (->* (addr int) ixs)
  (lambda (steps k)
    (cond ((null? steps) (if (= k 0) nil (list (- -1 k))))
          ((car steps) (cons k (indices (cdr steps) 0)))
          (else (indices (cdr steps) (+ k 1))))))
;; Uses `us` in the order they are written, by their index paths.
(define uses-sorted (->* (uses) uses)
  (lambda (us)
    (if (or (null? us) (null? (cdr us)))
        us
        (let ((h (halves us nil nil)))
          (uses-merged (uses-sorted (extract h 1)) (uses-sorted (extract h 2)))))))
(define halves (->* (uses uses uses) (tupleof uses uses))
  (lambda (us a b) (if (null? us) (tuple a b) (halves (cdr us) b (cons (car us) a)))))
(define uses-merged (->* (uses uses) uses)
  (lambda (a b)
    (cond ((null? a) b)
          ((null? b) a)
          ((ixs<? (extract (car b) 1) (extract (car a) 1)) (cons (car b) (uses-merged a (cdr b))))
          (else (cons (car a) (uses-merged (cdr a) b))))))
(define ixs<? (->* (ixs ixs) bool)
  (lambda (p q)
    (cond ((null? q) #f)
          ((null? p) #t)
          ((= (car p) (car q)) (ixs<? (cdr p) (cdr q)))
          (else (< (ix-order (car p)) (ix-order (car q)))))))
;; An index's place among a list's parts: its items in order, then its tail.
(define ix-order (->* (int) int) (lambda (i) (if (< i 0) (+ (* 2 (- -1 i)) 1) (* 2 i))))
;; Of uses `us`, in order, those in the item of index `k` (or the tail, a
;; negative one) first, each by its path from it; and those after them.
(define uses-in (->* (int uses) uses)
  (lambda (k us)
    (if (uses-at? k us)
        (cons (tuple (cdr (extract (car us) 1)) (extract (car us) 2)) (uses-in k (cdr us)))
        nil)))
(define uses-past (->* (int uses) uses)
  (lambda (k us) (if (uses-at? k us) (uses-past k (cdr us)) us)))
(define uses-at? (->* (int uses) bool)
  (lambda (k us)
    (and (not (null? us)) (not (null? (extract (car us) 1))) (= (car (extract (car us) 1)) k))))
;; Of `ns`, the kernel's words.
(define reserved-only (->* (names) names)
  (lambda (ns)
    (cond ((null? ns) nil)
          ((or (reserved-sym? (car ns)) (module-bound? (car ns)))
           (cons (car ns) (reserved-only (cdr ns))))
          (else (reserved-only (cdr ns))))))
;; Of `ns`, those `of` has.
(define names-among (->* (names names) names)
  (lambda (ns of)
    (cond ((null? ns) nil)
          ((name-in? (car ns) of) (cons (car ns) (names-among (cdr ns) of)))
          (else (names-among (cdr ns) of)))))
;; The names top-level form `x` defines, values, as written: a `define`'s,
;; a `define*`'s, a syscall's, a `define-rec`'s (`defined_names_syn`).
(define syn-defined-names (->* (syn) names)
  (lambda (x)
    (let* ((items (tagcase x (lst (xs d a b y) xs) (else y nil)))
           (h (if (and (not (null? items)) (syn-symbol? (car items)))
                  (fx-word (syn-name (car items)))
                  "")))
      (cond ((or (string=? h "define") (string=? h "define*") (string=? h "define-syscall")
                 (string=? h "define-optional-syscall"))
             (if (and (not (null? (cdr items))) (syn-symbol? (car (cdr items))))
                 (list (syn-symbol (car (cdr items))))
                 nil))
            ((string=? h "define-rec") (syn-rec-names (cdr items)))
            (else nil)))))
(define syn-rec-names (->* (syns-a) names)
  (lambda (bs)
    (if (null? bs)
        nil
        (let ((b (tagcase (car bs) (lst (xs d a c y) xs) (else y nil))))
          (if (and (not (null? b)) (syn-symbol? (car b)))
              (cons (syn-symbol (car b)) (syn-rec-names (cdr bs)))
              (syn-rec-names (cdr bs)))))))
(define reserved-onto (->* (names names names) names)
  (lambda (ns seen out)
    (cond ((null? ns) out)
          ((and (reserved-sym? (car ns)) (name-in? (car ns) seen) (not (name-in? (car ns) out)))
           (reserved-onto (cdr ns) seen (cons (car ns) out)))
          (else (reserved-onto (cdr ns) seen out)))))

;;; ------------------------------------------------------------ the descriptions a frame aliases

;; `s`'s items if a list; and its head's name, "" if none.
(define listed (->* (syn) syns-a) (lambda (s) (tagcase s (lst (items d a b x) items) (else y nil))))
(define head-word (->* (syn) string)
  (lambda (s)
    (let ((items (listed s)))
      (if (and (not (null? items)) (syn-symbol? (car items))) (syn-name (car items)) ""))))
;; Of definitions `defs`, the one of `x`, in a list of one.
(define def-of (->* (symbol syns-a) syns-a)
  (lambda (x defs)
    (cond ((null? defs) nil)
          ((symbol=? x (def-name (car defs))) (list (car defs)))
          (else (def-of x (cdr defs))))))
;; What definition `d` defines: a description definition's, or a `plambda`'s parameter's.
(define def-name (->* (syn) symbol)
  (lambda (d)
    (let ((l (listed d)))
      (cond ((null? l) '||)
            ((desc-def? d)
             (let ((t (if (null? (cdr l)) (car l) (nth l 1))))
               (cond ((syn-symbol? t) (syn-symbol t))
                     ((and (not (null? (listed t))) (syn-symbol? (car (listed t))))
                      (syn-symbol (car (listed t))))
                     (else '||))))
            ((syn-symbol? (car l)) (syn-symbol (car l)))
            (else '||)))))
(define desc-def? (->* (syn) bool)
  (lambda (d)
    (let ((h (fx-word (head-word d))))
      (or (string=? h "define-type") (string=? h "define-generative")
          (string=? h "define-datatype") (string=? h "define-datatypes")
          (string=? h "define-effect")))))
;; The item that aliases in a frame what `d` defines, at `a`..`b`, in a list of one if its kind is
;; one a module holds (`macros.rs`'s `desc_alias_item`): `(define-type %ft:t t)`, of a type;
;; `(define-effect %ft:e e)`, of an effect; `(define-type (%ft:f (p k) …) (f p …))`, of a
;; function of descriptions. `d` a description definition, or a `plambda`'s parameter `(t type)`.
(define desc-alias-item (->* (syn int int) syns-a)
  (lambda (d a b)
    (let* ((l (listed d)) (param (not (desc-def? d)))
           (kind (cond ((not param)
                        (if (string=? (fx-word (head-word d)) "define-effect") "effect" "type"))
                       ((and (= (len l) 2) (syn-symbol? (nth l 1))) (syn-name (nth l 1)))
                       (else "")))
           (target (if (or param (< (len l) 2)) (car l) (nth l 1)))
           (params (cond (param nil)
                         ((syn-symbol? target) (dlambda-params l))
                         (else (cdr (listed target)))))
           (n (cond ((syn-symbol? target) (syn-name target))
                    ((and (not (null? (listed target))) (syn-symbol? (car (listed target))))
                     (syn-name (car (listed target))))
                    (else "")))
           (w (lambda ((x string)) (mk-symbol x a b)))
           (define (w (if (string=? kind "effect") "#%fx::define-effect" "#%fx::define-type")))
           (alias (w (string-append "§ft:" n))))
      (cond ((or (string=? n "") (not (or (string=? kind "type") (string=? kind "effect")))) nil)
            ((null? params) (list (mk-list (list define alias (w n)) a b)))
            ((not (params-named? params)) nil)
            (else (list (mk-list (list define (mk-list (cons alias params) a b)
                                       (mk-list (cons (w n) (param-names params a b)) a b))
                                 a b)))))))
;; A definition's, `l`'s, `dlambda`'s parameters: `(define-type t (dlambda ((p k) …) …))`'s.
(define dlambda-params (->* (syns-a) syns-a)
  (lambda (l)
    (if (and (>= (len l) 3) (string=? (fx-word (head-word (nth l 2))) "dlambda")
             (>= (len (listed (nth l 2))) 2))
        (listed (nth (listed (nth l 2)) 1))
        nil)))
(define params-named? (->* (syns-a) bool)
  (lambda (ps)
    (or (null? ps)
        (and (not (null? (listed (car ps)))) (syn-symbol? (car (listed (car ps))))
             (params-named? (cdr ps))))))
(define param-names (->* (syns-a int int) syns-a)
  (lambda (ps a b)
    (if (null? ps)
        nil
        (cons (mk-symbol (syn-name (car (listed (car ps)))) a b) (param-names (cdr ps) a b)))))
;; The definition in `s` of the description binder `n` at `a`: a description definition whose
;; name it is, or a `plambda`'s parameter `(n type)` or `(n effect)`; in a list of one.
(define desc-def-at (->* (syn int symbol) syns-a)
  (lambda (s a n)
    (tagcase s
      (lst (items d x0 x1 x) (desc-def-in s items a n))
      (dotted (items t d x0 x1 x)
        (let ((r (desc-def-in s items a n))) (if (null? r) (desc-def-at t a n) r)))
      (else y nil))))
(define desc-def-in (->* (syn syns-a int symbol) syns-a)
  (lambda (s items a n)
    (cond ((quoting? items) nil)
          ;; A group's member's: as that datatype's own definition.
          ((string=? (fx-word (head-word s)) "define-datatypes")
           (group-def-at s (cdr items) a n))
          ((and (desc-def? s) (>= (len items) 2) (binder-at? (nth items 1) a n)) (list s))
          ((and (string=? (fx-word (head-word s)) "plambda") (>= (len items) 2)
                (not (null? (param-at (listed (nth items 1)) a n))))
           (param-at (listed (nth items 1)) a n))
          (else (desc-def-each items a n)))))
(define group-def-at (->* (syn syns-a int symbol) syns-a)
  (lambda (s ms a n)
    (cond ((null? ms) nil)
          ((and (not (null? (listed (car ms)))) (binder-at? (car (listed (car ms))) a n))
           (list (member-alone s (car ms))))
          (else (group-def-at s (cdr ms) a n)))))
(define member-alone (->* (syn syn) syn)
  (lambda (group m)
    (mk-list (cons (car (listed group)) (listed m)) (syn-start group) (syn-end group))))
(define desc-def-each (->* (syns-a int symbol) syns-a)
  (lambda (xs a n)
    (if (null? xs)
        nil
        (let ((r (desc-def-at (car xs) a n))) (if (null? r) (desc-def-each (cdr xs) a n) r)))))
(define binder-at? (->* (syn int symbol) bool)
  (lambda (x a n)
    (if (syn-symbol? x)
        (and (= (syn-start x) a) (symbol=? (syn-symbol x) n))
        (and (not (null? (listed x))) (syn-symbol? (car (listed x)))
             (binder-at? (car (listed x)) a n)))))
(define param-at (->* (syns-a int symbol) syns-a)
  (lambda (ps a n)
    (cond ((null? ps) nil)
          ((let ((p (listed (car ps))))
             (and (= (len p) 2) (binder-at? (car p) a n) (syn-symbol? (nth p 1))
                  (or (string=? (syn-name (nth p 1)) "type")
                      (string=? (syn-name (nth p 1)) "effect"))))
           (list (car ps)))
          (else (param-at (cdr ps) a n)))))
