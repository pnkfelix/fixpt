;;; The FX-26 parser, in FX-26: expressions, and `(load-module "file")`
;;; (`docs/research/first-class-modules.md`, M7), as the Rust parser's `parse_load_module` reads it:
;;; the file's forms a module's items, as an inline module's are (`parse-module-items`: its
;;; `define-datatype`s expanded, its `define-generative`s left a module's own); one recursive group,
;;; since a module is an expression and a file's items hold them. After `parser.fx`. FX-26 code
;;; reads no files: the driver reads each file a program's `load-module`s name, with the reader
;;; written in FX-26, before the program is parsed (`loaded-files!`), as a system call would. A
;;; file's positions are its own, each moved past the program's by its base, a multiple of
;;; `load-base`, so that what is said of a place in it can say which file and where.

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
;; The parser's first part at these regions, the reader's types in it, and
;; what this file uses of them.
(define parser-module ((proj (load-module "fx26:parser.fx") rs re rm rc rp)))
(define forms-module ((proj (load-module "fx26:parser-forms.fx") rs re rm rc rp)))
(import forms-module process-form given-form processes module-file module-member module-with?
        input-items item-form? run-item run-count syntax-item
        datum-form fresh-name written-relied relied-word? generative-conversions with-module
        via-rep-wrapped placing-in-exp type-loads? exp-bindable!
        place-of-form placing-place opened-stack opened-binder?)
;; Datatypes, expanded (`parser-datatypes.fx`).
(define datatypes-module ((proj (load-module "fx26:parser-datatypes.fx") rs re rm rc rp)))
(import datatypes-module datatype? expand-datatype datatypes-form? group-items)
(define reader-types (with parser-module reader-types))
(import reader-types atom lst dotted vec (type data syn))
(define syn->datum (with parser-module syn->datum))
(import parser-module parse-tag syn-start syn-end pfail pfail-at syn-symbol? syn-name syn-head
        syn-symbol syn-items len nth drop label keep arity big-literal mod-item-of with-includes
        any-include? hide-forms hide-form? hidden-marks item-in-includes
        import? expand-import e-var e-int e-bool e-str e-char e-float e-sym e-quote e-unit e-lambda
        e-app e-plambda e-proj e-if e-letrec e-let e-begin e-prompt e-letregion e-rlambda e-the
        kw-sum e-convention e-bloblet e-product e-extract e-sum e-tagcase e-module e-with rl-none
        rl-unknown rl-names t-define e-materialize
        t-exp p-ok p-err at-least vlambda-usage stage-usage parse-vparam
        region-form? confirm-length-k bloblet-form? syn-string? syn-string parse-params freeze-pair
        region-kind region-name-error one-let call-tmp standard-ref field-index bloblet-untagged?
        marked-exp marked-usage
        arm-else? arm-names identity-at one-syn param-head? param-desc-item mk-symbol mk-list quoted
        rec-names rec-types rec-inits module-usage loaded loaded-next-at in-loaded loaded-mark
        loaded-error loaded-params loaded-made mk-form dt-labelled without-syntax var-ref kw-head?
        (type syns-a exp top exp-list mod-item mod-items letrec-list let-list arm-list loaded-file
              names)
        (effect parses))
;; A `case`'s data by halving (`parser.fx`).
(import parser-module case-tree-from case-sort-key case-sort case-entries-length case-exps-length
        case-key-at case-take case-drop case-mid shared-keys shared-pending input-key? shared-key?
        load-cycle in-loaded-as loading-keys (type case-entry case-entries))
;; What a `typecase` tests, and how it is refused (`parser-forms.fx`).
(import forms-module typecase-predicate typecase-usage typecase-needs-else typecase-else
        typecase-shapes reify-usage desc-form-types desc-form-arity desc-form-usage)
;;; ------------------------------------------------------------ expressions
;; A `case` datum's kind (`TODO.md` §46): 0 an integer, 1 a character, 2
;; a string, 3 a symbol, 4 a boolean, and -1 none of these.
(define case-kind (->* (syn) int)
  (lambda (s)
    (tagcase s
      (atom (d a b xpn)
        (cond ((or (datum-int? d) (int? d)) 0)
              ((char? d) 1)
              ((string? d) 2)
              ((bool? d) 4)
              ((symbol? d) 3)
              (else -1)))
      (else x -1))))
;; A boolean datum's value, read as a literal or as `#t`.
(define case-bool (->* (datum) bool)
  (lambda (d) (typecase d (bool b b) (else x #f))))
;; Whether two data of kind `k` are the same.
(define case-same? (->* (int syn syn) bool)
  (lambda (k s t)
    (let ((d (syn->datum s)) (e (syn->datum t)))
      (case k ((0) (and (int? d) (int? e) (= d e)))
              ((1) (and (char? d) (char? e) (char=? d e)))
              ((2) (and (string? d) (string? e) (string=? d e)))
              ((3) (and (symbol? d) (symbol? e) (symbol=? d e)))
              (else (bool=? (case-bool d) (case-bool e)))))))
(define case-seen? (->* (int syn syns-a) bool)
  (lambda (k s seen)
    (and (not (null? seen)) (or (case-same? k s (car seen)) (case-seen? k s (cdr seen))))))
;; A clause's data, checked against those before it, `seen`, last first;
;; and `seen` with them.
(define case-datums (->* (syns-a syns-a) syns-a)
  (lambda (data seen)
    (if (null? data)
        seen
        (let* ((d (car data)) (k (case-kind d)))
          (if (= k -1)
              (pfail "a `case` datum is an integer, a character, a string, a symbol or a boolean" d)
              #u)
          (if (and (not (null? seen)) (not (= k (case-kind (car seen)))))
              (pfail (string-append "a `case`'s data are all of one kind: integers, characters, "
                                    "strings, symbols or booleans")
                     d)
              #u)
          (if (case-seen? k d seen) (pfail "a datum appears twice in this `case`" d) #u)
          (case-datums (cdr data) (cons d seen))))))
;; The clauses before a `case`'s `else`, each `((datum …) expression …)`.
(define case-clauses (->* (syns-a syns-a) unit)
  (lambda (clauses seen)
    (if (null? (cdr clauses))
        #u
        (let* ((c (car clauses)) (parts (syn-items c "a case clause")))
          (if (null? parts) (pfail "a case clause is `((datum …) expression …)`" c) #u)
          (let ((data (syn-items (car parts) "a case clause's data, `(datum …)`")))
            (if (null? data) (pfail "a case clause has at least one datum" c) #u)
            (case-clauses (cdr clauses) (case-datums data seen)))))))
;; `(or t rest)`, spanning a clause.
(define case-or (->* (exp exp int int) exp)
  (lambda (t rest ca cb) (e-if t (e-bool #t ca cb 0 0) rest ca cb 0 0)))
;; The kind of the clauses' first datum, -1 if there is none.
(define case-clauses-kind (->* (syns-a) int)
  (lambda (clauses)
    (if (null? (cdr clauses))
        -1
        (case-kind (car (syn-items (car (syn-items (car clauses) "c")) "data"))))))
(define case-data-count (->* (syns-a) int)
  (lambda (clauses)
    (if (null? (cdr clauses))
        0
        (+ (len (syn-items (car (syn-items (car clauses) "c")) "data"))
           (case-data-count (cdr clauses))))))
;; Whether every datum has a sort value: integers only if fixnums.
(define case-all-keyed? (->* (int syns-a) bool)
  (lambda (k clauses)
    (or (not (= k 0)) (null? (cdr clauses))
        (and (case-fixnums? (syn-items (car (syn-items (car clauses) "c")) "data"))
             (case-all-keyed? k (cdr clauses))))))
(define case-fixnums? (->* (syns-a) bool)
  (lambda (ds) (or (null? ds) (and (datum-int? (syn->datum (car ds))) (case-fixnums? (cdr ds))))))
;; A `case`'s `else` clause, if its body is one atom: in a list of one.
(define case-atom-else (->* (syn) syns-a)
  (lambda (c)
    (let ((parts (cdr (syn-items c "a case clause"))))
      (if (and (not (null? parts)) (null? (cdr parts)))
          (tagcase (car parts) (atom (d x y xpn) parts) (else z nil))
          nil))))
;; The entries' tests in turn, each giving its clause (or, `bodies` given,
;; its body); `m` (or `els`) for none.
(define case-leaf (->* (case-entries int exp-list exp int int) exp)
  (lambda (es m bodies els a b)
    (cond ((and (null? es) (null? bodies)) (e-int m a b 0 0))
          ((null? es) els)
          (else
           (let ((then (if (null? bodies)
                           (e-int (extract (car es) 3) a b 0 0)
                           (case-body-at bodies (extract (car es) 3)))))
             (e-if (extract (car es) 1) then (case-leaf (cdr es) m bodies els a b) a b 0 0))))))
;; The clause index of sorted entries, `by` halved against their values.
(define case-index
  (->* (exp case-entries int int exp-list exp int int) exp)
  (lambda (by es n m bodies els a b)
    (if (<= n 3)
        (case-leaf es m bodies els a b)
        (let ((mid (case-mid es n)))
          (if (= mid 0)
              (case-leaf es m bodies els a b)
              (e-if
               (e-app (standard-ref '< a b) (list by (e-int (case-key-at es mid) a b 0 0)) a b 0 0)
                    (case-index by (case-take es mid) mid m bodies els a b)
                    (case-index by (case-drop es mid) (- n mid) m bodies els a b) a b 0 0))))))
;; The body of index `lo`..`hi` that `i` names, by halving.
(define case-pick (->* (exp exp-list int int int int) exp)
  (lambda (i bodies lo hi a b)
    (if (= lo hi)
        (case-body-at bodies lo)
        (let ((mid (quotient (+ (+ lo hi) 1) 2)))
          (e-if (e-app (standard-ref '< a b) (list i (e-int mid a b 0 0)) a b 0 0)
                (case-pick i bodies lo (- mid 1) a b)
                (case-pick i bodies mid hi a b) a b 0 0)))))
(define case-body-at (->* (exp-list int) exp)
  (lambda (es i) (if (= i 0) (car es) (case-body-at (cdr es) (- i 1)))))
;; Whether a `case`, `xs` its key and clauses, compares its key as it is:
;; a variable, with a clause before the `else`.
(define case-direct? (->* (syns-a) bool)
  (lambda (xs) (and (syn-symbol? (car xs)) (not (null? (cdr (cdr xs)))))))
;; A `case`'s last clause, which must be `else`.
(define case-else (->* (syn) unit)
  (lambda (c)
    (let ((parts (syn-items c "a case clause")))
      (if (and (not (null? parts)) (symbol=? (syn-head (car parts)) 'else))
          #u
          (pfail "a `case` must end with an `else` clause: FX has no unspecified value" c)))))
(define case-last (->* (syns-a) syn)
  (lambda (xs) (if (null? (cdr xs)) (car xs) (case-last (cdr xs)))))
(define-rec
  (parse-exps (->* (syns-a) exp-list)
    (lambda (xs) (if (null? xs) nil (cons (parse-exp (car xs)) (parse-exps (cdr xs))))))
  ;; One or more expressions, an implicit `begin` spanning `a`..`b`.
  (parse-body (->* (syns-a int int) exp)
    (lambda (forms a b)
      (cond ((null? forms) (pfail-at "an empty body" a b))
            ((null? (cdr forms)) (parse-exp (car forms)))
            (else (e-begin (parse-exps forms) a b 0 0)))))
  ;; Each name an expression binds one that may be (`exp-bindable!`).
  (parse-exp (->* (syn) exp)
    (lambda (s) (exp-bindable! pfail-at (parse-exp-made s) (syn-start s) (syn-end s))))
  (parse-exp-made (->* (syn) exp)
    (lambda (s)
      (tagcase s
        (atom (d a b xpn)
          (cond ((datum-int? d) (e-int d a b 0 0))
                ((int? d) (big-literal d a b))
                ((string? d) (e-str d a b 0 0))
                ((bool? d) (e-bool d a b 0 0))
                ((unit? d) (e-unit a b 0 0))
                ((char? d) (e-char d a b 0 0))
                ((f64? d) (e-float d a b 0 0))
                ;; `#utf8"…"` and a bytevector, `#u8(…)` or `#u8"…"`,
                ;; evaluate to themselves: a constant, made once and
                ;; interned, as a quote's (as `parse.rs` has it).
                ((or (utf8? d) (bytevector? d)) (e-quote s a b 0 0))
                ;; `#:name`, a keyword, evaluates to itself: the standard
                ;; `symbol->keyword` of the name, interned (as `parse.rs`
                ;; rewrites it).
                ((keyword? d)
                 (e-app (standard-ref 'symbol->keyword a b)
                        (list (e-sym (keyword->symbol d) a b 0 0)) a b 0 0))
                ;; A name whatever it is: `|#t|` a variable (`TODO.md` §371).
                ((symbol? d) (var-ref d a b))
                (else (pfail "not an expression in the FX-26 kernel" s))))
        (lst (items d a b xpn)
          (if (null? items)
              (pfail "not an expression in the FX-26 kernel" s)
              (parse-form s items (syn-head (car items)) a b)))
        (else x (pfail "not an expression in the FX-26 kernel" s)))))
  (parse-form (->* (syn syns-a symbol int int) exp)
    (lambda (s items head a b)
      (case head
        ((lambda)
         (begin (at-least items 3 "`(lambda ((name type) …) body …)`" a b)
                (parse-lambda-at items 1 a b)))
        ((vlambda)
         (begin (at-least items 3 vlambda-usage a b)
                (let ((param (parse-vparam (nth items 1) a b)))
                  (e-app (e-var '§vlambda a b 0 0)
                         (cons (e-lambda (cons param nil) (parse-body (drop items 2) a b) a b 0 0)
                               nil) a b 0 0))))
        ;; Code a running program gives (`docs/research/eval.md`): `(stage m
        ;; E R text (p body …) (why else …))` is `(tagcase ((proj %stage E R)
        ;; m text) (ok p body …) (failed why else …))`, as `parse.rs`.
        ;; So is a session's: `(session-check s E R code (c …) (why …))` over
        ;; `§session-check`. Each given `(given g …)`, the evidence, last. `E`
        ;; as `(maxeff E)`, read as an effect, so that a name a `with` or a
        ;; module's parameter gives, or a `select`, is its effect, not a type.
        ((stage session-check)
         (begin (if (= (len items) 8) #u (arity items 7 stage-usage a b))
                (let ((e (mk-list (list (mk-symbol "maxeff" a b) (nth items 2)) a b)))
                  (stage-form (if (symbol=? head 'stage) '%stage '§session-check)
                              (keep (list e (nth items 3))) items 4 a b))))
        ;; Evidence (`docs/research/eval.md`): `(reify-effect E (given g …))` is
        ;; `((proj §reify-effect E) (product (1 g) …))`, as `parse.rs`.
        ((reify-effect reify-region reify-type)
         (begin (at-least items 2 reify-usage a b)
                (e-app (e-proj (e-var (§string->symbol (string-append "§" (§symbol->string head)))
                                      a b 0 0)
                               (keep (list (nth items 1))) a b 0 0)
                       (list (parse-exp (given-form pfail-at items 2 a b))) a b 0 0)))
        ;; `(eqv? a b)` (§322) is `(%eqv? w a b)`, `(display e)` `((with #%fx display/type) r e)`,
        ;; `w` and `r` made of the type the call tells them (`_`, the parsers' own: §360);
        ;; `(identity-of T)`, `(rep-of T)` made of `T`; as `parse.rs`.
        ((eqv? identity-of rep-of display write)
         (let* ((h (§symbol->string head)) (eqv (string=? h "eqv?"))
                (p? (or (string=? h "display") (string=? h "write")))
                (use (cond (eqv "`(eqv? a b)`") (p? (string-append "`(" h " expression)`"))
                           (else (string-append "`(" h " type)`"))))
                (x (begin (arity items (if eqv 3 2) use a b) (nth items 1)))
                (told (e-materialize head (atom '_ a b 0) a b 0 0)))
           (cond (eqv (e-app (e-var '%eqv? a b 0 0) (list told (parse-exp x) (parse-nth items 2))
                             a b 0 0))
                 (p? (e-app (standard-ref (§string->symbol (string-append h "/type")) a b)
                            (list told (parse-exp x)) a b 0 0))
                 ((and (syn-symbol? x) (string=? (syn-name x) "_"))
                  (begin (arity nil 2 use a b) (e-unit a b 0 0)))
                 (else (e-materialize head x a b 0 0)))))
        ;; The data forms (`TODO.md` §337), as `parse.rs`: `(data->bytes T x)` is `((proj
        ;; %data->bytes T) d x)`, `d` made of `T` (§360); `(mmap-mapping-file K V p)` of two
        ;; types, `d` of `(pairof K V const)`.
        ((data->bytes bytes->data mapping->file mmap-mapping-file mmap-mapping-store
          mapping-store-add! mapping-store-merge! mapping-store-commit!)
         (let* ((t (begin (arity items (desc-form-arity head) (desc-form-usage head) a b)
                          (desc-form-types head)))
                (ts (if (= t 1) (list (nth items 1)) (list (nth items 1) (nth items 2))))
                (d (if (= t 1) (car ts)
                       (mk-form "pairof" (list (car ts) (nth items 2) (mk-symbol "const" a b))
                                a b))))
           (e-app (e-proj (e-var (§string->symbol (string-append "%" (§symbol->string head)))
                                 a b 0 0)
                          (keep ts) a b 0 0)
                  (cons (e-materialize head d a b 0 0) (parse-exps (drop items (+ 1 t)))) a b 0 0)))
        ((placing-in)
         (begin (arity items 3 "`(placing-in place expression)`" a b)
                (placing-in-exp pfail-at (parse-exp (placing-place (nth items 1)))
                                (parse-nth items 2) a b)))
        ((place-of) (parse-exp (place-of-form pfail-at items a b)))
        ((rlambda)
         (begin (at-least items 3 "`(rlambda region ((name type) …) body …)`" a b)
                (let ((r (parse-exp (nth items 1))))
                  (e-rlambda r (parse-lambda-at items 2 a b) a b 0 0))))
        ((plambda)
         (begin (at-least items 3 "`(plambda ((name kind) …) body …)`" a b)
                (e-plambda (nth items 1) (parse-body (drop items 2) a b) a b 0 0)))
        ((proj)
         (begin (at-least items 2 "`(proj expression description …)`" a b)
                (if (null? (drop items 2))
                    (pfail-at "`proj` needs at least one description" a b)
                    #u)
                (e-proj (parse-exp (nth items 1)) (keep (drop items 2)) a b 0 0)))
        ((if)
         (begin (arity items 4 "`(if test then else)`" a b)
                (e-if (parse-nth items 1) (parse-nth items 2) (parse-nth items 3) a b 0 0)))
        ((letrec)
         (begin (at-least items 3 "`(letrec ((name type expression) …) body …)`" a b)
                (e-letrec (parse-letrec-bindings (syn-items (nth items 1) "letrec bindings"))
                          (parse-body (drop items 2) a b) a b 0 0)))
        ((let)
         (begin (at-least items 3 "`(let ((name expression) …) body …)`" a b)
                (e-let (parse-let-bindings (syn-items (nth items 1) "let bindings"))
                       (parse-body (drop items 2) a b) a b 0 0)))
        ((begin) (parse-body (cdr items) a b))
        ;; Asked of the runtime's table (`syscalls.md`): `((with #%fx %syscall-declared?)
        ;; "name")`, as `parse.rs`. Not of one name, the form, or what is no name, is the
        ;; name `syscall-available?`, which the checker refuses as Rust's does the form.
        ((syscall-available?)
         (cond ((not (= (len items) 2)) (e-var 'syscall-available? a b 0 0))
               ((not (syn-symbol? (nth items 1)))
                (e-var 'syscall-available? (syn-start (nth items 1)) (syn-end (nth items 1)) 0 0))
               (else (e-app (standard-ref '%syscall-declared? a b)
                            (list (e-str (syn-name (nth items 1)) a b 0 0)) a b 0 0))))
        ;; Processes and `par` (`parser-forms.fx`).
        ((spawn spawn-monitored par race attempt attempt-within pselect)
         (parse-exp (process-form pfail-at items (parse-loaded processes #f #f a b) a b)))
        ((cond) (parse-cond (cdr items) a b))
        ((case) (parse-case (cdr items) a b))
        ((typecase) (parse-typecase items a b))
        ((confirm-length)
         (let ((usage "`(confirm-length expression length (name body) else)`"))
           (begin
             (arity items 5 usage a b)
             ;; A natural literal, or a variable holding a `nat`.
             (let* ((n (nth items 2))
                    (k (confirm-length-k n))
                    (length (if (< k 0) (e-var (syn-symbol n) a b 0 0) (e-int k a b 0 0))))
               (parse-confirm items 3 usage "§confirm-value" 'length-is? 'certify-length
                              (the exp-list (cons length nil)) a b)))))
        ((acyclic)
         (let ((usage "`(acyclic expression (name body) else)`"))
           (begin
             (arity items 4 usage a b)
             (parse-confirm items 2 usage "§acyclic-value" 'acyclic? 'certify-acyclic nil a b))))
        ((confirm-nat)
         (let ((usage "`(confirm-nat expression (name body) else)`"))
           (begin
             (arity items 4 usage a b)
             (parse-confirm items 2 usage "§nat-value" 'nat? 'certify-nat nil a b))))
        ((and) (parse-and (cdr items) a b))
        ((or) (parse-or (cdr items) a b))
        ((tempest ghost) (begin (at-least items 2 (marked-usage (car items)) a b)
                                (marked-exp (car items) (parse-body (cdr items) a b) a b)))
        ((let*)
         (begin (at-least items 3 "`(let* ((name expression) …) body …)`" a b)
                (parse-let* (syn-items (nth items 1) "let* bindings")
                            (parse-body (drop items 2) a b))))
        ((the) (begin (arity items 3 "`(the type expression)`" a b)
                      (e-the (nth items 1) (parse-exp (nth items 2)) a b 0 0)))
        ((convention) (begin (arity items 3 "`(convention C expression)`" a b)
                             (e-convention (nth items 1) (parse-exp (nth items 2)) a b 0 0)))
        ((product) (e-product (parse-fields (cdr items)) a b 0 0))
        ((tuple) (parse-exp (mk-form "product" (dt-labelled (cdr items) 1 a b) a b)))
        ((extract)
         (begin (arity items 3 "`(extract expression label)`" a b)
                (let ((l (label (nth items 2))))
                  (e-extract (parse-exp (nth items 1)) l nil a b 0 0))))
        ((sum)
         (begin (arity items 3 "`(sum tag expression)`" a b)
                (let ((t (label (nth items 1)))) (e-sum t (parse-exp (nth items 2)) a b 0 0))))
        ((tagcase)
         (begin (at-least items 2 "`(tagcase expression (tag name body …) …)`" a b)
                (let ((scrutinee (parse-exp (nth items 1))) (arms (drop items 2)))
                  (e-tagcase scrutinee (parse-arms arms) (parse-else arms) nil a b 0 0))))
        ((quote)
         (let ((x (begin (arity items 2 "`(quote datum)`" a b) (nth items 1))))
           (if (syn-symbol? x) (e-sym (syn-symbol x) a b 0 0) (parse-exp (quoted x -1)))))
        ((§datum) (e-quote (datum-form pfail-at items a b) a b 0 0))
        ((quasiquote)
         (begin (arity items 2 "`(quasiquote datum)`" a b) (parse-exp (quoted (nth items 1) 1))))
        ((prompt)
         (begin (arity items 4 "`(prompt tag body handler)`" a b)
                (e-prompt (parse-nth items 1) (parse-nth items 2) (parse-nth items 3) a b 0 0)))
        ((module) (e-module (parse-module-items (cdr items)) a b 0 0))
        ;; `(extend e0 e1)` (`TODO.md` §69): a module of the two, made of
        ;; their values by the checker (`k-extended`), as `parse.rs`; `e1`
        ;; sees `e0`'s bindings, `(with §extend-0 e1)`, as FX-91's, made at the form.
        ;; What the expander relied on of `e0` (`#:relied`) is the `with`'s.
        ((extend)
         (let ((r (written-relied pfail-at (drop items 2))))
           (begin (arity (extract r 2) 1 "`(extend module module)`" a b)
                  (e-module (the mod-items
                              (list (mod-item-of 2 '§extend-0 nil (list (parse-nth items 1)))
                                    (mod-item-of 2 '§extend-1 nil
                                                 (list (e-with '§extend-0
                                                               (parse-exp (car (extract r 2)))
                                                               a b 0 0 (extract r 1))))))
                            a b 0 0))))
        ((load-module load-input)
         (let* ((input? (eq? head 'load-input))
                (usage (string-append "`(" (if input? "load-input" "load-module") " \"file\")`")))
           (begin (arity items 2 usage a b)
                  (if (syn-string? (nth items 1))
                      (parse-loaded (syn-string (nth items 1)) input? #f a b)
                      (pfail (string-append usage ": the file's name, as a string")
                             (nth items 1))))))
        ;; `(§app f e …)`: an application, where a binder around it binds the
        ;; kernel's word `f` (`macros-walk.fx`'s `kernel-heads-written`).
        ((§app) (if (null? (cdr items))
                    (e-app (parse-exp (car items)) nil a b 0 0)
                    (e-app (parse-nth items 1) (parse-exps (cdr (cdr items))) a b 0 0)))
        ;; `(%loaded "key" "path")`: the module of the file `key` names, as a
        ;; hidden global's definition is (`parse_loaded`).
        ((%loaded)
         (begin (arity items 3 "`(%loaded \"key\" \"path\")`" a b)
                (parse-loaded (syn-string (nth items 2)) (input-key? (syn-string (nth items 1)))
                              #t a b)))
        ;; What the expander relied on of the module written after it
        ;; (`#:relied`, `written-relied`); a path to a module, `(with m x)`,
        ;; a `let` of it around the `with` of its binder (`with-module`).
        ((with)
         (if (module-with? items)
             (let ((load (parse-loaded (module-file (nth items 2)) #f #f a b)))
               (parse-exp (module-member (nth items 2) load a b)))
         (let* ((m (begin (at-least items 2 "`(with module body …)`" a b)
                          (with-module pfail-at (nth items 1))))
                (r (written-relied pfail-at (drop items 2)))
                (o (get opened-stack))
                (w (begin (if (opened-binder? m) (set opened-stack (cons m o)) #u)
                          (e-with m (parse-body (extract r 2) a b) a b 0 0 (extract r 1))))
                (w (begin (set opened-stack o) w)))
           (if (syn-symbol? (nth items 1)) w
               (e-let (list (product (1 m) (2 (parse-exp (nth items 1))))) w a b 0 0)))))
        (else
         (cond ((region-form? head) (parse-region-form items head a b))
               ((bloblet-form? head) (parse-bloblet head (cdr items) a b))
               ((kw-head? items) (parse-exp (kw-sum items a b)))
               (else (e-app (parse-exp (car items)) (parse-exps (cdr items)) a b 0 0)))))))
  ;; Item `i`, an expression.
  (parse-nth (->* (syns-a int) exp)
    (lambda (items i) (parse-exp (nth items i))))
  ;; A `lambda` of the parameters at `i` and the body after them.
  (parse-lambda-at (->* (syns-a int int int) exp)
    (lambda (items i a b)
      (e-lambda (parse-params (nth items i)) (parse-body (drop items (+ i 1)) a b) a b 0 0)))
  ;; `(letregion name body …)` and the other region forms.
  (parse-region-form (->* (syns-a symbol int int) exp)
    (lambda (items head a b)
      (begin (at-least items 2 (string-append "`(" (§symbol->string head) " name body …)`") a b)
             ;; `(letfreeze (r p) body …)` freezes into place `p`;
             ;; `(letfreeze r body …)` into the heap.
             (let* ((given (nth items 1))
                    (pair (freeze-pair head given))
                    (name (if (null? pair) given (car pair)))
                    (into (if (null? pair) 'heap (syn-symbol (nth pair 1)))))
               (if (and (syn-symbol? name) (not (char=? (string-ref (syn-name name) 0) #\@)))
                   (e-letregion (region-kind head)
                                (syn-symbol name) into (parse-body (drop items 2) a b) a b 0 0)
                   (pfail (region-name-error head) name))))))
  ;; A confirming form, `(form e … (x body) else)` with its arm at `i`:
  ;; `(let ((tmp e)) (if (test tmp more …) (let ((x (cert tmp more …)))
  ;; body) else))`, `tmp` named `tmp-name`.
  (parse-confirm
    (->* (syns-a int string string symbol symbol exp-list int int) exp)
    (lambda (items i usage tmp-name test cert more a b)
      (let* ((arm (syn-items (nth items i) usage))
             (shaped (if (= (len arm) 2) #u (pfail usage (nth items i))))
             (x (if (syn-symbol? (car arm)) (syn-symbol (car arm)) (pfail "a name" (car arm))))
             (e (parse-exp (nth items 1)))
             (body (parse-exp (nth arm 1)))
             (els (parse-exp (nth items (+ i 1))))
             (tmp (fresh-name tmp-name items))
             (then (e-let (one-let x (call-tmp cert tmp more a b)) body a b 0 0)))
        (e-let (one-let tmp e) (e-if (call-tmp test tmp more a b) then els a b 0 0) a b 0 0))))
  (parse-letrec-bindings (->* (syns-a) letrec-list)
    (lambda (bs)
      (parse-typed-bindings bs "a letrec binding" "a letrec binding is `(name type expression)`")))
  ;; Bindings `(name type expression)`, a `letrec`'s or a `define-rec`'s:
  ;; each `what`, and `usage` when one is not.
  (parse-typed-bindings (->* (syns-a string string) letrec-list)
    (lambda (bs what usage)
      (if (null? bs)
          nil
          (let ((parts (syn-items (car bs) what)))
            (if (= (len parts) 3)
                (let* ((name (syn-symbol (car parts)))
                       (init (parse-exp (nth parts 2)))
                       (rest (parse-typed-bindings (cdr bs) what usage)))
                  (cons (product (1 name) (2 (nth parts 1)) (3 init)) rest))
                (pfail usage (car bs)))))))
  ;; `(let ((name expression) …) …)`; `()` is no bindings.
  (parse-let-bindings (->* (syns-a) let-list)
    (lambda (bs)
      (if (null? bs)
          nil
          (let ((parts (syn-items (car bs) "a let binding")))
            (if (= (len parts) 2)
                (let* ((name (syn-symbol (car parts))) (init (parse-exp (nth parts 1))))
                  (cons (product (1 name) (2 init)) (parse-let-bindings (cdr bs))))
                (pfail "a let binding is `(name expression)`" (car bs)))))))
  ;; `let*`: nested one-binding `let`s, each spanning its binding.
  (parse-let* (->* (syns-a exp) exp)
    (lambda (bs body)
      (if (null? bs)
          body
          (let ((parts (syn-items (car bs) "a let* binding")))
            (if (= (len parts) 2)
                (let* ((name (syn-symbol (car parts)))
                       (init (parse-exp (nth parts 1)))
                       (inner (parse-let* (cdr bs) body)))
                  (e-let (one-let name init) inner (syn-start (car bs)) (syn-end (car bs)) 0 0))
                (pfail "a let* binding is `(name expression)`" (car bs)))))))
  ;; `(cond (test e …) … (else e …))`: nested `if`s, each spanning its clause.
  (parse-cond (->* (syns-a int int) exp)
    (lambda (clauses a b)
      (cond ((null? clauses) (pfail-at "a `cond` needs at least an `else` clause" a b))
            (else
             (let* ((c (car clauses)) (parts (syn-items c "a cond clause")))
               (if (null? (cdr clauses))
                   (parse-cond-else c parts)
                   (if (null? parts)
                       (pfail "a cond clause is `(test expression …)`" c)
                       (let* ((test (parse-exp (car parts)))
                              (then (parse-body (cdr parts) (syn-start c) (syn-end c)))
                              (rest (parse-cond (cdr clauses) a b)))
                         (e-if test then rest (syn-start c) (syn-end c) 0 0)))))))))
  ;; A `cond`'s last clause, `c`, which must be `else`.
  (parse-cond-else (->* (syn syns-a) exp)
    (lambda (c parts)
      (if (symbol=? (syn-head (car parts)) 'else)
          (parse-body (cdr parts) (syn-start c) (syn-end c))
          (pfail "a `cond` must end with an `else` clause: FX has no unspecified value" c))))
  ;; `(and a b …)`: `(if a (and b …) #f)`, and `(and)` is `#t`.
  (parse-and (->* (syns-a int int) exp)
    (lambda (xs a b)
      (cond ((null? xs) (e-bool #t a b 0 0))
            ((null? (cdr xs)) (parse-exp (car xs)))
            (else (let* ((x (parse-exp (car xs))) (rest (parse-and (cdr xs) a b)))
                    (e-if x rest (e-bool #f a b 0 0) a b 0 0))))))
  ;; `(or a b …)`: `(if a #t (or b …))`, and `(or)` is `#f`.
  (parse-or (->* (syns-a int int) exp)
    (lambda (xs a b)
      (cond ((null? xs) (e-bool #f a b 0 0))
            ((null? (cdr xs)) (parse-exp (car xs)))
            (else (let* ((x (parse-exp (car xs))) (rest (parse-or (cdr xs) a b)))
                    (e-if x (e-bool #t a b 0 0) rest a b 0 0))))))
  ;; `(typecase e (shape name body) … (else name body))` on a union's members
  ;; (`docs/research/logical-types.md`, L1): `(let ((§typecase-value e)) (if
  ;; (int? §typecase-value) (let ((name §typecase-value)) body) … else))`,
  ;; each arm's test its shape's standard predicate, which narrows the value
  ;; for the arm and those after it. The `else` is required, as `case`'s is.
  (parse-typecase (->* (syns-a int int) exp)
    (lambda (items a b)
      (cond ((< (len items) 2) (pfail-at typecase-usage a b))
            ((null? (cdr (cdr items))) (pfail-at typecase-needs-else a b))
            ;; A variable, which nothing assigns, is tested as it is, so
            ;; that what each test narrows it to holds of it after.
            ((case-direct? (cdr items))
             (parse-typecase-arms (drop items 2) (syn-head (nth items 1)) a b))
            (else
             (let* ((e (parse-exp (nth items 1))) (tmp (fresh-name "§typecase-value" items)))
               (e-let (one-let tmp e) (parse-typecase-arms (drop items 2) tmp a b) a b 0 0))))))
  (parse-typecase-arms (->* (syns-a symbol int int) exp)
    (lambda (arms tmp a b)                  ; each arm's parts at the arm, as a `cond`'s clause's
     (let ((aa (syn-start (car arms))) (ab (syn-end (car arms))))
      (if (null? (cdr arms))
          ;; `(else body)`, or `(else name body)`, `name` the value as what
          ;; the arms leave it.
          (let* ((parts (syn-items (car arms) typecase-usage))
                 (n (len parts))
                 (shaped (if (or (= n 2) (= n 3)) #u (pfail typecase-else (car arms))))
                 (name (if (= n 3)
                           (if (syn-symbol? (nth parts 1))
                               (syn-symbol (nth parts 1))
                               (pfail "a name" (nth parts 1)))
                           '||))
                 (is-else (if (and (syn-symbol? (car parts))
                                   (symbol=? (syn-symbol (car parts)) 'else))
                              #u
                              (pfail typecase-else (car arms))))
                 (body (parse-exp (nth parts (- n 1)))))
            (if (= n 3) (e-let (one-let name (e-var tmp aa ab 0 0)) body aa ab 0 0) body))
          (let* ((parts (syn-items (car arms) typecase-usage))
                 (shaped (if (= (len parts) 3) #u (pfail typecase-usage (car arms))))
                 (shape (car parts))
                 (pred (if (syn-symbol? shape) (typecase-predicate (syn-symbol shape)) '||))
                 (known (if (symbol=? pred '||) (pfail typecase-shapes shape) #u))
                 (x (if (syn-symbol? (nth parts 1))
                        (syn-symbol (nth parts 1))
                        (pfail "a name" (nth parts 1))))
                 (body (parse-exp (nth parts 2)))
                 (rest (parse-typecase-arms (cdr arms) tmp a b)))
            (e-if (call-tmp pred tmp nil aa ab)
                  (e-let (one-let x (e-var tmp aa ab 0 0)) body aa ab 0 0)
                  rest aa ab 0 0))))))
  ;; `(case key ((datum …) e …) … (else e …))` on atoms (`TODO.md` §46):
  ;; `(let ((§case-key key)) …)` and nested `if`s, each datum compared by
  ;; its kind's equality. The data are of one kind and distinct, and the
  ;; `else` is required, as `cond`'s is.
  (parse-case (->* (syns-a int int) exp)
    (lambda (xs a b)
      (cond ((null? xs)
             (pfail-at "`(case key ((datum …) expression …) … (else expression …))`" a b))
            ((null? (cdr xs)) (pfail-at "a `case` needs at least an `else` clause" a b))
            (else
             (begin (case-else (case-last (cdr xs)))
                    (let* ((kx (car xs)) (ka (syn-start kx)) (kb (syn-end kx)))
                      (if (case-direct? xs)
                          ;; A variable, which nothing assigns: compared as it is.
                          (begin (case-clauses (cdr xs) nil)
                                 (parse-case-body (e-var (syn-head kx) ka kb 0 0) xs a b))
                          (let ((key (parse-exp kx)) (k (fresh-name "§case-key" xs)))
                            (case-clauses (cdr xs) nil)
                            (e-let (one-let k key) (parse-case-body (e-var k ka kb 0 0) xs a b)
                                   a b 0 0)))))))))
  ;; A chain of tests, or, for many data of a kind that pays (`case-tree-from`)
  ;; all with a sort value, two searches (`case-tree`): as the Rust parser's.
  (parse-case-body (->* (exp syns-a int int) exp)
    (lambda (kv xs a b)
      (let* ((clauses (cdr xs)) (k (case-clauses-kind clauses)) (n (case-data-count clauses))
             (direct (and (not (null? (case-atom-else (case-last clauses))))
                          (= n (- (len clauses) 1)))))
        (if (and (>= n (case-tree-from k direct)) (case-all-keyed? k clauses))
            (case-tree kv xs (case-entries kv k clauses 0) k a b)
            (parse-case-arms kv clauses)))))
  ;; Each datum of the clauses before the `else`: its test, sort value, clause.
  (case-entries (->* (exp int syns-a int) case-entries)
    (lambda (kv k clauses c)
      (if (null? (cdr clauses))
          nil
          (case-entries-of kv k (syn-items (car (syn-items (car clauses) "c")) "data") c
                           (case-entries kv k (cdr clauses) (+ c 1))))))
  (case-entries-of (->* (exp int syns-a int case-entries) case-entries)
    (lambda (kv k data c rest)
      (if (null? data)
          rest
          (let ((d (car data)))
            (the case-entries
              (cons (product (1 (case-test kv d)) (2 (case-sort-key k d)) (3 c))
                    (case-entries-of kv k (cdr data) c rest)))))))
  ;; The clause's index by halving the sorted data, then its body by halving
  ;; the indices (`case_tree` in the Rust parser).
  (case-tree (->* (exp syns-a case-entries int int int) exp)
    (lambda (kv xs es k a b)
      (let* ((sorted (case-sort es nil))
             (bodies (case-bodies (cdr xs)))
             (m (- (case-exps-length bodies) 1))
             (hash (fresh-name "§case-hash" xs))
             (index (fresh-name "§case-index" xs))
             (by (if (= k 0) kv (e-var hash a b 0 0)))
             (n (case-entries-length sorted))
             (els (case-atom-else (case-last (cdr xs))))
             (tree (if (and (not (null? els)) (= n m))
                       ;; A clause per datum, an `else` of one atom: bodies at the leaves.
                       (case-index by sorted n m bodies (case-body-at bodies m) a b)
                       (let ((found (case-index by sorted n m nil (e-unit a b 0 0) a b)))
                         (e-let (one-let index found)
                                (case-pick (e-var index a b 0 0) bodies 0 m a b) a b 0 0)))))
        (if (= k 0)
            tree
            (let ((op (if (= k 2) 'string-hash 'symbol-name-hash)))
              (e-let (one-let hash (e-app (standard-ref op a b) (list kv) a b 0 0)) tree a b 0
                     0))))))
  ;; Each clause's body, first to last, the `else`'s last.
  (case-bodies (->* (syns-a) exp-list)
    (lambda (clauses)
      (if (null? clauses)
          nil
          (let* ((c (car clauses)) (parts (syn-items c "a case clause"))
                 (body (parse-body (cdr parts) (syn-start c) (syn-end c))))
            (the exp-list (cons body (case-bodies (cdr clauses))))))))
  (parse-case-arms (->* (exp syns-a) exp)
    (lambda (k clauses)
      (let* ((c (car clauses)) (parts (syn-items c "a case clause"))
             (ca (syn-start c)) (cb (syn-end c)))
        (if (null? (cdr clauses))
            (parse-body (cdr parts) ca cb)
            (let* ((test (case-tests k (syn-items (car parts) "data") ca cb))
                   (then (parse-body (cdr parts) ca cb)))
              (e-if test then (parse-case-arms k (cdr clauses)) ca cb 0 0))))))
  ;; `(if d1 #t (if d2 #t … dn))`, each `di` the key compared with a datum.
  (case-tests (->* (exp syns-a int int) exp)
    (lambda (key data ca cb)
      (let ((t (case-test key (car data))))
        (if (null? (cdr data)) t (case-or t (case-tests key (cdr data) ca cb) ca cb)))))
  (case-test (->* (exp syn) exp)
    (lambda (key d)
      (let* ((da (syn-start d)) (db (syn-end d)) (k (case-kind d))
             (eq (case k ((0) '=) ((1) 'char=?) ((2) 'string=?)
                         ((3) 'symbol=?) (else 'bool=?)))
             (lit (if (= k 3) (e-sym (syn-head d) da db 0 0) (parse-exp d))))
        (e-app (standard-ref eq da db) (list key lit) da db 0 0))))
  (parse-bloblet (->* (symbol syns-a int int) exp)
    (lambda (op args a b)
      (let ((n (len args)))
        (cond ((and (symbol=? op 'make-bloblet) (>= n 1))
               (e-bloblet op -1 (parse-exps args) nil a b 0 0))
              ((and (symbol=? op 'rmake-bloblet) (>= n 2))
               (e-bloblet op -1 (parse-exps args) nil a b 0 0))
              ((and (symbol=? op 'bloblet-ref) (= n 2))
               (let* ((i (field-index (nth args 1))) (x (parse-exp (car args))))
                 (e-bloblet op i (the exp-list (cons x nil)) nil a b 0 0)))
              ((and (symbol=? op 'bloblet-set!) (= n 3))
               (let* ((i (field-index (nth args 1)))
                      (x (parse-exp (car args)))
                      (v (parse-exp (nth args 2))))
                 (e-bloblet op i (list x v) nil a b 0 0)))
              ((bloblet-untagged? op n) (e-bloblet op -1 (parse-exps args) nil a b 0 0))
              (else (pfail-at (string-append "`(" (§symbol->string op) " …)`") a b))))))
  (parse-fields (->* (syns-a) let-list)
    (lambda (ps)
      (if (null? ps)
          nil
          (let ((pair (syn-items (car ps) "`(label expression)`")))
            (if (= (len pair) 2)
                (let* ((l (label (car pair))) (e (parse-exp (nth pair 1))))
                  (cons (product (1 l) (2 e)) (parse-fields (cdr ps))))
                (pfail "`(product (label expression) …)`" (car ps)))))))
  ;; The arms of a `tagcase` other than `else`.
  (parse-arms (->* (syns-a) arm-list)
    (lambda (cs)
      (cond ((null? cs) nil)
            ((arm-else? (car cs))
             (if (null? (cdr cs)) nil (pfail "`else` must be the last arm" (car cs))))
            (else
             (let* ((c (car cs)) (parts (syn-items c "a tagcase arm")))
               (if (< (len parts) 3)
                   (if (< (len parts) 2)
                       (pfail "a tagcase arm is `(tag name body …)`" c)
                       (pfail "a tagcase arm needs a body" c))
                   (let* ((tag (label (car parts)))
                          (bind (nth parts 1))
                          (fields (not (syn-symbol? bind)))
                          (ns (arm-names fields bind))
                          (body (parse-arm-body parts c))
                          (rest (parse-arms (cdr cs))))
                     (cons (product (1 tag) (2 fields) (3 ns) (4 body)) rest))))))))
  ;; `stage`'s form, or a session's, `items`: `(tagcase ((proj op descs …)
  ;; target code) (ok p …) (failed why …))`, the code at `k`, the arms after it.
  (stage-form (->* (symbol syns-a syns-a int int int) exp)
    (lambda (op descs items k a b)
      (e-tagcase (e-app (e-proj (e-var op a b 0 0) descs a b 0 0)
                        (list (parse-nth items 1) (parse-nth items k)
                              (parse-exp (given-form pfail-at items (+ k 3) a b))) a b 0 0)
                 (list (stage-arm 'ok (nth items (+ k 1))) (stage-arm 'failed (nth items (+ k 2))))
                 nil nil a b 0 0)))
  ;; An arm of `stage`, `(name body …)`, as `tagcase`'s `(tag name body …)`.
  (stage-arm (->* (symbol syn) (productof (1 symbol) (2 bool) (3 (listof symbol acyclic)) (4 exp)))
    (lambda (tag c)
      (let ((parts (syn-items c stage-usage)))
        (if (or (< (len parts) 2) (not (syn-symbol? (car parts))))
            (pfail stage-usage c)
            (product (1 tag) (2 #f) (3 (arm-names #f (car parts)))
                     (4 (parse-body (drop parts 1) (syn-start c) (syn-end c))))))))
  ;; An arm's body, `c`'s items after its first two.
  (parse-arm-body (->* (syns-a syn) exp)
    (lambda (parts c) (parse-body (drop parts 2) (syn-start c) (syn-end c))))
  ;; The `else` arm, as a list of none or one.
  (parse-else (->* (syns-a) let-list)
    (lambda (cs)
      (cond ((null? cs) nil)
            ((arm-else? (car cs))
             (let* ((c (car cs)) (parts (syn-items c "a tagcase arm")))
               (if (< (len parts) 3)
                   (pfail "a tagcase arm needs a body" c)
                   (if (syn-symbol? (nth parts 1))
                       (let* ((y (syn-symbol (nth parts 1))) (body (parse-arm-body parts c)))
                         (cons (product (1 y) (2 body)) nil))
                       (pfail "`else` binds one name" (nth parts 1))))))
            (else (parse-else (cdr cs))))))
  ;; A `module`'s items, in order. A module's forms, its `define-datatype`s expanded.
  (parse-module-items (->* (syns-a) mod-items)
    (lambda (fs)
      (let* ((outer (get run-count)) (reset (set run-count 0))
             (items (with-includes (parse-module-items-in fs (any-include? fs) #f))))
        (begin (set run-count outer) items))))
  ;; The same, each item's values in `(with §include …)` if `inc?`, each
  ;; hidden if `hid?` (`hidden-marks`).
  (parse-module-items-in (->* (syns-a bool bool) mod-items)
    (lambda (fs inc? hid?)
      (cond ((null? fs) nil)
            ;; A string: a comment, read past.
            ((syn-string? (car fs)) (parse-module-items-in (cdr fs) inc? hid?))
            ((hide-form? (car fs))
             (append (parse-module-items-in (hide-forms (car fs)) inc? #t)
                     (parse-module-items-in (cdr fs) inc? hid?)))
            ((datatype? (car fs))
             (parse-module-items-in (append (expand-datatype pfail-at (car fs) #t) (cdr fs))
                                    inc? hid?))
            ((import? (car fs))
             (parse-module-items-in (append (expand-import (car fs)) (cdr fs)) inc? hid?))
            ;; A top-level module's macro, which its shape reads.
            ((= (syntax-item (car fs)) 1) (parse-module-items-in (cdr fs) inc? hid?))
            ((= (syntax-item (car fs)) 2)
             (pfail (string-append "a `module`'s `define-syntax` that a macro's expansion makes: "
                                   "not yet, only in a `module` the program writes")
                    (car fs)))
            ;; An expression: run as the module is made (`run-item`).
            ((not (item-form? (car fs)))
             (parse-module-items-in (cons (run-item (car fs)) (cdr fs)) inc? hid?))
            ((datatypes-form? (car fs))
             (let ((f (type-loaded (car fs))))
               (group-items f hid? (parse-module-items-in (cdr fs) inc? hid?))))
            ;; Its files named in types loaded first (`type-loaded`).
            (else (let* ((item (parse-module-item (type-loaded (car fs))))
                         (item (if inc? (item-in-includes item (car fs)) item))
                         (rest (parse-module-items-in (cdr fs) inc? hid?)))
                    (if hid? (hidden-marks item (car fs) rest) (cons item rest)))))))
  ;; `(define-generative t T)`, `(define-type d T)`, `(define x e)`, `(define
  ;; x T e)` or `(define-rec (f T e) …)`.
  (parse-module-item (->* (syn) mod-item)
    (lambda (f)
      (let* ((parts (syn-items f "a module's definition"))
             (n (len parts))
             (head (if (null? parts) '|()| (syn-head (car parts)))))
        (cond ((and (symbol=? head 'define-generative) (>= n 3))
               ;; `(define-generative (t (p k) …) T)`: a type constructor, its
               ;; head kept after its representation for the checker to read.
               ;; Its names: the type's, then its conversions'
               ;; (`generative-conversions`).
               (let* ((head (nth parts 1))
                      (hs (tagcase head (lst (xs d a b xpn) xs) (else x (the syns-a nil))))
                      (params? (and (not (null? hs)) (not (null? (cdr hs)))))
                      (name (syn-symbol (if params? (car hs) head)))
                      (up (identity-at (syn-start f) (syn-end f)))
                      (down (identity-at (syn-start f) (syn-end f)))
                      (rep (via-rep-wrapped (drop parts 3) (nth parts 2)))
                      (ts (if params? (the syns-a (list rep head)) (one-syn rep))))
                 (product (1 0)
                          (2 (the names (cons name (generative-conversions pfail-at (drop parts 3)
                                                                           name f))))
                          (3 ts) (4 (the exp-list (list up down))))))
              ((and (symbol=? head 'define-type) (= n 3) (param-head? (nth parts 1)))
               (param-desc-item (syn-start f) (syn-end f) (nth parts 1) (nth parts 2)))
              ((and (symbol=? head 'define-type) (= n 3))
               (mod-item-of 1 (syn-symbol (nth parts 1)) (one-syn (nth parts 2)) nil))
              ((and (symbol=? head 'define) (= n 3))
               (let* ((name (syn-symbol (nth parts 1))) (init (parse-exp (nth parts 2))))
                 (mod-item-of 2 name (the syns-a nil) (the exp-list (cons init nil)))))
              ((and (symbol=? head 'define) (= n 4))
               (let* ((name (syn-symbol (nth parts 1))) (init (parse-exp (nth parts 3))))
                 (mod-item-of 2 name (one-syn (nth parts 2)) (the exp-list (cons init nil)))))
              ;; `(define-effect e E)`: a description, its types the effect
              ;; and a mark.
              ((and (symbol=? head 'define-effect) (= n 3))
               (let* ((mark (mk-symbol "effect" (syn-start f) (syn-end f)))
                      (ts (the syns-a (list (nth parts 2) mark))))
                 (mod-item-of 1 (syn-symbol (nth parts 1)) ts nil)))
              ;; `(define* f T e)`: a `define`, its types the type and a mark.
              ((and (symbol=? head 'define*) (= n 4))
               (let* ((name (syn-symbol (nth parts 1))) (init (parse-exp (nth parts 3)))
                      (mark (mk-symbol "*" (syn-start f) (syn-end f))))
                 (mod-item-of 2 name (the syns-a (list (nth parts 2) mark))
                              (the exp-list (cons init nil)))))
              ;; `(include m)` (`TODO.md` §69): kind 9, its form kept, with what
              ;; the expander relied on of `m` (`#:relied`).
              ((and (symbol=? head 'include)
                    (or (= n 2) (and (= n 4) (relied-word? (nth parts 2)))))
               (mod-item-of 9 '§include (one-syn f) (list (parse-exp (nth parts 1)))))
              ((symbol=? head 'define-rec)
               (let ((bs (parse-typed-bindings (cdr parts) "`(name type expression)`"
                                               "`(define-rec (name type expression) …)`")))
                 (product (1 3) (2 (rec-names bs)) (3 (rec-types bs)) (4 (rec-inits bs)))))
              (else (pfail module-usage f))))))
  ;; `(load-module "path")` or, `input?`, `(load-input "path")`, at `a`..`b`:
  ;; the hidden global every load of its path is (`TODO.md` §68), the
  ;; first defining it, as the file loaded (`parse-load-file`), before the
  ;; form that loads it (`shared-pending`); a `load-input`'s, its one item.
  ;; What it makes is the form's, at `a`..`b`; the file's module, the whole file's.
  (parse-loaded (->* (string bool bool int int) exp)
    (lambda (path input? here? a b)
      (let ((f (loaded-next-at a)))
        (if (null? f)
            (e-module (loaded-error (string-append "cannot read `" path "`: it was not read"))
                      a b 0 0)
            ;; A file of module parameters is read as a `load-input` file is
            ;; (`modules-made`): its key so, as the driver gives it.
            (let* ((raw (extract (car f) 7))
                   (input? (or input? (input-key? raw)))
                   (key (if (input-key? raw) raw (string-append (if input? "input:" "") raw)))
                   (name (§string->symbol (string-append "§shared:" key)))
                   (cycle (load-cycle key path)))
              (if here?
                  ;; The hidden global's own definition: the file's module.
                  (begin (set shared-keys (cons key (get shared-keys)))
                         (parse-load-file (car f) path input? a b))
              (begin
                (cond ((not (string=? cycle "")) (pfail-at cycle a b))
                      ((< (extract (car f) 2) 0) #u)
                      ((shared-key? key (get shared-keys)) #u)
                      (else
                       (let* ((pushed (set loading-keys (cons (cons key path) (get loading-keys))))
                              (x (parse-load-file (car f) path input? a b)))
                         (begin (set loading-keys (cdr (get loading-keys)))
                                (set shared-keys (cons key (get shared-keys)))
                                (set shared-pending
                                     (cons (t-define name (the syns-a nil) x a b)
                                           (get shared-pending)))))))
                (if input?
                    (e-with name (e-var 'input a b 0 0) a b 0 0 (rl-none))
                    (e-var name a b 0 0)))))))))
  ;; File `f`, loaded at `a`..`b` as `path`: the module, its items after its
  ;; mark (`loaded-made` of it, for a file of parameters; for a
  ;; `load-input`, `input?`, its one form, the item `input`); or why it
  ;; could not be read. An error in the file, said with where in it, is at
  ;; the load's start, as Rust's `said_in` places it; one about reading it,
  ;; its text none, at the whole load. Read from its `.fasl`, the one
  ;; expression the Rust checker read it as (`fasl_load`).
  (parse-load-file (->* (loaded-file string bool int int) exp)
    (lambda (f path input? a b)
      (cond
        ((= (extract f 2) 0)
         (e-module (loaded-error (extract f 3)) a (if (string=? (extract f 6) "") b a) 0 0))
        ;; Read, but its own macros' expansion failed
        ;; (`parser-top.fx`'s `file-own-expanded`).
        ((not (string=? (extract f 3) "")) (e-module (loaded-error (extract f 3)) a a 0 0))
        ((extract f 8) (parse-exp (car (extract f 5))))
        (else
          (let* ((base (extract f 2))
                 (forms (extract f 5))
                 ;; The whole file, where no other expression is.
                 (end (+ base (string-length (extract f 6))))
                 ;; Its parameters and items, as a form's, out of the
                 ;; prompt that catches what is wrong in them.
                 (made (lambda ()
                         (if input?
                             ;; Its macros, too, no items (`without-syntax`).
                             (t-exp (e-module (cons (loaded-mark base path nil)
                                                    (parse-module-items
                                                     (input-items pfail-at (without-syntax forms)
                                                                  a b)))
                                              base end 0 0))
                             (let* ((forms (without-syntax forms)) (ps (loaded-params forms))
                                    (items (parse-module-items (if (null? ps) forms (cdr forms))))
                                    (m (e-module (cons (loaded-mark base path ps) items)
                                                 base end 0 0)))
                               (t-exp (if (null? ps)
                                          m
                                          (loaded-made ps m (syn-start (car forms))
                                                       (syn-end (car forms)))))))))
                 (r (prompt parse-tag (p-ok (cons (made) nil)) (lambda (r) r))))
            (tagcase r
              (p-err (m x y)
                (if (>= x base)
                    (e-module (loaded-error (in-loaded-as (get loaded) base path m x)) a a 0 0)
                    (pfail-at m x y)))
              (p-ok (ts) (tagcase (car ts) (t-exp (x) x) (else y (e-module nil a b 0 0)))))))))))
;; Form `s` with each `(load-moduleof "file" arg …)` and
;; `(load-input-moduleof "file" arg …)` in it, outside quotations, loaded in
;; order as a load of the file is, before the loads of its expressions: each
;; made `(§type-made §shared:key "file" arg …)` (`§input-made`, a
;; `load-input` file's), which the checker reads (`type_loads`,
;; `load_modules_in`).
;; Unchanged if it has none.
(define type-loaded (->* (syn) syn)
  (lambda (s)
    (tagcase s
      (lst (items d a b xpn)
        (let ((h (if (and (not (null? items)) (syn-symbol? (car items)))
                     (syn-symbol (car items))
                     '|()|)))
          (cond ((or (symbol=? h 'quote) (symbol=? h 'quasiquote)) s)
                ((and (or (symbol=? h 'load-moduleof) (symbol=? h 'load-input-moduleof))
                      (>= (len items) 2) (syn-string? (nth items 1)))
                 (let* ((asked (symbol=? h 'load-input-moduleof))
                        (name (loaded-name (parse-loaded (syn-string (nth items 1)) asked #f a b)
                                           a b))
                        ;; A file of module parameters is loaded as a
                        ;; `load-input` file is, its global's key so.
                        (shown (§symbol->string name))
                        (input? (or asked
                                    (and (> (string-length shown) 14)
                                         (string=? (substring shown 0 14) "§shared:input:")))))
                   (lst (cons (mk-symbol (if input? "§input-made" "§type-made") a b)
                              (cons (mk-symbol (§symbol->string name) a b) (cdr items)))
                        d a b 0)))
                ((type-loads? items) (lst (type-loaded-each items) d a b 0))
                (else s))))
      (else y s))))
(define type-loaded-each (->* (syns-a) syns-a)
  (lambda (xs) (if (null? xs) xs (cons (type-loaded (car xs)) (type-loaded-each (cdr xs))))))
;; The hidden global a load is, `x` (`parse-loaded`); refused at `a`..`b` if
;; its file was not read.
(define loaded-name (->* (exp int int) symbol)
  (lambda (x a b)
    (tagcase x
      (e-var (n xa xb k kr) n)
      (e-with (m body xa xb k kr wrl) m)
      (e-module (items xa xb k kr) (pfail-at (§symbol->string (car (extract (car items) 2))) a b))
      (else y (pfail-at "a load is its hidden global" a b)))))
;; A `define-rec`'s bindings, as a `letrec`'s are.
(define parse-rec-bindings (->* (syns-a) letrec-list)
  (lambda (bs)
    (let ((usage "a define-rec binding is `(name type lambda)`"))
      (parse-typed-bindings bs "a define-rec binding" usage))))
