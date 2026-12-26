;;; The checker, in FX-26: the types of the modules files make,
;;; `(load-moduleof "file" arg …)` and `(load-input-moduleof "file" arg …)`,
;;; as the parser leaves them (`type-loaded`): `(%type-made g "file" arg …)`,
;;; `g` the file's hidden global. As `parse.rs`'s `type_made`. Before the
;;; types' reader, which reads with it (`docs/research/derived-signatures.md`).

;; Its types, those it uses of the files before it, and the signatures of
;; what it is given.
(let* ((check-types-types (load-module "fx26:check-types-types.fx"))
       (eager-reader-types ((proj (load-module "fx26:eager-reader-types.fx") @s @e @m @c)))
       (parser-types ((proj (load-module "fx26:parser-types.fx") @s @e @m @c @p)))
       (check-read-types (load-module "fx26:check-read-types.fx"))
       (check-env-types (load-module "fx26:check-env-types.fx"))
       (check-holds-types (load-module "fx26:check-holds-types.fx"))
       (check-read-helpers-types (load-module "fx26:check-read-helpers-types.fx"))
       (check-subst-types (load-module "fx26:check-subst-types.fx"))
       (check-print-types (load-module "fx26:check-print-types.fx"))
       (check-print-parts-types (load-module "fx26:check-print-parts-types.fx"))
       (check-read-made-types (load-module "fx26:check-read-made-types.fx"))
       (reader-types (load-module "fx26:reader-types.fx")))
  ;; What it is given: the modules of the files before it that it uses.
  (lambda ((check-types (select check-types-types check-types-sig))
           (check-read-helpers (select check-read-helpers-types check-read-helpers-sig))
           (check-read (select check-read-types check-read-sig))
           (check-subst (select check-subst-types check-subst-sig))
           (check-env (select check-env-types check-env-sig))
           (check-print (select check-print-types check-print-sig))
           (check-holds (select check-holds-types check-holds-sig))
           (check-print-parts (select check-print-parts-types check-print-parts-sig))
           (parser (select reader-types parser-sig)))
    (module

;; The types it uses of the files before it.
(hide (include check-types-types) (include eager-reader-types) (include parser-types)
      (include check-read-types) (include check-env-types) (include check-holds-types)
      (include check-read-made-types))
;; What it uses of the modules it is given: all of each, hidden.
(hide (include check-types) (include check-read-helpers) (include check-read)
      (include check-subst) (include check-env) (include check-print) (include check-holds)
      (include check-print-parts) (include parser))

;; The string `s` is, as written; "" if it is none.
(define k-made-string (->* (syn) string)
  (lambda (s) (tagcase s (atom (d a b xpn) (typecase d (string x x) (else y ""))) (else y ""))))
;; `xs` but the first `n`.
(define k-made-drop (->* (k-syns int) k-syns)
  (lambda (xs n) (if (= n 0) xs (k-made-drop (cdr xs) (- n 1)))))
;; `(%type-made g "file" arg …)`: the type of the module a `load-module`
;; of the file makes given `arg …`, the hidden global `g` the load of it;
;; `(%input-made …)`, of the module a `load-input` file's value makes
;; (`load-moduleof`, `load-input-moduleof`: `type-loaded`, `type_made`).
;; `parse-d` reads a description (`check-read-descs.fx`'s `k-parse-d`).
(define k-type-made-by (->* (syn k-syns bool k-desc-reader) int)
  (lambda (s items input? parse-d)
    (let* ((g (syn-head (k-nth items 1))) (path (k-made-string (k-nth items 2))) (t (k-lookup g)))
      (if (< t 0)
          (k-sfail (k-cat3 "`" path "` is not loaded here") s)
          (k-made-walk (if input? (k-module-val t 'input) t) (k-made-drop items 3)
                       s path parse-d)))))
;; The type of value `n` of module type `t`.
(define k-module-val (->* (int symbol) int)
  (lambda (t n)
    (tagcase (k-get (k-resolve t))
      (ty-module (abs ds vs) (k-part-find vs n))
      (else y -1))))
;; What a value of type `t`, of the file `path`, makes given `args`: a
;; `poly` takes as many descriptions as it binds, as `proj` does; a
;; procedure of no parameters is applied; a procedure's parameters take one
;; argument each, a module's name where the types after it select from it.
;; Done when the arguments are, and no procedure of no parameters is left: a
;; module's type, or refused (`type_made`).
(define k-made-walk (->* (int k-syns syn string k-desc-reader) int)
  (lambda (t args s path parse-d)
    (let ((t (k-resolve t)))
      (tagcase (k-get t)
        (ty-poly (bs inner)
          (cond ((null? args) (k-made-done t s path))
                ((< (k-length args) (k-length bs))
                 (k-sfail (k-made-count path "a `poly` of " (k-length bs) " description(s)" args)
                          s))
                (else (k-made-walk (k-subst inner (k-made-map bs args parse-d))
                                   (k-made-drop args (k-length bs)) s path parse-d))))
        (ty-subr (e ps r cv sp)
          (cond ((null? ps) (k-made-walk r args s path parse-d))
                ((null? args) (k-made-done t s path))
                ((< (k-length args) (k-length ps))
                 (k-sfail (k-made-count path "a procedure of " (k-length ps) " parameter(s)" args)
                          s))
                (else (k-made-walk (k-made-params r args path) (k-made-drop args (k-length ps))
                                   s path parse-d))))
        (else y (if (null? args)
                    (k-made-done t s path)
                    (k-sfail (k-cat5 "what `" path "` makes is a " (k-show-ty t) ", given no more")
                             s)))))))
(define k-made-count (->* (string string int string k-syns) string)
  (lambda (path what n of args)
    (k-cat5 (k-cat3 "`" path "` makes ") (k-cat3 what (int->string n) of) ", and "
            (int->string (k-length args)) " are given")))
;; `t`, all arguments taken: a module's type, or refused.
(define k-made-done (->* (int syn string) int)
  (lambda (t s path)
    (tagcase (k-get t)
      (ty-module (abs ds vs) t)
      (else y (k-sfail (k-cat5 "what `" path "` makes, given these, is a " (k-show-ty t)
                               ", not a module")
                       s)))))
;; A `poly`'s binders `bs`, each the description of `args` it is given.
(define k-made-map (->* (k-binders k-syns k-desc-reader) k-map)
  (lambda (bs args parse-d)
    (if (null? bs)
        nil
        (let* ((v (extract (car bs) 1)) (k (extract (car bs) 2)) (d (parse-d (car args))))
          (if (k-made-fits? d k)
              (cons (cons v d) (k-made-map (cdr bs) (cdr args) parse-d))
              (k-sfail (k-cat4 (k-quote (§symbol->string (k-dvar-name v))) " is bound as a "
                               (k-kind-word k) ", and the description given is not one")
                       (car args)))))))
;; Whether description `d` is of kind `k` (`k-desc-of-kind?`, which comes
;; after this; a function's own kind not compared).
(define k-made-fits? (->* (k-desc int) bool)
  (lambda (d k)
    (tagcase d
      (dr (r) (or (= k 0) (and (= k 3) (k-place? r))))
      (de (e) (= k 1))
      (dt (t) (or (= k 2) (= k 4) (= k 8) (and (= k 7) (k-is-flat? t))))
      (dz (z) (= k 5))
      (dc (c) (= k 6))
      (df (f) (k-arrow-kind? k)))))
;; Result `r` of a procedure given `args`: each `(select $k x)` in it the
;; type `x` of the module the `k`th names.
(define k-made-params (->* (int k-syns string) int)
  (lambda (r args path)
    (let ((out (the (ref k-paths-given @t) (new nil))) (outer (get k-param-map)))
      (begin (let ((seen (k-new-seen)))
               (begin (k-made-sels r seen args path out) (k-seen-done! seen)))
             (set k-param-map (get out))
             (let ((t (k-subst r nil))) (begin (set k-param-map outer) t))))))
(define k-made-sels (->* (int k-seen k-syns string (ref k-paths-given @t)) unit)
  (lambda (t seen args path out)
    (let ((t (k-resolve t)))
      (if (k-seen? seen t)
          #u
          (tagcase (k-get t)
            ;; A member's, by the path from the argument (`k-path-named`).
            (ty-param (k n p)
              (let ((m (k-nth args k)))
                (if (syn-symbol? m)
                    (set out (cons (product (1 k) (2 n) (3 p)
                                            (4 (k-ty-new
                                                (ty-select (k-path-named (syn-head m) p) n))))
                                   (get out)))
                    (k-sfail (k-cat5 "argument " (int->string (+ k 1))
                                     " is a module the types `" path
                                     "` makes depend on: give it by name")
                             m))))
            (else y (k-made-sels-each (k-ty-kids t) seen args path out)))))))
(define k-made-sels-each (->* (k-ids k-seen k-syns string (ref k-paths-given @t)) unit)
  (lambda (ts seen args path out)
    (if (null? ts)
        #u
        (begin (k-made-sels (car ts) seen args path out)
               (k-made-sels-each (cdr ts) seen args path out)))))
;; `(restrict T name …)`, `items`, `T` read by `parse-type`: module type `T`
;; with only the values, types and effects named. It drops names, not types:
;; an abstract type not named that a type kept mentions stays, unnamed,
;; `§hidden:t` (`restricted`).
(define k-restrict-by (->* (syn k-syns k-type-reader) int)
  (lambda (s items parse-type)
    (if (< (k-length items) 2)
        (k-sfail "`(restrict module-type name …)`" s)
        (let ((t (parse-type (k-nth items 1))))
          (tagcase (k-get (k-resolve t))
            (ty-module (abs ds vs)
              (let* ((names (k-kept-names (k-made-drop items 2) abs ds vs))
                     (ds2 (k-parts-named ds names))
                     (vs2 (k-vals-kept vs names)))
                (k-ty-new (ty-module (k-abs-kept abs names (append ds2 vs2)) ds2 vs2))))
            (else y (k-sfail (k-cat3 "`restrict` restricts a module's type, and this is a "
                                     (k-show-ty t) "")
                             s)))))))
;; The values `vs` of a module type that `restrict` keeps: those named in
;; `names`, and, unnamed, `§hidden:x`, each left out that one kept names, or
;; one so kept does (a dependent module type's, `ty-member`), so that what
;; is kept means what it meant; each member named by its place among those
;; kept. As `Parser::vals_kept`.
(define k-vals-kept (->* (k-parts k-names) k-parts)
  (lambda (vs names)
    (let* ((at (k-kept-closure vs (k-kept-at vs names 0)))
           (found (k-member-sels-in (k-types-at vs at 0))))
      (k-vals-kept-from vs names at (k-renumbered found at vs) 0))))
;; The positions of `vs` named in `names`, from `i`.
(define k-kept-at (->* (k-parts k-names int) k-ids)
  (lambda (vs names i)
    (cond ((null? vs) nil)
          ((k-has-name? names (extract (car vs) 1)) (cons i (k-kept-at (cdr vs) names (+ i 1))))
          (else (k-kept-at (cdr vs) names (+ i 1))))))
;; `at`, and each member the types at `at` name, until there are no more.
(define k-kept-closure (->* (k-parts k-ids) k-ids)
  (lambda (vs at)
    (let ((more (k-sels-not-at (k-member-sels-in (k-types-at vs at 0)) at)))
      (if (null? more) at (k-kept-closure vs (append more at))))))
(define k-sels-not-at (->* (k-params-given k-ids) k-ids)
  (lambda (gs at)
    (if (null? gs)
        nil
        (let ((k (extract (car gs) 1)) (rest (k-sels-not-at (cdr gs) at)))
          (if (or (k-has-id? at k) (k-has-id? rest k)) rest (cons k rest))))))
;; The types of `vs` at positions `at`, from `i`.
(define k-types-at (->* (k-parts k-ids int) k-ids)
  (lambda (vs at i)
    (cond ((null? vs) nil)
          ((k-has-id? at i) (cons (extract (car vs) 2) (k-types-at (cdr vs) at (+ i 1))))
          (else (k-types-at (cdr vs) at (+ i 1))))))
;; Each of `found`, `(k, n)`, as the member at `k`'s place among `at`.
(define k-renumbered (->* (k-params-given k-ids k-parts) k-params-given)
  (lambda (found at vs)
    (if (null? found)
        nil
        (let* ((k (extract (car found) 1)) (n (extract (car found) 2))
               (t (k-ty-new (ty-member (k-ids-below at k) (extract (k-nth vs k) 1) n))))
          (cons (product (1 k) (2 n) (3 t)) (k-renumbered (cdr found) at vs))))))
(define k-ids-below (->* (k-ids int) int)
  (lambda (at k)
    (cond ((null? at) 0)
          ((< (car at) k) (+ 1 (k-ids-below (cdr at) k)))
          (else (k-ids-below (cdr at) k)))))
(define k-vals-kept-from (->* (k-parts k-names k-ids k-params-given int) k-parts)
  (lambda (vs names at given i)
    (cond ((null? vs) nil)
          ((k-has-id? at i)
           (let* ((n (extract (car vs) 1))
                  (m (if (k-has-name? names n)
                         n
                         (§string->symbol (string-append "§hidden:" (§symbol->string n))))))
             (cons (product (1 m) (2 (k-instantiate-members (extract (car vs) 2) given)))
                   (k-vals-kept-from (cdr vs) names at given (+ i 1)))))
          (else (k-vals-kept-from (cdr vs) names at given (+ i 1))))))
;; The names `ns` written, each one the module gives; refused if not.
(define k-kept-names (->* (k-syns k-parts k-parts k-parts) k-names)
  (lambda (ns abs ds vs)
    (if (null? ns)
        nil
        (let* ((n (car ns)) (typed (k-type-kept n)))
          (cond
            ((syn-symbol? n)
             (let ((m (syn-head n)))
               (if (or (k-made-has? abs m) (k-made-has? ds m) (k-made-has? vs m))
                   (cons m (k-kept-names (cdr ns) abs ds vs))
                   (k-sfail (k-cat3 "the module gives no `" (§symbol->string m) "`") n))))
            ;; A type's spelt as `import` spells it, `(type t)` (Heist's
            ;; should-work note, entry 20).
            ((not (null? typed))
             (let ((m (syn-head (car typed))))
               (if (or (k-made-has? abs m) (k-made-has? ds m))
                   (cons m (k-kept-names (cdr ns) abs ds vs))
                   (k-sfail (k-cat3 "the module gives no type `" (§symbol->string m) "`") n))))
            (else (k-sfail "`restrict` keeps names: `x`, or a type's `(type t)`" n)))))))
;; `x` of `(type x)`, `x` a name, in a list of one; none if `n` is not so.
(define k-type-kept (->* (syn) k-syns)
  (lambda (n)
    (tagcase n
      (lst (items d a b xpn)
        (if (and (= (k-length items) 2) (syn-symbol? (car items))
                 (symbol=? (syn-head (car items)) 'type) (syn-symbol? (car (cdr items))))
            (cdr items)
            nil))
      (else y nil))))
(define k-made-has? (->* (k-parts symbol) bool)
  (lambda (ps n)
    (and (not (null? ps)) (or (symbol=? (extract (car ps) 1) n) (k-made-has? (cdr ps) n)))))
;; Each of `found` from a parameter (of `names`, typed `tys`) whose module
;; type gives no type `x`: refused at `s`, where it is read (`TODO.md` §135).
(define k-param-selects-given (->* (k-selects k-names k-ids syn) unit)
  (lambda (found names tys s)
    (if (pair? found)
        (let* ((m (extract (car found) 1)) (x (extract (car found) 2)) (rp (k-path-steps m))
               (k (k-name-last names (extract rp 1) 0))
               (mt (if (and (>= k 0) (< k (k-length tys)))
                       (k-member-type-at (k-resolve (k-nth tys k)) (extract rp 2))
                       -1)))
          (begin (tagcase (if (< mt 0) (ty-void) (k-get (k-resolve mt)))
                   (ty-module (abs ds vs)
                     (if (or (k-made-has? abs x) (k-made-has? ds x)) #u
                         (k-sfail (k-cat5 "`" (k-module-path-shown m) "` has no type `"
                                          (§symbol->string x) "`") s)))
                   (else y #u))
                 (k-param-selects-given (cdr found) names tys s)))
        #u)))
;; Of `found`, those that select from a value of `vs` (oldest first), a
;; `moduleof`'s earlier member: each as `(ty-member k x n)`, the member a
;; module that gives a type `n` (`docs/research/dependent-moduleof.md`). As
;; `Checker::select_members`.
(define k-member-selects (->* (k-selects k-parts syn) k-selects)
  (lambda (found vs s)
    (if (null? found)
        nil
        (let* ((m (extract (car found) 1)) (x (extract (car found) 2))
               (k (k-part-position vs m 0))
               (rest (k-member-selects (cdr found) vs s)))
          (if (< k 0)
              rest
              (begin (k-member-gives (extract (k-nth vs k) 2) m x s)
                     (the k-selects
                          (cons (product (1 m) (2 x) (3 (k-ty-new (ty-member k m x)))) rest))))))))
(define k-member-gives (->* (int symbol symbol syn) unit)
  (lambda (mt m x s)
    (tagcase (k-get (k-resolve mt))
      (ty-module (abs ds vs)
        (if (or (k-made-has? abs x) (k-made-has? ds x)) #u (k-member-refused m x s)))
      (else y (k-member-refused m x s)))))
(define k-member-refused (->* (symbol symbol syn) unit)
  (lambda (m x s)
    (k-sfail (string-append
              (k-cat5 "`" (§symbol->string m) "` gives no type `" (§symbol->string x) "`")
              ": a member's type names an earlier member's types")
             s)))
;; Those of `ps` named among `names`.
(define k-parts-named (->* (k-parts k-names) k-parts)
  (lambda (ps names)
    (cond ((null? ps) nil)
          ((k-has-name? names (extract (car ps) 1))
           (cons (car ps) (k-parts-named (cdr ps) names)))
          (else (k-parts-named (cdr ps) names)))))
;; The abstract types `abs` kept: those named, and, unnamed, those a type of
;; `kept` mentions.
(define k-abs-kept (->* (k-parts k-names k-parts) k-parts)
  (lambda (abs names kept)
    (if (null? abs)
        nil
        (let* ((n (extract (car abs) 1)) (v (extract (car abs) 2))
               (rest (k-abs-kept (cdr abs) names kept)))
          (cond ((k-has-name? names n) (cons (car abs) rest))
                ((k-parts-mention? kept v)
                 (cons (product (1 (§string->symbol (string-append "§hidden:" (§symbol->string n))))
                                (2 v))
                       rest))
                (else rest))))))
(define k-parts-mention? (->* (k-parts int) bool)
  (lambda (ps v)
    (and (not (null? ps))
         (or (let* ((seen (k-new-seen)) (m (k-made-mentions? (extract (car ps) 2) v seen)))
               (begin (k-seen-done! seen) m))
             (k-parts-mention? (cdr ps) v)))))
;; Whether `t` mentions variable `v`.
(define k-made-mentions? (->* (int int k-seen) bool)
  (lambda (t v seen)
    (let ((t (k-resolve t)))
      (and (not (k-seen? seen t))
           (tagcase (k-get t)
             (ty-var (w) (= w v))
             (else y (k-made-mentions-any? (k-ty-kids t) v seen)))))))
(define k-made-mentions-any? (->* (k-ids int k-seen) bool)
  (lambda (ts v seen)
    (and (not (null? ts))
         (or (k-made-mentions? (car ts) v seen) (k-made-mentions-any? (cdr ts) v seen)))))
)))
