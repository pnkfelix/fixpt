;;; The checker, in FX-26: `define-generative`, read, its parameters' variance
;;; checked. Part of the checker, `check-types.fx` first (moved out of
;;; `check-syntax.fx`, 2026-10-04).

;;; ------------------------------------------------------------ polarity

;; Its types, those it uses of the files before it, and the signatures of
;; what it is given.
;; Its types (`check-generative-types.fx`), loaded before the module so that they are not
;; among its values; the module names what it uses of them.
(let* ((check-generative-types (load-module "fx26:check-generative-types.fx"))
       (check-types-types (load-module "fx26:check-types-types.fx"))
       (check-read-types (load-module "fx26:check-read-types.fx"))
       (eager-reader-types ((proj (load-module "fx26:eager-reader-types.fx") @s @e @m @c)))
       (parser-types ((proj (load-module "fx26:parser-types.fx") @s @e @m @c @p)))
       (check-holds-types (load-module "fx26:check-holds-types.fx"))
       (check-env-types (load-module "fx26:check-env-types.fx"))
       (check-print-types (load-module "fx26:check-print-types.fx"))
       (check-print-parts-types (load-module "fx26:check-print-parts-types.fx"))
       (check-read-descs-types (load-module "fx26:check-read-descs-types.fx"))
       (reader-types (load-module "fx26:reader-types.fx")))
  ;; What it is given: the modules of the files before it that it uses.
  (lambda ((check-types (select check-types-types check-types-sig))
           (check-holds (select check-holds-types check-holds-sig))
           (check-env (select check-env-types check-env-sig))
           (check-print (select check-print-types check-print-sig))
           (check-read (select check-read-types check-read-sig))
           (check-read-descs (select check-read-descs-types check-read-descs-sig))
           (parser (select reader-types parser-sig))
           (check-print-parts (select check-print-parts-types check-print-parts-sig)))
    (module
(hide (include check-generative-types) (include check-types-types) (include check-read-types)
      (include eager-reader-types) (include parser-types))
;; The types it uses of the files before it.
;; What it uses of the modules it is given: all of each, hidden.
(hide (include check-types) (include check-holds) (include check-env) (include check-print-parts)
      (include check-print) (include check-read) (include check-read-descs) (include parser))

;; Where, in a generative type's representation, each of its parameters
;; appears: covariantly, contravariantly, or both (moved out of
;; `check-print.fx`, 2026-10-04).
(define k-pol-seen? (->* ((listof (pairof int int @t) acyclic) int int) bool)
  (lambda (xs t at)
    (and (not (null? xs))
         (or (and (= (car (car xs)) t) (= (cdr (car xs)) at)) (k-pol-seen? (cdr xs) t at)))))
(define-rec
  (k-polarity (->* (int int int k-seen-pol k-pols-found) unit)
    (lambda (t v at seen found)
      (let ((t (k-resolve t)))
        (if (k-pol-seen? (get seen) t at)
            #u
            (letrec ((push (subr kstate (int) unit) (lambda (p) (set found (cons p (get found)))))
                     (reg (subr kstate (k-region) unit)
                          (lambda (r) (if (k-reg-is? r v) (push 2) #u)))
                     (eff (subr (maxeff kstate spin) (k-eff int) unit)
                          (lambda (e p)
                            (begin (if (k-eff-var? e v) (push p) #u)
                                   (if (k-eff-region-var? e v) (push 2) #u)
                                   ;; In an effect function applied: either way.
                                   (if (k-eff-app-var? e v) (push 2) #u))))
                     (go (subr (maxeff kstate spin) (int int) unit)
                         (lambda (x p) (k-polarity x v p seen found)))
                     (gos (subr (maxeff kstate spin) (k-ids int) unit)
                          (lambda (xs p) (k-polarities xs v p seen found))))
              (begin
                (set seen (cons (cons t at) (get seen)))
                (tagcase (k-get t)
                  (ty-var (x) (if (= x v) (push at) #u))
                  (ty-subr (e ps r cv spc) (begin (eff e at) (gos ps (k-flip at)) (go r at)))
                  (ty-poly (bs body) (go body at))
                  (ty-ref (a r) (begin (reg r) (go a 2)))
                  (ty-array (a nz r) (begin (reg r) (go a 2)))
                  (ty-icell (a r) (begin (reg r) (go a 2)))
                  (ty-markkey (a r) (begin (reg r) (go a 2)))
                  (ty-pair (a b r nl)
                    (let ((p (if (k-frozen? r) at 2))) (begin (reg r) (go a p) (go b p))))
                  (ty-bloblet (fs r)
                    (let ((z (tagcase r (r-frozen (p0 f0) #t) (else y0 #f))))
                      (begin (reg r) (gos fs (if z at 2)))))
                  (ty-product (ps prg) (begin (reg prg) (k-polarity-parts ps v at seen found)))
                  (ty-sum (ps prg) (begin (reg prg) (k-polarity-parts ps v at seen found)))
                  ;; Immutable, as a sum: covariant in its members.
                  (ty-union (ms) (gos ms at))
                  (ty-allof (ms) (gos ms at))
                  (ty-tag (a h e r) (begin (reg r) (eff e 2) (go a 2) (go h 2)))
                  (ty-comp (a h e r once) (begin (reg r) (eff e 2) (go a 2) (go h 2)))
                  (ty-place (r) (reg r))
                  (ty-named (g ds) (k-polarity-descs ds (extract (k-gen-of g) 3) v at seen found))
                  (ty-nlist (e z r) (begin (reg r) (go e at)))
                  ;; What a description function is given, it may use either way.
                  (ty-app (g ds)
                    (begin (tagcase (k-get g) (ty-var (x) (if (= x v) (push 2) #u)) (else z #u))
                           (k-polarity-funs ds v seen found)))
                  (else y #u))))))))
  (k-polarities (->* (k-ids int int k-seen-pol k-pols-found) unit)
    (lambda (ts v at seen found)
      (if (null? ts)
          #u
          (begin (k-polarity (car ts) v at seen found) (k-polarities (cdr ts) v at seen found)))))
  (k-polarity-parts (->* (k-parts int int k-seen-pol k-pols-found) unit)
    (lambda (ps v at seen found)
      (if (null? ps)
          #u
          (begin (k-polarity (extract (car ps) 2) v at seen found)
                 (k-polarity-parts (cdr ps) v at seen found)))))
  (k-polarity-descs (->* (k-descs k-ids int int k-seen-pol k-pols-found) unit)
    (lambda (ds ws v at seen found)
      (if (null? ds)
          #u
          (let* ((w (car ws))
                 (p (cond ((or (= w 2) (= at 2)) 2) ((= w 0) at) (else (k-flip at)))))
            (begin
              (tagcase (car ds)
                (dt (x) (k-polarity x v p seen found))
                (dr (r) (if (k-reg-is? r v) (set found (cons 2 (get found))) #u))
                (de (e) (begin (if (k-eff-var? e v) (set found (cons p (get found))) #u)
                               (if (k-eff-region-var? e v) (set found (cons 2 (get found))) #u)))
                (dz (z) #u)
                (dc (c) #u)
                (df (f) (k-polarity-fun (car ds) v seen found)))
              (k-polarity-descs (cdr ds) (cdr ws) v at seen found))))))
    ;; `v` anywhere in description `d`, given to a description function,
    ;; which may use what it is given either way: invariantly.
    (k-polarity-fun (->* (k-desc int k-seen-pol k-pols-found) unit)
      (lambda (d v seen found)
        (begin
          (k-polarities (k-d-types d) v 2 seen found)
          (if (or (k-regions-name? (k-d-regions d) v)
                  (k-effs-name? (k-d-effects d) v)
                  (tagcase d (df (f) (k-type-is-var? f v)) (else z #f)))
              (set found (cons 2 (get found)))
              #u))))
    (k-polarity-funs (->* (k-descs int k-seen-pol k-pols-found) unit)
      (lambda (ds v seen found)
        (if (null? ds)
            #u
            (begin (k-polarity-fun (car ds) v seen found)
                   (k-polarity-funs (cdr ds) v seen found))))))

;;; ------------------------------------------------------------ define-generative

(define k-all-ints? (->* (k-ids int) bool)
  (lambda (xs n) (or (null? xs) (and (= (car xs) n) (k-all-ints? (cdr xs) n)))))
;; What parameter `v`, declared of variance `want`, says when it occurs
;; where it may not in generative type `name`.
(define k-variance-message (->* (int int symbol) string)
  (lambda (v want name)
    (k-cat4 (k-quote (k-dvar-string v)) " is declared "
            (if (= want 0) "covariant (+)" "contravariant (-)")
            (k-cat3 " in " (k-quote (§symbol->string name)) ", but occurs where it may not"))))
;; Whether parameter `v` of `gen`, declared of variance `want` (0 or 1),
;; occurs in its representation only so.
(define k-check-param-variance (->* (k-gen int int syn) unit)
  (lambda (gen v want s)
    (let ((found (the k-pols-found (new nil))))
      (begin
        (k-polarity (extract gen 4) v 0 (the k-seen-pol (new nil)) found)
        (if (k-all-ints? (get found) want)
            #u
            (k-sfail (k-variance-message v want (extract gen 1)) s))))))
;; Whether the `g`th generative type's representation bears out the variance
;; declared for its parameters.
(define k-check-variance (->* (int syn) unit)
  (lambda (g s)
    (let ((gen (k-gen-of g)))
      (letrec ((each (subr (maxeff checks spin) (k-binders k-ids) unit)
                     (lambda (bs vs)
                       (if (null? bs)
                           #u
                           (let ((v (extract (car bs) 1)) (want (car vs)))
                             (begin
                               (if (= want 2) #u (k-check-param-variance gen v want s))
                               (each (cdr bs) (cdr vs))))))))
        (each (extract gen 2) (extract gen 3))))))
;; `(define-generative (name (param kind [+|-]) …) rep)`, or with no
;; parameters `(define-generative name rep)`: a new type, equal only to
;; itself, converted by `up-name` and `down-name`.
;; A parameter's variance, from its items `(name kind [+|-])`: 0
;; covariant, 1 contravariant, 2 invariant (none given).
(define k-parse-variance (->* (k-syns syn) int)
  (lambda (items p)
    (let ((n (k-length items)))
      (case n ((2) 2)
              ((3)
               (let ((x (k-nth items 2)))
                 (cond ((and (syn-symbol? x) (string=? (syn-name x) "+")) 0)
                       ((and (syn-symbol? x) (string=? (syn-name x) "-")) 1)
                       (else (k-sfail "a parameter's variance is `+` or `-`" x)))))
              (else
               (k-sfail "a parameter is `(name kind)`, `(name kind +)` or `(name kind -)`" p))))))
;; A region or place parameter `p` of kind `kind` must be invariant
;; (`v` 2): it names where data is.
(define k-check-invariant (->* (int int syn) unit)
  (lambda (v kind p)
    (cond ((and (not (= v 2)) (or (= kind 0) (= kind 3)))
           (k-sfail "a region or place parameter is invariant: it names where data is" p))
          ((and (not (= v 2)) (k-arrow-kind? kind))
           (k-sfail "a description function parameter is invariant" p))
          (else #u))))
(define k-gen-params (->* (k-syns int) (productof (1 k-binders) (2 k-ids)))
  (lambda (ps depth)
    (if (null? ps)
        (product (1 (the k-binders nil)) (2 (the k-ids nil)))
        (let* ((p (car ps))
               (items (k-items p "a parameter"))
               (v (k-parse-variance items p))
               (name (k-name-of (car items) "a parameter's name"))
               (kind (k-parse-kind (k-nth items 1)))
               (checked (k-check-invariant v kind p))
               (dv (k-new-dvar-of name kind))
               (pushed (k-push-desc name (ds-var dv kind)))
               (rest (k-gen-params (cdr ps) depth)))
          (product (1 (the k-binders (cons (product (1 dv) (2 kind)) (extract rest 1))))
                   (2 (the k-ids (cons v (extract rest 2)))))))))
;; A generative type's name's syntax, of its head: the head, or its first.
(define k-gen-name-syn (->* (syn) syn)
  (lambda (head)
    (tagcase head (lst (items d a b xpn) (if (null? items) head (car items))) (else x head))))
;; New types made together, each a head and a representation, any naming any (`TODO.md` §374).
;; Every name is made before any representation is read, and what is asked of a representation,
;; that it bears out its parameters' variances and ties no knot, is asked once all are known: asked
;; sooner, it would be of a type not made yet, which says nothing.
(define k-define-generatives (->* (k-syns k-syns) k-names)
  (lambda (heads reps)
    (let ((saved (get k-dscope)) (first (get k-ngens)))
      (letrec
          ((make (subr (maxeff checks spin) (k-syns) k-names)
             (lambda (hs)
               (if (null? hs)
                   nil
                   (let* ((name-syn (k-gen-name-syn (car hs)))
                          (name (k-name-of name-syn "a generative type's name"))
                          (ps (if (syn-symbol? (car hs))
                                  (the k-syns nil)
                                  (cdr (k-items (car hs) "a generative type's name"))))
                          (params (k-gen-params ps 0))
                          (restored (set k-dscope saved))
                          (gen (product (1 name) (2 (extract params 1)) (3 (extract params 2))
                                        (4 (k-slot)))))
                     (begin
                       (set k-gens (cons gen (get k-gens)))
                       (set k-ngens (+ (get k-ngens) 1))
                       (cons name (make (cdr hs))))))))
           ;; Each name in scope, in every representation and after.
           (name-each (subr checks (k-names int) unit)
             (lambda (ns g)
               (if (null? ns)
                   #u
                   (begin (k-push-desc (car ns) (ds-gen g)) (name-each (cdr ns) (+ g 1))))))
           ;; Its parameters, but one of its own name, which is the type.
           (bind (subr checks (k-binders symbol) unit)
             (lambda (bs name)
               (if (null? bs)
                   #u
                   (let* ((v (extract (car bs) 1)) (n (k-dvar-name v)))
                     (begin
                       (if (symbol=? n name) #u (k-push-desc n (ds-var v (extract (car bs) 2))))
                       (bind (cdr bs) name))))))
           (read (subr (maxeff checks spin) (k-syns int) k-ids)
             (lambda (rs g)
               (if (null? rs)
                   nil
                   (let* ((inner (get k-dscope)) (gen (k-gen-of g))
                          (bound (bind (extract gen 2) (extract gen 1)))
                          (t (k-parse-type (car rs)))
                          (restored (set k-dscope inner)))
                     (cons t (read (cdr rs) (+ g 1)))))))
           (fill (subr checks (k-ids int) unit)
             (lambda (ts g)
               (if (null? ts)
                   #u
                   (begin (k-set-link (extract (k-gen-of g) 4) (car ts))
                          (fill (cdr ts) (+ g 1))))))
           (ask (subr (maxeff checks spin) (k-ids k-syns int) unit)
             (lambda (ts rs g)
               (if (null? ts)
                   #u
                   (begin
                     (k-check-variance g (car rs))
                     (k-no-knot (car ts) (syn-start (car rs)) (syn-end (car rs)))
                     (ask (cdr ts) (cdr rs) (+ g 1)))))))
        (let* ((names (make heads)) (named (name-each names first)) (ts (read reps first)))
          (begin (fill ts first) (ask ts reps first) names))))))
;; The `g`th generative type's representation, read before any module was
;; bound, now that a conversion, written at `s`, is defined, and with it all
;; its form follows: `found`, what a module's type gives it (`(select m t)`)
;; found; and what was asked of it asked again, as of a `select` it says
;; nothing. As Rust's `Checker::settle_generative`.
(define k-settle-generative (->* (int int syn) unit)
  (lambda (g found0 s)
    (let ((slot (extract (k-gen-of g) 4)) (found (k-resolve found0)))
      (begin
        (if (= found (k-resolve slot)) #u (k-set-link slot found))
        (k-check-variance g s)
        (k-no-knot found (syn-start s) (syn-end s))))))
(define k-define-generative (->* (syn syn) symbol)
  (lambda (head rep)
    (car (k-define-generatives (the k-syns (cons head nil)) (the k-syns (cons rep nil))))))
;; `(define-datatypes #:generative …)`'s types, its members `ms`, `(head rep word …)` each
;; (`parser-datatypes.fx`): each noted a datatype; the conversions and constructors its words
;; name, which follow, see inside it. What a `#:witness` names is one of its constructors.
(define k-define-datatypes (->* (k-syns) unit)
  (lambda (ms)
    (let ((first (get k-ngens)))
      (letrec
          ((part (subr (maxeff checks spin) (k-syns int) k-syns)
             (lambda (ms i)
               (if (null? ms)
                   nil
                   (cons (k-nth (k-items (car ms) "a datatype") i) (part (cdr ms) i)))))
           ;; The names after a word, noted: a conversion's, or, if `makes`, the constructors'.
           (words (subr (maxeff checks spin) (k-syns bool int) unit)
             (lambda (xs makes g)
               (cond ((null? xs) #u)
                     ((k-word-of? (car xs) 'witness) (words (cdr (cdr xs)) #f g))
                     ((not (syn-symbol? (car xs))) (words (cdr xs) (k-word-of? (car xs) 'makes) g))
                     (else
                      (let ((into (if makes k-makers k-inside))
                            (n (§string->symbol (syn-name (car xs)))))
                        (begin (set into (cons (cons n g) (get into)))
                               (words (cdr xs) makes g)))))))
           (note (subr (maxeff checks spin) (k-syns int) unit)
             (lambda (ms g)
               (if (null? ms)
                   #u
                   (begin (set k-gen-datatypes (cons g (get k-gen-datatypes)))
                          (words (cdr (cdr (k-items (car ms) "a datatype"))) #f g)
                          (note (cdr ms) (+ g 1)))))))
        (let ((names (k-define-generatives (part ms 0) (part ms 1)))) (note ms first))))))
(define k-word-of? (->* (syn symbol) bool)
  (lambda (s w)
    (tagcase s (atom (d a b x) (and (keyword? d) (symbol=? (keyword->symbol d) w)))
             (else y #f)))))))
