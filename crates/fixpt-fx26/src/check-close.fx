;;; The checker, in FX-26: what synthesis needs of regions that close, of
;;; writes, and of frozen data. Part of the checker, `check-types.fx` first
;;; (moved out of `check-infer.fx`, 2026-10-04).

;;; ------------------------------------------------------------ synthesis

;; Its types, those it uses of the files before it, and the signatures of
;; what it is given.
(let* ((check-types-types (load-module "fx26:check-types-types.fx"))
       (check-env-types (load-module "fx26:check-env-types.fx"))
       (check-subst-types (load-module "fx26:check-subst-types.fx"))
       (check-effects-types (load-module "fx26:check-effects-types.fx"))
       (check-holds-types (load-module "fx26:check-holds-types.fx"))
       (check-resolve-types (load-module "fx26:check-resolve-types.fx"))
       (check-mask-types (load-module "fx26:check-mask-types.fx"))
       (check-calls-types (load-module "fx26:check-calls-types.fx"))
       (check-print-types (load-module "fx26:check-print-types.fx"))
       (check-print-parts-types (load-module "fx26:check-print-parts-types.fx")))
  ;; What it is given: the modules of the files before it that it uses.
  (lambda ((check-types (select check-types-types check-types-sig))
           (check-effects (select check-effects-types check-effects-sig))
           (check-holds (select check-holds-types check-holds-sig))
           (check-env (select check-env-types check-env-sig))
           (check-resolve (select check-resolve-types check-resolve-sig))
           (check-mask (select check-mask-types check-mask-sig))
           (check-calls (select check-calls-types check-calls-sig))
           (check-print (select check-print-types check-print-sig))
           (check-subst (select check-subst-types check-subst-sig))
           (check-print-parts (select check-print-parts-types check-print-parts-sig)))
    (module

;; The types it uses of the files before it.
(hide (include check-types-types) (include check-env-types) (include check-subst-types))
;; What it uses of the modules it is given: all of each, hidden.
(hide (include check-types) (include check-effects) (include check-holds) (include check-env)
      (include check-resolve) (include check-mask) (include check-calls)
      (include check-print-parts) (include check-print) (include check-subst))

;; `(letrena r …)`'s or `(letreap r …)`'s body, of type `t` and effect `e`,
;; closed: its value
;; may not mention `r`, and no continuation captured in it may outlive it;
;; what it does to `r` is masked, as nothing outside can name `r`.
(define k-close-region (->* (kx string int int k-eff int int) k-te)
  (lambda (x form r t e a b)
    (let ((name (k-cat3 form " " (§symbol->string (k-dvar-name r)))))
      (if (k-has-region-in? (k-regions-in t) (r-var r))
          (k-fail (k-cat4 "the value of `" name "` would outlive its region: its type is "
                          (k-show-ty t))
                  a b)
          (let ((masked (k-mask x e t)))
            (if (k-has-comefrom? masked)
                (k-fail (k-cat4 "a continuation captured in `" name
                                "` could outlive its region: its effect is "
                                (k-show-effect masked))
                        a b)
                (k-te t masked)))))))

;; Whether atom `a` writes region `r`: a write, or an I-cell's fill.
(define k-atom-writes? (->* (k-atom k-region) bool)
  (lambda (a r)
    (tagcase a (a-write (x) (k-region=? x r)) (a-init (x) (k-region=? x r)) (else y #f))))
;; Whether an effect writes region `r`.
(define k-eff-writes? (->* (k-eff k-region) bool)
  (lambda (e r)
    (and (not (null? e))
         (or (k-atom-writes? (car e) r)
             (k-eff-writes? (cdr e) r)))))
;; A generative type's representation writing one of its parameters writes
;; whatever it was given: cautiously, any region given any. Whether some
;; effect in a walk wrote a parameter, and whether some generative type was
;; given the region.
(define k-wrote-param (ref bool @t) (new #f))
(define k-given (ref bool @t) (new #f))
(define k-eff-writes-param? (->* (k-eff) bool)
  (lambda (e)
    (and (not (null? e))
         (or (tagcase (car e)
               (a-write (x) (k-gen-region? x))
               (a-init (x) (k-gen-region? x))
               (a-var (v) (k-gen-param? v))
               (else y #f))
             (k-eff-writes-param? (cdr e))))))
(define k-eff-writes-noting? (->* (k-eff k-region) bool)
  (lambda (e r)
    (begin
      (if (k-eff-writes-param? e) (set k-wrote-param #t) #u)
      (k-eff-writes? e r))))
;; Whether description `d` writes `r`: is it, writes it, or is a function
;; whose body does.
(define k-d-writes? (->* (k-desc k-region) bool)
  (lambda (d r)
    (tagcase d
      (dr (x) (k-region=? x r))
      (de (e) (k-eff-writes? e r))
      (df (f) (tagcase (k-get f) (ty-lam (bs body) (k-d-writes? body r)) (else y #f)))
      (else y #f))))
;; Whether any of `ds` writes `r`.
(define k-ds-write? (->* (k-descs k-region) bool)
  (lambda (ds r) (and (not (null? ds)) (or (k-d-writes? (car ds) r) (k-ds-write? (cdr ds) r)))))
(define k-note-given (->* (k-descs k-region) unit)
  (lambda (ds r) (if (k-ds-write? ds r) (set k-given #t) #u)))
;; Whether a latent effect anywhere in `t` writes `r`: what a `letfreeze`'s
;; value may not do to its region.
(define-rec
  (k-writes-in (->* (int k-region int) bool)
    (lambda (t r seen)
      (let ((t (k-resolve t)))
        (if (k-visit? t seen)
            #f
            (tagcase (k-get t)
              (ty-subr (e ps x cv spc)
                (or (k-eff-writes-noting? e r) (k-writes-list ps r seen) (k-writes-in x r seen)))
              (ty-tag (a h e x)
                (or (k-eff-writes-noting? e r) (k-writes-in a r seen) (k-writes-in h r seen)))
              (ty-comp (b a e x once)
                (or (k-eff-writes-noting? e r) (k-writes-in a r seen) (k-writes-in b r seen)))
              (ty-poly (bs body) (k-writes-in body r seen))
              (ty-ref (a x) (k-writes-in a r seen))
              (ty-array (a nz x) (k-writes-in a r seen))
              (ty-icell (a x) (k-writes-in a r seen))
              (ty-markkey (a x) (k-writes-in a r seen))
              (ty-pair (a b x nl) (or (k-writes-in a r seen) (k-writes-in b r seen)))
              (ty-bloblet (fs x) (k-writes-list fs r seen))
              (ty-product (ps prg) (k-writes-parts ps r seen))
              (ty-sum (ps prg) (k-writes-parts ps r seen))
              (ty-union (ms) (k-writes-list ms r seen))
              (ty-allof (ms) (k-writes-list ms r seen))
              (ty-nlist (e z x) (k-writes-in e r seen))
              (ty-named (g ds)
                (begin (k-note-given ds r)
                       (or (k-writes-in (extract (k-gen-of g) 4) r seen)
                           (k-writes-list (k-ds-types ds) r seen))))
              ;; A description function applied, unseen: it may write
              ;; whatever it was given.
              (ty-app (f ds)
                (begin (if (k-ds-write? ds r) (begin (set k-given #t) (set k-wrote-param #t)) #u)
                       (k-writes-list (k-ds-types ds) r seen)))
              (else x #f))))))
  (k-writes-list (->* (k-ids k-region int) bool)
    (lambda (ts r seen)
      (and (not (null? ts)) (or (k-writes-in (car ts) r seen) (k-writes-list (cdr ts) r seen)))))
  (k-writes-parts (->* (k-parts k-region int) bool)
    (lambda (ps r seen)
      (and (not (null? ps))
           (or (k-writes-in (extract (car ps) 2) r seen) (k-writes-parts (cdr ps) r seen))))))

(define k-any-frozen? (->* (k-eff) bool)
  (lambda (e) (and (not (null? e)) (or (k-frozen-atom? (car e)) (k-any-frozen? (cdr e))))))
;; Whether an atom of rank `k` writes: a write, or an I-cell's fill.
(define k-writing-rank? (->* (int) bool) (lambda (k) (or (= k 1) (= k 6))))
(define k-writes-frozen? (->* (k-eff) bool)
  (lambda (e) (not (null? (k-frozen-written e)))))
;; Its first atom that writes frozen data, in a list of one; or none.
(define k-frozen-written (->* (k-eff) k-eff)
  (lambda (e)
    (cond ((null? e) nil)
          ((and (k-frozen-atom? (car e)) (k-writing-rank? (k-atom-rank (car e)))) (list (car e)))
          (else (k-frozen-written (cdr e))))))
;; Whether an atom reads, allocates or awaits data frozen in the heap,
;; which never ends: that is pure.
(define k-pure-on-const? (->* (k-atom) bool)
  (lambda (a)
    (and (k-frozen-atom? a)
         (let ((k (k-atom-rank a))) (or (= k 0) (or (= k 2) (= k 5))))
         (tagcase (k-atom-region a) (r-frozen (p f) (< p 0)) (else y #f)))))
;; `e` without its reads, allocations and awaits on `const`, which are pure.
(define k-drop-frozen (->* (k-eff) k-eff)
  (lambda (e)
    (cond ((null? e) nil)
          ;; Only data frozen in the heap, which never ends; what is done to
          ;; data frozen into a place stays, until masking removes it.
          ((k-pure-on-const? (car e)) (k-drop-frozen (cdr e)))
          (else (cons (car e) (k-drop-frozen (cdr e)))))))
;; `(tempest e …)`, code run only in tests (the Rust checker's `tempest.rs`):
;; it may read and allocate, and write regions `@tempest` and `@tempest/…`,
;; a test's own; and no other code names a variable whose type has storage at
;; one. The parser binds `§tempest`, which no program can write, around it.
(define k-tempest-may? (->* (k-atom) bool)
  (lambda (a)
    (tagcase a
      (a-read (r) #t) (a-alloc (r) #t) (a-gensym () #t)
      (a-write (r) (k-tempest-region? r)) (a-init (r) (k-tempest-region? r))
      (else y #f))))
(define k-tempest-effect (->* (k-eff int int) unit)
  (lambda (e a b)
    (cond ((null? e) #u)
          ((k-tempest-may? (car e)) (k-tempest-effect (cdr e) a b))
          (else (k-fail (string-append
                          "`tempest` code runs only in tests, so it may read, allocate, and write "
                          "regions `@tempest` and `@tempest/…` alone; this has the effect "
                          (k-show-effect (k-one (car e))))
                        a b)))))
(define k-tempest-in (->* (k-regions) k-regions)
  (lambda (rs)
    (if (or (null? rs) (k-tempest-region? (car rs))) rs (k-tempest-in (cdr rs)))))
(define k-tempest-name (->* (symbol int int) unit)
  (lambda (s a b)
    (let ((t (k-lookup s)))
      (if (< t 0)
          #u
          (let ((rs (k-tempest-in (k-storage-regions t nil))))
            (if (or (null? rs) (>= (k-lookup '§tempest) 0))
                #u
                (k-fail (k-cat5 "`" (§symbol->string s) "` holds a test's own state, at `"
                                (k-region-show (car rs)) "`, which only `tempest` code may name")
                        a b)))))))
;; Whether `x` is a `tempest`'s body, `§tempest` bound around it.
(define k-tempest-body? (->* (kx) bool)
  (lambda (x)
    (tagcase x
      (x-let (bs body a b abk abkr)
        (and (pair? bs) (symbol=? (extract (car bs) 1) '§tempest)))
      (else y #f))))
(define k-tempest-kept (->* (kx k-eff) unit)
  (lambda (x e)
    (tagcase x
      (x-let (bs body a b abk abkr) (if (k-tempest-body? x) (k-tempest-effect e a b) #u))
      ;; One that does not run is compiled as the `#u` beside it (`n-plain-fx`).
      (x-if (p c d a b abk abkr)
        (if (and (k-tempest-body? c)
                 (tagcase p (x-const (t v pa pb pk pr) (= v 0)) (else y #f)))
            (set k-extracts
                 (the k-facts (cons (product (1 (k-at-of x)) (2 (n-plain-fx))) (get k-extracts))))
            #u))
      (x-var (s a b abk abkr) (if (get k-tempests) (k-tempest-name s a b) #u))
      (else y #u))))
;; `x`'s effect `e`, noted, if it is one `x` may have.
(define k-note-effect (->* (kx k-eff) unit)
  (lambda (x e)
    (let ((kept (k-tempest-kept x e))
          (fact (product (1 (k-at-of x)) (2 (n-summary (k-summary e))))))
      (set k-effect-notes (the k-facts (cons fact (get k-effect-notes)))))))
;; `e`, the effect of `x`, with what it does to frozen data taken out; or an
;; error, if it writes it.
(define k-frozen (->* (kx k-eff) k-eff)
  (lambda (x e)
    (cond ((not (k-any-frozen? e)) e)
          ((k-writes-frozen? e)
           (k-fail (k-cat3 "this writes frozen data, whose region is `"
                           (k-region-show (k-atom-region (car (k-frozen-written e)))) "`")
                   (k-start x) (k-end x)))
          (else (let ((kept (k-drop-frozen e)))
                  (begin (k-note-waits-spun x (k-dropped-waits e kept) #t)
                         (k-waits-dropped e kept)))))))

;; A `letfreeze r`'s value, of type `t`, as it leaves: `r` made `const`,
;; unless something in it could still write `r`.
(define k-frozen-result (->* (int k-region bool int int int) int)
  (lambda (r into written t a b)
    (if (begin (set k-wrote-param #f) (set k-given #f)
               (or (k-writes-in t (r-var r) (k-new-epoch)) (and (get k-wrote-param) (get k-given))))
        (k-fail (k-cat4 "the value of `letfreeze " (§symbol->string (k-dvar-name r))
                        "` could still write its region's data: its type is " (k-show-ty t))
                a b)
        (let ((frozen (tagcase into (r-frozen (p f) (r-frozen p (not written))) (else y into))))
          (k-subst t (the k-map (cons (cons r (dr frozen)) nil))))))))))
