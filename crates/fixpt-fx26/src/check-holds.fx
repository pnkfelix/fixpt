;;; The checker, in FX-26: what a type holds: where a procedure kept in it
;;; could reach itself, and at which polarities a variable occurs in it.
;;; Split from `check-print.fx`, after it (2026-10-06). Part of the checker,
;;; `check-types.fx` first (PLAN.md §11, step 10).

;; Its types, those it uses of the files before it, and the signatures of
;; what it is given.
;; Its types (`check-holds-types.fx`), loaded before the module so that they are not
;; among its values; the module names what it uses of them.
(let* ((check-holds-types (load-module "fx26:check-holds-types.fx"))
       (check-types-types (load-module "fx26:check-types-types.fx"))
       (check-effects-types (load-module "fx26:check-effects-types.fx"))
       (check-env-types (load-module "fx26:check-env-types.fx"))
       (check-print-types (load-module "fx26:check-print-types.fx"))
       (check-print-parts-types (load-module "fx26:check-print-parts-types.fx"))
       (table-types (load-module "fx26:table-types.fx")))
  ;; What it is given: the modules of the files before it that it uses.
  (lambda ((check-types (select check-types-types check-types-sig))
           (check-effects (select check-effects-types check-effects-sig))
           (check-env (select check-env-types check-env-sig))
           (check-print (select check-print-types check-print-sig))
           (tables (select table-types tables-sig))
           (check-print-parts (select check-print-parts-types check-print-parts-sig)))
    (module
(hide (include check-holds-types) (include check-types-types))
;; The types it uses of the files before it.
;; What it uses of the modules it is given: all of each, hidden.
(hide (include check-types) (include check-effects) (include check-env)
      (include check-print-parts) (include check-print) (include tables))

;; The types in description `d`, for analyses that look through what a
;; value holds: a type itself, or a `dlambda`'s body's (its parameters
;; standing for what it is given).
(define k-d-types (->* (k-desc) k-ids)
  (lambda (d)
    (tagcase d
      (dt (t) (the k-ids (cons t nil)))
      (df (f) (tagcase (k-get f) (ty-lam (bs body) (k-d-types body)) (else y nil)))
      (else y nil))))
;; `xs` before `ys`.
(define k-ids-onto (->* (k-ids k-ids) k-ids)
  (lambda (xs ys) (if (null? xs) ys (the k-ids (cons (car xs) (k-ids-onto (cdr xs) ys))))))
;; The types in descriptions `ds`, each as `k-d-types` finds them.
(define k-ds-types (->* (k-descs) k-ids)
  (lambda (ds) (if (null? ds) nil (k-ids-onto (k-d-types (car ds)) (k-ds-types (cdr ds))))))
(define k-kept-has? (->* (k-kept k-region) bool)
  (lambda (rs r) (and (not (null? rs)) (or (k-region=? (car rs) r) (k-kept-has? (cdr rs) r)))))
(define k-kept-add (->* (k-kept k-region) k-kept)
  (lambda (rs r) (if (k-kept-has? rs r) rs (cons r rs))))
;; Whether `r` is the region of frozen data.
(define k-frozen? (->* (k-region) bool)
  (lambda (r) (tagcase r (r-frozen (q f) #t) (else y #f))))
;; The regions of everything in `t` that can be written: storage a
;; generative type's representation may keep what it was given in.
(define-rec
  (k-storage-walk (->* (int int (ref k-kept @t)) unit)
    (lambda (t seen out)
      (let ((t (k-resolve t)))
        (if (k-visit? t seen)
            #u
            (letrec ((add (subr (maxeff kstate spin) (k-region) unit)
                          (lambda (r) (set out (k-kept-add (get out) r))))
                     (walk (subr (maxeff kstate spin) (int) unit)
                           (lambda (x) (k-storage-walk x seen out)))
                     (walks (subr (maxeff kstate spin) (k-ids) unit)
                            (lambda (xs) (k-storage-walks xs seen out))))
              (tagcase (k-get t)
                (ty-ref (a r) (begin (add r) (walk a)))
                (ty-array (a nz r) (begin (add r) (walk a)))
                (ty-icell (a r) (begin (add r) (walk a)))
                (ty-markkey (a r) (begin (add r) (walk a)))
                (ty-pair (a b r nl) (begin (if (k-frozen? r) #u (add r)) (walk a) (walk b)))
                (ty-bloblet (fs r)
                  (let ((z (tagcase r (r-frozen (p0 f0) #t) (else y0 #f))))
                    (begin (if z #u (add r)) (walks fs))))
                (ty-subr (e ps r cv spc) (begin (walks ps) (walk r)))
                (ty-poly (bs body) (walk body))
                (ty-product (ps prg) (k-storage-parts ps seen out))
                (ty-sum (ps prg) (k-storage-parts ps seen out))
                (ty-union (ms) (walks ms))
                (ty-allof (ms) (walks ms))
                (ty-tag (a h e r) (begin (walk a) (walk h)))
                (ty-comp (b a e r once) (begin (walk b) (walk a)))
                ;; Its representation keeps what it is given at a region of
                ;; its own parameters, which is the region given here.
                (ty-named (g ds)
                  (begin (k-storage-given (k-desc-regions ds) out)
                         (walk (extract (k-gen-of g) 4)) (walks (k-ds-types ds))))
                (ty-nlist (e z r) (walk e))
                (ty-app (f ds) (walks (k-ds-types ds)))
                (else x #u)))))))
  (k-storage-given (->* (k-regions (ref k-kept @t)) unit)
    (lambda (rs out)
      (if (null? rs)
          #u
          (begin (if (k-frozen? (car rs)) #u (set out (k-kept-add (get out) (car rs))))
                 (k-storage-given (cdr rs) out)))))
  (k-storage-walks (->* (k-ids int (ref k-kept @t)) unit)
    (lambda (ts seen out)
      (if (null? ts)
          #u
          (begin (k-storage-walk (car ts) seen out) (k-storage-walks (cdr ts) seen out)))))
  (k-storage-parts (->* (k-parts int (ref k-kept @t)) unit)
    (lambda (ps seen out)
      (if (null? ps)
          #u
          (begin (k-storage-walk (extract (car ps) 2) seen out)
                 (k-storage-parts (cdr ps) seen out))))))
;; Of representation `t`, given descriptions `ds`: a description function
;; among them may keep what `t` applies it to.
(define k-storage-regions (->* (int k-descs) k-kept)
  (lambda (t ds)
    (let ((out (the (ref k-kept @t) (new nil))) (seen (k-new-epoch)))
      (begin (k-storage-walk t seen out) (k-storage-funs ds seen out) (get out)))))
(define k-storage-funs (->* (k-descs int (ref k-kept @t)) unit)
  (lambda (ds seen out)
    (if (null? ds)
        #u
        (begin (tagcase (car ds)
                 (df (f) (k-storage-walks (k-d-types (car ds)) seen out))
                 (else y #u))
               (k-storage-funs (cdr ds) seen out)))))
;; `kept`, and each of `rs` that is not a generative type's parameter nor
;; frozen.
(define k-kept-extend (->* (k-kept k-regions) k-kept)
  (lambda (kept rs)
    (cond ((null? rs) kept)
          ((or (k-gen-region? (car rs)) (k-frozen? (car rs))) (k-kept-extend kept (cdr rs)))
          (else (k-kept-extend (k-kept-add kept (car rs)) (cdr rs))))))
(define k-append-regions (->* (k-regions k-regions) k-regions)
  (lambda (xs ys)
    (if (null? xs) ys (the k-regions (cons (car xs) (k-append-regions (cdr xs) ys))))))
;; Whether `a` reads or awaits a region `kept` has.
;; `@globals` among the regions kept stands for every region (no procedure
;; is kept in globals' bindings).
(define k-reads-in? (->* (k-kept k-atom) bool)
  (lambda (kept a)
    (letrec ((in? (subr (maxeff kreads spin) (k-region) bool)
                  (lambda (r)
                    (or (k-kept-has? kept r)
                        (and (k-kept-has? kept (r-globals)) (not (k-frozen? r))
                             (not (k-globals-region? r)))))))
      (tagcase a (a-read (r) (in? r)) (a-await (r) (in? r)) (else y #f)))))
;; The region of the first of `xs` that reads or awaits one `kept` has,
;; alone in a list; none if none does.
(define k-first-read-in (->* (k-kept k-eff) k-regions)
  (lambda (kept xs)
    (cond ((null? xs) (the k-regions nil))
          ((k-reads-in? kept (car xs)) (the k-regions (cons (k-atom-region (car xs)) nil)))
          (else (k-first-read-in kept (cdr xs))))))
;; Whether `t` keeps, in storage at some region `r`, a procedure whose
;; latent effect reads or awaits `r` and does not say `spin`: a knot tied
;; through the store, a loop with no recursive call, which only its type can
;; show. The region and the procedure's type, if so.
(define k-reads-kept (->* (k-eff k-kept) k-regions)
  (lambda (e kept)
    (if (k-contains? e (a-spin)) (the k-regions nil) (k-first-read-in kept e))))
(define k-kept-same? (->* (k-kept k-kept) bool)
  (lambda (x y)
    (letrec ((within (subr (maxeff kreads spin) (k-kept k-kept) bool)
               (lambda (a b) (or (null? a) (and (k-kept-has? b (car a)) (within (cdr a) b))))))
      (and (within x y) (within y x)))))
(define k-id-hash (->* (int) int) (lambda (a) a))
(define k-id=? (->* (int int) bool) (lambda (a b) (= a b)))
;; The types a walk has met, as a walk's epoch marked at each (`k-visit?`),
;; not a table made for each walk: starting one is a counter's step. A
;; stack of levels, each its own marks, so that a walk inside another, at
;; the next level, never marks over its caller's; a walk done
;; (`k-seen-done!`) gives its level back. One that never says so (left by a
;; failure) only leaves the levels above it unused: no two walks under way
;; share one, whichever ends how.
(define k-seen-depth (ref int @t) (new 0))
(define k-seen-epoch (ref int @t) (new 0))
(define k-seen-marks (ref (arrayof (arrayof int @t) @t) @t)
  (new (make-array 4 (the (arrayof int @t) (make-array 0 0)))))
;; Beside the marks, for `k-knot-in`: what each type marked has.
(define k-seen-kept (ref (arrayof (arrayof k-kept-seen @t) @t) @t)
  (new (make-array 4 (the (arrayof k-kept-seen @t) (make-array 0 nil)))))
(define k-new-seen (->* () k-seen)
  (lambda ()
    (let ((level (get k-seen-depth)))
      (begin
        (if (= level (array-length (get k-seen-marks)))
            (let ((marks (the (arrayof (arrayof int @t) @t)
                              (make-array (* 2 level) (the (arrayof int @t) (make-array 0 0)))))
                  (kept (the (arrayof (arrayof k-kept-seen @t) @t)
                             (make-array (* 2 level) (the (arrayof k-kept-seen @t)
                                                          (make-array 0 nil))))))
              (begin (k-levels-copied (get k-seen-marks) marks (get k-seen-kept) kept 0)
                     (set k-seen-marks marks) (set k-seen-kept kept)))
            #u)
        (set k-seen-depth (+ level 1))
        (set k-seen-epoch (+ (get k-seen-epoch) 1))
        (tuple level (get k-seen-epoch))))))
(define k-levels-copied
  (->* ((arrayof (arrayof int @t) @t) (arrayof (arrayof int @t) @t)
        (arrayof (arrayof k-kept-seen @t) @t) (arrayof (arrayof k-kept-seen @t) @t) int)
       unit)
  (lambda (m m2 k k2 i)
    (if (= i (array-length m))
        #u
        (begin (array-set! m2 i (array-ref m i)) (array-set! k2 i (array-ref k i))
               (k-levels-copied m m2 k k2 (+ i 1))))))
;; Walk `s` done: its level, and those above it, free again.
(define k-seen-done! (->* (k-seen) unit)
  (lambda (s) (set k-seen-depth (extract s 1))))
;; Walk `s`'s marks, room made for type `t`.
(define k-seen-room (->* (k-seen int) (arrayof int @t))
  (lambda (s t)
    (let* ((level (extract s 1)) (marks (array-ref (get k-seen-marks) level)))
      (if (< t (array-length marks))
          (the (arrayof int @t) marks)
          (let ((bigger (the (arrayof int @t)
                             (make-array (max (* 2 (array-length marks)) (max (+ t 1) 64)) 0))))
            (begin (k-ints-copied marks bigger 0)
                   (array-set! (get k-seen-marks) level bigger)
                   bigger))))))
(define k-ints-copied (->* ((arrayof int @t) (arrayof int @t) int) unit)
  (lambda (from to i)
    (if (= i (array-length from))
        #u
        (begin (array-set! to i (array-ref from i)) (k-ints-copied from to (+ i 1))))))
(define k-seen? (->* (k-seen int) bool)
  (lambda (s t)
    (let ((marks (k-seen-room s t)))
      (if (= (array-ref marks t) (extract s 2))
          #t
          (begin (array-set! marks t (extract s 2)) #f)))))
;; What walk `s` has kept at type `t`: none if it has not met it.
(define k-kseen-ref (->* (k-kseen int) k-kept-seen)
  (lambda (s t)
    (let ((marks (array-ref (get k-seen-marks) (extract s 1))))
      (if (and (< t (array-length marks)) (= (array-ref marks t) (extract s 2)))
          (array-ref (array-ref (get k-seen-kept) (extract s 1)) t)
          nil))))
(define k-kseen-set! (->* (k-kseen int k-kept-seen) unit)
  (lambda (s t x)
    (let* ((marks (k-seen-room s t))
           (level (extract s 1))
           (kept (array-ref (get k-seen-kept) level))
           (room (if (< t (array-length kept))
                     (the (arrayof k-kept-seen @t) kept)
                     (let ((bigger (the (arrayof k-kept-seen @t)
                                        (make-array (array-length marks) nil))))
                       (begin (k-kept-copied kept bigger 0)
                              (array-set! (get k-seen-kept) level bigger)
                              bigger)))))
      (begin (array-set! marks t (extract s 2)) (array-set! room t x)))))
(define k-kept-copied (->* ((arrayof k-kept-seen @t) (arrayof k-kept-seen @t) int) unit)
  (lambda (from to i)
    (if (= i (array-length from))
        #u
        (begin (array-set! to i (array-ref from i)) (k-kept-copied from to (+ i 1))))))
(define k-kseen-has? (->* (k-kept-seen int k-kept) bool)
  (lambda (xs t kept)
    (and (not (null? xs))
         (or (and (= (car (car xs)) t) (k-kept-same? (cdr (car xs)) kept))
             (k-kseen-has? (cdr xs) t kept)))))
;; Of generative type `g` given `ds`, a region of `kept` that a procedure of
;; its representation reads: of an effect it is given, or a region.
(define k-given-kept (->* (int k-descs k-kept) k-regions)
  (lambda (g ds kept)
    (letrec ((effects (->* ((listof k-eff acyclic)) k-regions)
               (lambda (es)
                 (if (null? es)
                     nil
                     (let ((x (k-reads-kept (car es) kept)))
                       (if (null? x) (effects (cdr es)) x)))))
             (given (->* (k-descs) k-regions)
               (lambda (ds)
                 (if (null? ds)
                     nil
                     (let ((x (effects (k-d-effects (car ds)))))
                       (if (null? x) (given (cdr ds)) x)))))
             (regions (->* (k-descs) k-regions)
               (lambda (ds)
                 (if (null? ds)
                     nil
                     (let ((x (tagcase (car ds)
                                (dr (r) (k-reads-kept (k-one (a-read r)) kept))
                                (else y nil))))
                       (if (null? x) (regions (cdr ds)) x))))))
      (let ((x (given ds)))
        (if (null? x)
            (let ((y (regions ds))) (if (or (null? y) (k-reads-given? g)) y nil))
            x)))))
(define-rec
  (k-knot-in (->* (int k-kept k-kseen) k-knot)
    (lambda (t kept seen)
      (let ((t (k-resolve t)))
        (if (k-kseen-has? (k-kseen-ref seen t) t kept)
            (the k-knot nil)
            (begin
              (k-kseen-set! seen t (cons (cons t kept) (k-kseen-ref seen t)))
              (tagcase (k-get t)
                (ty-ref (a r) (k-knot-in a (k-kept-add kept r) seen))
                (ty-array (a nz r) (k-knot-in a (k-kept-add kept r) seen))
                (ty-icell (a r) (k-knot-in a (k-kept-add kept r) seen))
                (ty-markkey (a r) (k-knot-in a (k-kept-add kept r) seen))
                (ty-pair (a b r nl)
                  (let ((k (if (k-frozen? r) kept (k-kept-add kept r))))
                    (k-knot-then (k-knot-in a k seen) b k seen)))
                (ty-bloblet (fs r)
                  (let ((z (tagcase r (r-frozen (p0 f0) #t) (else y0 #f))))
                    (k-knot-list fs (if z kept (k-kept-add kept r)) seen)))
                (ty-product (ps prg) (k-knot-parts ps kept seen))
                (ty-sum (ps prg) (k-knot-parts ps kept seen))
                (ty-union (ms) (k-knot-list ms kept seen))
                (ty-allof (ms) (k-knot-list ms kept seen))
                (ty-poly (bs body) (k-knot-in body kept seen))
                ;; A procedure: kept where it is, it may not read there
                ;; unsaid; nor may what it gives, which whoever fetches it
                ;; can have from it, or, cautiously, what it takes. One that
                ;; says `spin` has whatever calls it say so.
                (ty-subr (e ps r cv spc)
                  (let ((found (k-reads-kept e kept)) (k (if (k-says-spin? e) nil kept)))
                    (if (null? found)
                        (k-knot-then (k-knot-list ps k seen) r k seen)
                        (the k-knot (cons (cons (car found) t) nil)))))
                (ty-comp (x a e r once)
                  (let ((found (k-reads-kept e kept)) (k (if (k-says-spin? e) nil kept)))
                    (if (null? found)
                        (k-knot-then (k-knot-in x k seen) a k seen)
                        (the k-knot (cons (cons (car found) t) nil)))))
                (ty-tag (a h e r) (k-knot-then (k-knot-in a nil seen) h nil seen))
                ;; A module, as a product of its values.
                (ty-module (abs ds vs) (k-knot-parts vs kept seen))
                (ty-nlist (e z r) (k-knot-in e kept seen))
                ;; Transparent to safety: its representation, and what it
                ;; was given, kept, cautiously, wherever its representation
                ;; keeps anything and in every region it was given.
                (ty-named (g ds)
                  (let ((read (k-given-kept g ds kept)))
                    (if (not (null? read))
                        (the k-knot (cons (cons (car read) t) nil))
                        (let* ((rep (extract (k-gen-of g) 4))
                               (held (k-storage-regions rep ds))
                               (k (k-kept-extend kept
                                                 (k-append-regions held (k-desc-regions ds))))
                               (x (k-knot-in rep kept seen)))
                          (if (null? x) (k-knot-list (k-ds-types ds) k seen) x)))))
                ;; A module's abstract type constructor applied: its
                ;; representation, unseen, may keep what it was given
                ;; anywhere. A `poly`'s variable applied is checked as it is
                ;; instantiated.
                (ty-app (f ds)
                  (let ((anywhere (tagcase (k-get f)
                                    (ty-var (v) (k-has-id? (get k-abstract-funs) v))
                                    (else z #f))))
                    (k-knot-list (k-ds-types ds) (if anywhere (k-kept-add kept (r-globals)) kept)
                                 seen)))
                (else y (the k-knot nil))))))))
  ;; `x`, or, if that is none, the knot in `t`.
  (k-knot-then (->* (k-knot int k-kept k-kseen) k-knot)
    (lambda (x t kept seen) (if (null? x) (k-knot-in t kept seen) x)))
  (k-knot-list (->* (k-ids k-kept k-kseen) k-knot)
    (lambda (ts kept seen)
      (if (null? ts)
          (the k-knot nil)
          (let ((x (k-knot-in (car ts) kept seen)))
            (if (null? x) (k-knot-list (cdr ts) kept seen) x)))))
  (k-knot-parts (->* (k-parts k-kept k-kseen) k-knot)
    (lambda (ps kept seen)
      (if (null? ps)
          (the k-knot nil)
          (let ((x (k-knot-in (extract (car ps) 2) kept seen)))
            (if (null? x) (k-knot-parts (cdr ps) kept seen) x))))))
;; What a procedure kept in region `r` that reads it there says, `t` its
;; type.
(define k-knot-message (->* (string string) string)
  (lambda (r t)
    (k-cat5 "a procedure kept in `" r "` reads `" r
            (string-append "`, so it could reach itself: it must say `spin`, and it is a " t))))
(define k-no-knot (->* (int int int) unit)
  (lambda (t a b)
    (let* ((seen (k-new-seen))
           (found (k-knot-in t nil seen))
           (done (k-seen-done! seen)))
      (if (null? found)
          #u
          (let ((r (k-region-show (car (car found)))))
            (k-fail (k-knot-message r (k-show-ty (cdr (car found)))) a b))))))

;; Each polarity (0 covariant, 1 contravariant, 2 invariant) at which `v`
;; occurs in `t`, reached at polarity `at`.
(define k-flip (->* (int) int) (lambda (p) (case p ((0) 1) ((1) 0) (else 2))))
(define k-reg-is? (->* (k-region int) bool)
  (lambda (r v) (tagcase r (r-var (x) (= x v)) (r-frozen (x f) (= x v)) (else y #f))))
(define k-eff-var? (->* (k-eff int) bool)
  (lambda (e v) (and (not (null? e)) (or (= (k-atom-var (car e)) v) (k-eff-var? (cdr e) v)))))
(define k-eff-region-var? (->* (k-eff int) bool)
  (lambda (e v)
    (and (not (null? e))
         (or (and (k-has-region? (car e)) (k-reg-is? (k-atom-region (car e)) v))
             (k-eff-region-var? (cdr e) v)))))
(define k-eff-regions-of (->* (k-eff) k-regions)
  (lambda (e)
    (cond ((null? e) nil)
          ((k-has-region? (car e)) (cons (k-atom-region (car e)) (k-eff-regions-of (cdr e))))
          (else (k-eff-regions-of (cdr e))))))
;; The regions a description names outright: a region, an effect's atoms',
;; and a `dlambda`'s body's.
(define k-d-regions (->* (k-desc) k-regions)
  (lambda (d)
    (tagcase d
      (dr (r) (the k-regions (cons r nil)))
      (de (e) (k-eff-regions-of e))
      (df (f) (tagcase (k-get f) (ty-lam (bs body) (k-d-regions body)) (else y nil)))
      (else y nil))))
;; The effects a description is or names: an effect, or a `dlambda`'s
;; body's.
(define k-d-effects (->* (k-desc) (listof k-eff acyclic))
  (lambda (d)
    (tagcase d
      (de (e) (the (listof k-eff acyclic) (cons e nil)))
      (df (f) (tagcase (k-get f) (ty-lam (bs body) (k-d-effects body)) (else y nil)))
      (else y nil))))
(define k-terms-name? (->* (k-terms int) bool)
  (lambda (ts v) (and (not (null? ts)) (or (= (car (car ts)) v) (k-terms-name? (cdr ts) v)))))
;; Whether an effect application in `e` names variable `v`.
(define-rec
  (k-eff-app-var? (->* (k-eff int) bool)
    (lambda (e v)
      (and (not (null? e))
           (or (tagcase (car e) (a-app (h ds) (k-app-mentions? h ds v)) (else y #f))
               (k-eff-app-var? (cdr e) v)))))
  (k-app-mentions? (->* (int k-descs int) bool)
    (lambda (h ds v) (or (= h v) (k-eargs-mention? ds v))))
  (k-eargs-mention? (->* (k-descs int) bool)
    (lambda (ds v)
      (and (not (null? ds))
           (or (tagcase (car ds)
                 (dr (r) (k-reg-is? r v))
                 (de (e) (or (k-eff-var? e v) (k-eff-region-var? e v) (k-eff-app-var? e v)))
                 (dz (z) (tagcase z (sz-lin (k ts) (k-terms-name? ts v)) (else y #f)))
                 (dc (c) (tagcase c (cv-var (w) (= w v)) (else y #f)))
                 (else y #f))
               (k-eargs-mention? (cdr ds) v))))))
(define k-regions-name? (->* (k-regions int) bool)
  (lambda (rs v) (and (not (null? rs)) (or (k-reg-is? (car rs) v) (k-regions-name? (cdr rs) v)))))
(define k-effs-name? (->* ((listof k-eff acyclic) int) bool)
  (lambda (es v) (and (not (null? es)) (or (k-eff-var? (car es) v) (k-effs-name? (cdr es) v)))))
(define-rec
  ;; The kind of description function `f`, where it is known: -1 for a
  ;; `select` not yet resolved.
  (k-fun-kind (->* (int) int)
    (lambda (f)
      (tagcase (k-get f)
        (ty-var (v) (k-dvar-kind v))
        (ty-lam (bs body)
          (let ((r (k-d-kind body))) (if (< r 0) -1 (k-arrow (k-binder-kinds bs) r))))
        ;; A function that gives a function, applied.
        (ty-app (g ds) (k-arrow-result (k-fun-kind g)))
        (else x -1))))
  ;; The kind a description is of, where it is known.
  (k-d-kind (->* (k-desc) int)
    (lambda (d)
      (tagcase d
        (dr (r) (if (k-place? r) 3 0))
        (de (e) 1)
        (dt (t) 2)
        (dz (z) 5)
        (dc (c) 6)
        (df (f) (k-fun-kind f))))))

;;; ------------------------------------------------------------ hidden loops

;; What a type hidden behind a name could hide: a loop that says no `spin`
;; (`docs/research/hidden-loops.md`, `TODO.md` §375). As `hidden.rs`, each
;; walk in its order, as what is found first is what is said.

;; The region `a` reads or awaits, if not frozen.
(define k-read-of (->* (k-atom) k-regions)
  (lambda (a)
    (letrec ((of (->* (k-region) k-regions) (lambda (r) (if (k-frozen? r) nil (cons r nil)))))
      (tagcase a (a-read (r) (of r)) (a-await (r) (of r)) (else y nil)))))
(define k-says-spin? (->* (k-eff) bool) (lambda (e) (k-contains? e (a-spin))))
;; The first atom of `e` that is `bad`, with `t`, if it says no `spin`.
(define k-bad-in (->* (k-eff k-bad int) k-bads)
  (lambda (e bad t)
    (letrec ((find (->* (k-eff) k-bads)
               (lambda (xs)
                 (cond ((null? xs) nil)
                       ((bad (car xs)) (the k-bads (cons (tuple (car xs) t) nil)))
                       (else (find (cdr xs)))))))
      (if (k-says-spin? e) nil (find e)))))
(define k-bad-given (->* (k-descs k-bad int) k-bads)
  (lambda (ds bad t)
    (letrec ((find (->* ((listof k-eff acyclic)) k-bads)
               (lambda (es)
                 (if (null? es)
                     nil
                     (let ((x (k-bad-in (car es) bad t))) (if (null? x) (find (cdr es)) x))))))
      (if (null? ds)
          nil
          (let ((x (find (k-d-effects (car ds)))))
            (if (null? x) (k-bad-given (cdr ds) bad t) x))))))
;; The first region of `ds` that is `bad` to read, with `t`.
(define k-bad-region (->* (k-descs k-bad int) k-bads)
  (lambda (ds bad t)
    (if (null? ds)
        nil
        (let ((x (tagcase (car ds)
                   (dr (r) (if (k-frozen? r) nil (k-bad-in (k-one (a-read r)) bad t)))
                   (else y nil))))
          (if (null? x) (k-bad-region (cdr ds) bad t) x)))))
;; The parts of node `n` a value of it may have, take or give: a module's
;; values, not its types.
(define k-value-kids (->* (k-ty) k-ids)
  (lambda (n)
    (letrec ((parts (->* (k-parts) k-ids)
               (lambda (ps)
                 (if (null? ps) nil (cons (extract (car ps) 2) (parts (cdr ps))))))
             (given (->* (k-descs) k-ids)
               (lambda (ds)
                 (if (null? ds)
                     nil
                     (tagcase (car ds)
                       (dt (x) (cons x (given (cdr ds))))
                       (df (x) (cons x (given (cdr ds))))
                       (else y (given (cdr ds))))))))
      (tagcase n
        (ty-subr (e ps r cv spc) (k-ids-onto ps (cons r nil)))
        (ty-comp (x a e r once) (list x a))
        (ty-tag (a h e r) (list a h))
        (ty-poly (bs x) (cons x nil))
        (ty-ref (x r) (cons x nil))
        (ty-array (x z r) (cons x nil))
        (ty-icell (x r) (cons x nil))
        (ty-markkey (x r) (cons x nil))
        (ty-nlist (x z r) (cons x nil))
        (ty-pair (x y r nl) (list x y))
        (ty-bloblet (fs r) fs)
        (ty-product (ps r) (parts ps))
        (ty-sum (ps r) (parts ps))
        (ty-union (ms) ms)
        (ty-allof (ms) ms)
        (ty-named (g ds) (given ds))
        (ty-app (f ds) (cons f (given ds)))
        (ty-lam (bs x) (given (cons x nil)))
        (ty-module (abs ds vs) (parts vs))
        (else y nil)))))
;; The representation of generative type `g`.
(define k-rep-of (->* (int) int) (lambda (g) (extract (k-gen-of g) 4)))
(define-rec
  ;; The first procedure in `t`, looking in none that says `spin`, with an
  ;; atom of its latent effect that is `bad`, and the atom. A generative
  ;; type given an effect counts as a procedure of it; and one given a
  ;; region, if its representation reads a region it is given (not asked,
  ;; unless `deep`: then any).
  (k-reader (->* (int k-bad bool k-seen) k-bads)
    (lambda (t bad deep seen)
      (let ((t (k-resolve t)))
        (if (k-seen? seen t)
            nil
            (let* ((n (k-get t))
                   (own (tagcase n
                          (ty-subr (e ps r cv spc) (k-bad-in e bad t))
                          (ty-comp (x a e r once) (k-bad-in e bad t))
                          (ty-named (g ds)
                            (let ((x (k-bad-given ds bad t)))
                              (if (null? x)
                                  (let ((y (k-bad-region ds bad t)))
                                    (if (or (null? y) (not deep) (k-reads-given? g)) y nil))
                                  x)))
                          (ty-app (f ds) (k-bad-given ds bad t))
                          (else y nil))))
              (cond ((not (null? own)) own)
                    ((k-node-spins? n) nil)
                    (else (k-reader-in (tagcase n
                                         (ty-named (g ds) (cons (k-rep-of g) (k-value-kids n)))
                                         (else y (k-value-kids n)))
                                       bad deep seen))))))))
  (k-reader-in (->* (k-ids k-bad bool k-seen) k-bads)
    (lambda (ts bad deep seen)
      (if (null? ts)
          nil
          (let ((x (k-reader (car ts) bad deep seen)))
            (if (null? x) (k-reader-in (cdr ts) bad deep seen) x)))))
  ;; Whether a procedure in generative type `g`'s representation that says
  ;; no `spin` reads a region the type is given.
  (k-reads-given? (->* (int) bool)
    (lambda (g)
      (not (null? (k-reader-of (k-rep-of g)
                               (lambda (a)
                                 (let ((r (k-read-of a)))
                                   (and (not (null? r)) (k-gen-region? (car r)))))
                               #f)))))
  ;; `k-reader`, a walk of its own.
  (k-reader-of (->* (int k-bad bool) k-bads)
    (lambda (t bad deep)
      (let* ((seen (k-new-seen)) (x (k-reader t bad deep seen)))
        (begin (k-seen-done! seen) x))))
  (k-node-spins? (->* (k-ty) bool)
    (lambda (n)
      (tagcase n
        (ty-subr (e ps r cv spc) (k-says-spin? e))
        (ty-comp (x a e r once) (k-says-spin? e))
        (else y #f)))))
;; What each abstract type item of `items` is.
(define k-owns-of (->* (k-items) k-owns)
  (lambda (items)
    (cond ((null? items) nil)
          ((= (extract (car items) 1) 0)
           (cons (tuple (extract (car items) 3) (car (extract (car items) 4)))
                 (k-owns-of (cdr items))))
          (else (k-owns-of (cdr items))))))
;; What of node `n` a procedure, or an application, is given.
(define k-taken (->* (k-ty) k-ids)
  (lambda (n)
    (if (k-node-spins? n)
        nil
        (tagcase n
          (ty-subr (e ps r cv spc) ps)
          (ty-comp (x a e r once) (cons x nil))
          (ty-named (g ds) (k-ds-types ds))
          (ty-app (f ds) (k-ds-types ds))
          (else y nil)))))
;; Node `n`'s parts, `own` saying what the abstract types defined with it
;; are. None of a procedure that says `spin`: what may loop by calling it
;; says so too.
(define k-loop-kids (->* (k-ty k-owns) k-ids)
  (lambda (n own)
    (letrec ((of (->* (int k-owns) k-ids)
               (lambda (v xs)
                 (cond ((null? xs) nil)
                       ((= (extract (car xs) 1) v) (cons (extract (car xs) 2) nil))
                       (else (of v (cdr xs)))))))
      (if (k-node-spins? n)
          nil
          (tagcase n
            (ty-named (g ds) (cons (k-rep-of g) (k-value-kids n)))
            (ty-var (v) (of v own))
            (else y (k-value-kids n)))))))
(define-rec
  ;; Whether `p`, or a `select` of a module not yet bound, which could be
  ;; anything, is part of `t`.
  (k-reaches? (->* (int int k-owns k-seen) bool)
    (lambda (t p own seen)
      (let ((t (k-resolve t)))
        (or (= t p) (tagcase (k-get t) (ty-select (m n) #t) (else y #f))
            (and (not (k-seen? seen t))
                 (k-any-reaches? (k-loop-kids (k-get t) own) p own seen))))))
  (k-any-reaches? (->* (k-ids int k-owns k-seen) bool)
    (lambda (ts p own seen)
      (and (not (null? ts))
           (or (k-reaches? (car ts) p own seen) (k-any-reaches? (cdr ts) p own seen))))))
(define-rec
  ;; A procedure in `t` that says no `spin` and could be given itself: a
  ;; cycle through what it is given (`k-cyclic?`). -1 if none.
  (k-given-itself (->* (int k-owns k-seen) int)
    (lambda (t own seen)
      (let ((t (k-resolve t)))
        (if (k-seen? seen t)
            -1
            (let* ((inner (k-new-seen))
                   (hit (k-any-reaches? (k-taken (k-get t)) t own inner))
                   (done (k-seen-done! inner)))
              (if hit t (k-given-itself-in (k-loop-kids (k-get t) own) own seen)))))))
  (k-given-itself-in (->* (k-ids k-owns k-seen) int)
    (lambda (ts own seen)
      (if (null? ts)
          -1
          (let ((x (k-given-itself (car ts) own seen)))
            (if (< x 0) (k-given-itself-in (cdr ts) own seen) x))))))
;; What `rep`, hidden behind an abstract type, hides, of procedures that say
;; no `spin`: one that reads (or awaits) what is not frozen, or has an
;; effect not known here, so that kept where it reads it could reach
;; itself; or one that could be given itself (with no atom).
(define k-hides (->* (int k-owns) k-hidden)
  (lambda (rep own)
    (let ((x (k-reader-of rep
                          (lambda (a)
                            (tagcase a
                              (a-var (v) (not (k-gen-param? v)))
                              (a-app (f ds) #t)
                              (else y (let ((r (k-read-of a)))
                                        (and (not (null? r)) (not (k-gen-region? (car r))))))))
                          #t)))
      (if (null? x)
          (let* ((seen (k-new-seen)) (p (k-given-itself rep own seen)) (done (k-seen-done! seen)))
            (if (< p 0) nil (the k-hidden (cons (tuple (the k-eff nil) p) nil))))
          (the k-hidden (cons (tuple (k-one (extract (car x) 1)) (extract (car x) 2)) nil))))))
;; Why hiding `rep` as `n` is refused, or "".
(define k-hidden-message (->* (symbol int k-owns) string)
  (lambda (n rep own)
    (let ((x (k-hides rep own)) (name (string-append "`" (§symbol->string n))))
      (cond ((null? x) "")
            ((null? (extract (car x) 1))
             (k-cat3 name (string-append "` would hide a procedure that could be given itself, "
                                         "unseen: it must say `spin`, and it is a ")
                     (k-show-ty (extract (car x) 2))))
            (else
             (k-cat5 name "` would hide a procedure whose effect has `"
                     (k-show-effect (extract (car x) 1))
                     (string-append "`: kept where it reads, it could reach itself, unseen, so it "
                                    "must say `spin`, and it is a ")
                     (k-show-ty (extract (car x) 2))))))))
;; `rep`, which may be hidden as `n`, defined with `items`; or an error.
(define k-hideable (->* (symbol int k-items int int) int)
  (lambda (n rep items a b)
    (let ((m (k-hidden-message n rep (k-owns-of items))))
      (if (string=? m "") rep (k-fail m a b)))))
;; Whether `t`, given as a module's description, would hide a loop.
(define k-hides-loop? (->* (int) bool) (lambda (t) (not (null? (k-hides t nil)))))
;; Where a module of type `got` is not one of type `want`, what it would
;; hide, if that is why: a line for the message, or "".
(define k-hidden-delta (->* (int int) string)
  (lambda (got want)
    (letrec ((find (->* (k-parts symbol) int)
               (lambda (ds n)
                 (cond ((null? ds) -1)
                       ((symbol=? (extract (car ds) 1) n) (extract (car ds) 2))
                       (else (find (cdr ds) n)))))
             (each (->* (k-parts k-parts) string)
               (lambda (abs ds)
                 (if (null? abs)
                     ""
                     (let* ((n (extract (car abs) 1)) (d (find ds n))
                            (m (if (< d 0) "" (k-hidden-message n d nil))))
                       (if (string=? m "")
                           (each (cdr abs) ds)
                           (k-cat3 (char->string (integer->char 10)) "  " m)))))))
      (tagcase (k-get (k-resolve got))
        (ty-module (ga gd gv)
          (tagcase (k-get (k-resolve want)) (ty-module (wa wd wv) (each wa gd)) (else y "")))
        (else y "")))))
;; Whether module type `t` is part of its own values' types.
(define k-within-itself? (->* (int) bool)
  (lambda (t)
    (letrec ((any? (->* (k-ids k-seen) bool)
               (lambda (ts seen)
                 (and (not (null? ts))
                      (let* ((x (k-resolve (car ts))) (n (k-get x)))
                        (or (= x t)
                            (and (not (k-seen? seen x))
                                 (any? (tagcase n
                                         (ty-named (g ds) (cons (k-rep-of g) (k-value-kids n)))
                                         (else y (k-value-kids n)))
                                       seen))
                            (any? (cdr ts) seen)))))))
      (let* ((seen (k-new-seen)) (r (any? (k-value-kids (k-get t)) seen)))
        (begin (k-seen-done! seen) r)))))

;; What of a `poly`'s type says how its body could tie a knot, `out`: the
;; regions its procedures allocate in; those read by a procedure it takes
;; or gives that says no `spin`; the effect variables of such procedures;
;; and whether it has a module type with an abstract type. Newest first.
(define k-face-effect (->* (k-eff bool k-face) unit)
  (lambda (e top out)
    (let ((told (or top (k-says-spin? e))))
      (letrec ((each (->* (k-eff) unit)
                 (lambda (xs)
                   (if (null? xs)
                       #u
                       (begin
                         (tagcase (car xs)
                           (a-alloc (r) (k-push-region (extract out 1) r))
                           (a-var (v) (if told #u (k-push-id (extract out 3) v)))
                           (a-app (f ds) (if told #u (k-push-id (extract out 3) f)))
                           (else y
                             (let ((r (k-read-of (car xs))))
                               (if (or told (null? r))
                                   #u
                                   (k-push-region (extract out 2) (car r))))))
                         (each (cdr xs)))))))
        (each e)))))
(define k-push-region (->* ((ref k-regions @t) k-region) unit)
  (lambda (c r) (set c (cons r (get c)))))
(define k-push-id (->* ((ref k-ids @t) int) unit) (lambda (c x) (set c (cons x (get c)))))
(define k-face-given (->* (k-descs k-face) unit)
  (lambda (ds out)
    (letrec ((each (->* ((listof k-eff acyclic)) unit)
               (lambda (es)
                 (if (null? es) #u (begin (k-face-effect (car es) #f out) (each (cdr es)))))))
      (if (null? ds) #u (begin (each (k-d-effects (car ds))) (k-face-given (cdr ds) out))))))
;; Of a generative type, the regions `ds` it is given: any may be allocated
;; in; and read, if `reads`.
(define k-face-regions (->* (k-descs bool k-face) unit)
  (lambda (ds reads out)
    (if (null? ds)
        #u
        (begin (tagcase (car ds)
                 (dr (r) (begin (k-push-region (extract out 1) r)
                                (if (and reads (not (k-frozen? r)))
                                    (k-push-region (extract out 2) r)
                                    #u)))
                 (else y #u))
               (k-face-regions (cdr ds) reads out)))))
(define-rec
  (k-face-of (->* (int bool k-face k-seen) unit)
    (lambda (t top out seen)
      (let ((t (k-resolve t)))
        (if (k-seen? seen t)
            #u
            (let ((n (k-get t)))
              (begin
                (tagcase n
                  (ty-subr (e ps r cv spc) (k-face-effect e top out))
                  (ty-comp (x a e r once) (k-face-effect e #f out))
                  (ty-named (g ds)
                    (begin (k-face-given ds out)
                           (k-face-regions ds (and (k-any-region? ds) (k-reads-given? g)) out)))
                  (ty-app (f ds) (k-face-given ds out))
                  (ty-module (abs ds vs) (if (null? abs) #u (set (extract out 4) #t)))
                  (else y #u))
                (k-face-each (tagcase n
                               (ty-named (g ds) (cons (k-rep-of g) (k-value-kids n)))
                               (else y (k-value-kids n)))
                             (and top (tagcase n (ty-poly (bs x) #t) (else y #f)))
                             out seen)))))))
  (k-face-each (->* (k-ids bool k-face k-seen) unit)
    (lambda (ts top out seen)
      (if (null? ts)
          #u
          (begin (k-face-of (car ts) top out seen) (k-face-each (cdr ts) top out seen))))))
(define k-any-region? (->* (k-descs) bool)
  (lambda (ds)
    (and (not (null? ds))
         (or (tagcase (car ds) (dr (r) #t) (else y #f)) (k-any-region? (cdr ds))))))
;; `rs` the other way round, those `in` has if `only`.
(define k-regions-turned (->* (k-regions k-regions bool k-regions) k-regions)
  (lambda (rs in only acc)
    (cond ((null? rs) acc)
          ((and only (not (k-kept-has? in (car rs)))) (k-regions-turned (cdr rs) in only acc))
          (else (k-regions-turned (cdr rs) in only (cons (car rs) acc))))))
;; `m`, each binder in the order they were made.
(define k-map-ordered (->* (k-map) k-map)
  (lambda (m)
    (letrec ((into (->* (int k-desc k-map) k-map)
               (lambda (v d m)
                 (if (or (null? m) (< v (car (car m))))
                     (the k-map (cons (cons v d) m))
                     (the k-map (cons (car m) (into v d (cdr m))))))))
      (if (null? m) nil (into (car (car m)) (cdr (car m)) (k-map-ordered (cdr m)))))))
;; The parameters of a description function, and of any it gives.
(define k-fun-params (->* (k-desc) k-ids)
  (lambda (d)
    (letrec ((vars (->* (k-binders k-ids) k-ids)
               (lambda (bs acc)
                 (if (null? bs) acc (cons (extract (car bs) 1) (vars (cdr bs) acc))))))
      (tagcase d
        (df (f) (tagcase (k-get (k-resolve f))
                  (ty-lam (bs body) (vars bs (k-fun-params body)))
                  (else y nil)))
        (else y nil)))))
;; Whether what `d`, given for binder `v`, holds has a procedure with a `bad`
;; atom, `vars` the effect variables of the procedures of the type it is
;; given to.
(define k-given-has? (->* (int k-desc k-ids k-bad) bool)
  (lambda (v d vars bad)
    (letrec ((types (->* (k-ids) bool)
               (lambda (ts)
                 (and (not (null? ts))
                      (or (not (null? (k-reader-of (car ts) bad #t))) (types (cdr ts)))))))
      (or (types (k-d-types d))
          (and (k-has-id? vars v) (not (null? (k-bad-given (cons d nil) bad 0))))))))
(define k-any-hides? (->* (k-ids) bool)
  (lambda (ts) (and (not (null? ts)) (or (k-hides-loop? (car ts)) (k-any-hides? (cdr ts))))))
;; Region `r`, as `m` gives it.
(define k-region-given (->* (k-region k-map) k-region)
  (lambda (r m)
    (letrec ((of (->* (int k-map) k-region)
               (lambda (v m)
                 (cond ((null? m) r)
                       ((= (car (car m)) v) (tagcase (cdr (car m)) (dr (s) s) (else y r)))
                       (else (of v (cdr m)))))))
      (tagcase r (r-var (v) (of v m)) (else y r)))))
;; The binder of `m` that region `r` is, or -1.
(define k-region-binder (->* (k-region k-map) int)
  (lambda (r m)
    (cond ((null? m) -1)
          ((k-region=? r (r-var (car (car m)))) (car (car m)))
          (else (k-region-binder r (cdr m))))))
;; The binder of `m` (all of it `whole`) given what hides a loop, where the
;; type instantiated has an abstract type of a module's; or -1.
(define k-hidden-by (->* (k-map k-ids) int)
  (lambda (m vars)
    (cond ((null? m) -1)
          ((or (k-given-has? (car (car m)) (cdr (car m)) vars
                             (lambda (a) (not (null? (k-read-of a)))))
               (k-any-hides? (k-d-types (cdr (car m)))))
           (car (car m)))
          (else (k-hidden-by (cdr m) vars)))))
;; The binder of `m` given a procedure that reads `r`, or a parameter of
;; its own that it may be given `r` for; or -1.
(define k-reads-by (->* (k-map k-ids k-region) int)
  (lambda (m vars r)
    (if (null? m)
        -1
        (let ((own (k-fun-params (cdr (car m)))))
          (if (k-given-has? (car (car m)) (cdr (car m)) vars
                            (lambda (a)
                              (tagcase a
                                (a-var (v) (k-has-id? own v))
                                (else y
                                  (let ((s (k-read-of a)))
                                    (and (not (null? s))
                                         (or (k-region=? (car s) r)
                                             (tagcase (car s) (r-var (p) (k-has-id? own p))
                                                      (else z #f)))))))))
              (car (car m))
              (k-reads-by (cdr m) vars r))))))
;; The first of `reads` but `x` itself that `m` makes `r`, alone; or none.
(define k-same-as (->* (k-regions k-region k-region k-map) k-regions)
  (lambda (reads x r m)
    (cond ((null? reads) nil)
          ((and (not (k-region=? (car reads) x)) (k-region=? (k-region-given (car reads) m) r))
           (the k-regions (cons (car reads) nil)))
          (else (k-same-as (cdr reads) x r m)))))
;; An error at `a`..`b` where `inner`, instantiated by `m0`, could tie a
;; knot its body, checked with its binders unknown, does not show. As
;; `Checker::no_hidden_knot`.
(define k-no-hidden-knot (->* (int k-map int int) unit)
  (lambda (inner m0 a b)
    (let* ((out (the k-face (tuple (new nil) (new nil) (new nil) (new #f))))
           (seen (k-new-seen))
           (walked (k-face-of inner #t out seen))
           (done (k-seen-done! seen))
           (reads (k-regions-turned (get (extract out 2)) nil #f nil))
           (kept (k-regions-turned (get (extract out 2)) (get (extract out 1)) #t nil))
           (vars (get (extract out 3))) (hides (get (extract out 4))))
      (if (and (not hides) (null? kept))
          #u
          (let* ((m (k-map-ordered m0)) (h (if hides (k-hidden-by m vars) -1)))
            (letrec ((name (->* (int) string)
                       (lambda (v) (string-append "`" (§symbol->string (k-dvar-name v)))))
                     (each (->* (k-regions) unit)
                       (lambda (xs)
                         (if (null? xs)
                             #u
                             (let ((r (k-region-given (car xs) m)))
                               (if (k-frozen? r) (each (cdr xs)) (at (car xs) r (cdr xs)))))))
                     (at (->* (k-region k-region k-regions) unit)
                       (lambda (x r rest)
                         (let* ((v (k-reads-by m vars r)) (y (k-same-as reads x r m))
                                (w (cond ((null? y) -1)
                                         ((>= (k-region-binder x m) 0) (k-region-binder x m))
                                         (else (k-region-binder (car y) m)))))
                           (cond ((>= v 0) (k-fail (k-knot-given (name v) (k-region-show r)) a b))
                                 ((>= w 0) (k-fail (k-knot-same (name w) (k-region-show r)) a b))
                                 (else (each rest)))))))
              (if (>= h 0)
                  (k-fail (k-cat3 "a procedure in what " (name h)
                                  (string-append "` is given here may loop, which a type this "
                                                 "hides would not show: it must say `spin`"))
                          a b)
                  (each kept))))))))
(define k-knot-given (->* (string string) string)
  (lambda (v r)
    (k-cat5 "a procedure in what " v "` is given here reads `" r
            (string-append "`, where this may keep it, so it could reach itself, unseen: it must "
                           "say `spin`"))))
(define k-knot-same (->* (string string) string)
  (lambda (v r)
    (k-cat4 v "` is `" r
            (string-append "` here, and so is another region: this may keep in it a procedure "
                           "that reads it, which could reach itself, unseen, so it must say "
                           "`spin`")))))))
