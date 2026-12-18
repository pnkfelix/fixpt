#lang racket
;; The request's programs (docs/requests/macros-as-typed-procedures.md,
;; "Programs to aim at"), in the model: each a transformer checked once,
;; at its definition, by the one judgment, then used.

(require rackunit "fx.rkt" "expand.rkt")
(provide (all-defined-out))

;; Expand, check what was made with the same judgment, run it.
(define (go p)
  (define e (expand-program p))
  (define t (type-of e))
  (unless t (error 'go "the expansion does not check: ~s" e))
  (list (first t) (run e) e))
(define (value-of p) (second (go p)))
(define (refused? p) (with-handlers ([exn:fail? (λ (x) (exn-message x))]) (go p) #f))

;; ---- 1. `let1`, and its wrong template refused at the definition.

(define let1
  '(define-syntax let1
     (Λ (s world) (Λ (s1 world)
       (λ ((x (binder val s s1)) (init (code s)) (body (code s1)))
         (c-let x init body))))))

(define let1-wrong
  '(define-syntax let1
     (Λ (s world) (Λ (s1 world)
       (λ ((x (binder val s s1)) (init (code s)) (body (code s1)))
         (c-let x body init))))))

(check-equal? (value-of `(seq ,let1 (define y 10) (let1 z (+ y 1) (+ z y)))) 21)
;; The use's names are the use's: an inner `y` shadows as written.
(check-equal? (value-of `(seq ,let1 (define y 10) (let1 y (+ y 1) (+ y y)))) 22)
(check-regexp-match #rx"does not check" (refused? `(seq ,let1-wrong 0)))

;; Its type is its signature, and can be printed.
(check-equal? (first (type-of (third let1)))
              '(all (s world) (all (s1 world)
                 (-> ((binder val s s1) (code s) (code s1)) pure (code s)))))

;; ---- hygiene: a binder of the template's own, made fresh.

(define my-or
  '(define-syntax my-or
     (Λ (s world)
       (λ ((a (code s)) (b (code s)))
         (fresh val (s1 t) s
           (c-let t a (c-if (c-ref t) (c-ref t) b)))))))

;; The use's `t` is not the template's.
(check-equal? (value-of `(seq ,my-or (define t #t) (my-or #f t))) #t)
(check-equal? (value-of `(seq ,my-or (define t #f) (my-or #f t))) #f)

;; Its own binder may not escape: code naming `t` is code of `s1`, which
;; the result may not mention.  (Putting the use's `b`, code of `s`, under
;; `t` is weakening, by inclusion, and free.)
(define my-or-escapes
  '(define-syntax bad
     (Λ (s world)
       (λ ((a (code s)) (b (code s)))
         (fresh val (s1 t) s (c-ref t))))))
(check-regexp-match #rx"does not check" (refused? `(seq ,my-or-escapes 0)))

;; ---- definitions as an effect: a macro that defines.

(define define-two
  '(define-syntax define-two
     (Λ (s world) (Λ (s1 world) (Λ (s2 world)
       (λ ((a (binder val s s1)) (b (binder val s1 s2)) (e1 (code s)) (e2 (code s)))
         (c-seq (c-define a e1) (c-define b e2))))))))

(check-equal? (value-of `(seq ,define-two (define-two p q 1 2) (+ p q))) 3)

;; In the wrong order the forms do not meet: `b` defines from `s1`, which
;; only `a`'s definition reaches.
(define define-two-wrong
  '(define-syntax define-two
     (Λ (s world) (Λ (s1 world) (Λ (s2 world)
       (λ ((a (binder val s s1)) (b (binder val s1 s2)) (e1 (code s)) (e2 (code s)))
         (c-seq (c-define b e2) (c-define a e1))))))))
(check-regexp-match #rx"does not check" (refused? `(seq ,define-two-wrong 0)))

;; A definition's value cannot name what it defines (no recursion here).
(define define-self
  '(define-syntax def1
     (Λ (s world) (Λ (s1 world)
       (λ ((a (binder val s s1)) (e (code s1)))
         (c-define a e))))))
(check-regexp-match #rx"does not check" (refused? `(seq ,define-self 0)))

;; The second's value may name the first: `define*`-like, a telescope.
(define define-chain
  '(define-syntax define-chain
     (Λ (s world) (Λ (s1 world) (Λ (s2 world)
       (λ ((a (binder val s s1)) (b (binder val s1 s2)) (e1 (code s)) (e2 (code s1)))
         (c-seq (c-define a e1) (c-define b e2))))))))
(check-equal? (value-of `(seq ,define-chain (define-chain p q 1 (+ p 1)) (+ p q))) 3)

;; ---- 3. A contract broken, refused when defined: the signature says the
;; body is read with `x`, and the template also places it outside `x`'s
;; binding.
(define contract-broken
  '(define-syntax m
     (all (s world) (all (s1 world)
       (-> ((binder val s s1) (code s) (code s1)) pure (code s))))
     (Λ (s world) (Λ (s1 world)
       (λ ((x (binder val s s1)) (i (code s)) (b (code s1)))
         (c-op + b (c-let x i b)))))))
;; Refused at the definition: the template is code of `s1`, not of `s`.
(check-regexp-match #rx"not the" (refused? `(seq ,contract-broken 0)))

;; A transformer whose type is not the signature it says.
(define says-other
  '(define-syntax m
     (all (s world) (-> ((code s)) pure (code s)))
     (Λ (s world) (λ ((a (code s)) (b (code s))) a))))
(check-regexp-match #rx"not the" (refused? `(seq ,says-other 0)))

;; A transformer that is not pure: its arrow says `io`.
(define impure
  '(define-syntax m
     (Λ (s world) (λ ((a (code s))) (seq (print 1) a)))))
(check-regexp-match #rx"not pure" (refused? `(seq ,impure 0)))

;; ---- definitions as an effect, at the value level.

(check-equal? (first (type-of '(seq (define a 1) (define b (+ a 1)) b))) 'int)
(check-equal? (third (type-of '(seq (define a 1) (define b #t)))) '((a int) (b bool)))
;; A block masks what its body defines.
(check-false (type-of '(seq (block (seq (define a 1) a)) a)))
(check-equal? (third (type-of '(block (seq (define a 1) a)))) '())
;; A λ's body is a block.
(check-false (type-of '(seq ((λ () (define a 1))) a)))
;; ---- one binder bound at most once on a path (README.md, "Binding
;; once"; the user's "Sure", 2026-12-17).

;; Bound twice, one inside the other: refused at the definition.
(define rebind
  '(define-syntax rebind
     (Λ (s world) (Λ (s1 world)
       (λ ((x (binder val s s1)) (i (code s)) (b (code s1)))
         (c-let x i (c-let x (c-lit 0) b)))))))
(check-regexp-match #rx"does not check" (refused? `(seq ,rebind 0)))

;; The same through a value: code that binds `x`, put under `x`.
(define rebind-via-let
  '(define-syntax rebind
     (Λ (s world) (Λ (s1 world)
       (λ ((x (binder val s s1)) (i (code s)) (b (code s1)))
         (let ((c (c-let x i b))) (c-let x i c)))))))
(check-regexp-match #rx"does not check" (refused? `(seq ,rebind-via-let 0)))

;; ...or through a procedure given it twice.
(define rebind-via-call
  '(define-syntax rebind
     (Λ (s world) (Λ (s1 world)
       (λ ((x (binder val s s1)) (i (code s)) (b (code s1)))
         ((λ ((p (binder val s s1)) (q (binder val s s1))) (c-let p i (c-let q i b))) x x))))))
(check-regexp-match #rx"does not check" (refused? `(seq ,rebind-via-call 0)))

;; Side by side, it is fine: the body copied into both arms.
(define both-arms
  '(define-syntax both-arms
     (Λ (s world) (Λ (s1 world)
       (λ ((x (binder val s s1)) (t (code s)) (i (code s)) (b (code s1)))
         (c-if t (c-let x i b) (c-let x (c-op + i (c-lit 1)) b)))))))
(check-equal? (value-of `(seq ,both-arms (both-arms p #f 7 (+ p p)))) 16)

;; And the rewriting: a temporary of the template's own, the user's binder
;; bound once, inside it, to something computed from it.
(define rebind-rewritten
  '(define-syntax incr-let
     (Λ (s world) (Λ (s1 world)
       (λ ((x (binder val s s1)) (i (code s)) (b (code s1)))
         (fresh val (w t) s
           (c-let t i (c-let x (c-op + (c-ref t) (c-lit 1)) b))))))))
(check-equal? (value-of `(seq ,rebind-rewritten (define t 100) (incr-let p 7 (+ p t)))) 108)

;; ---- 2. Clause lists: a parallel `let` and `let*`, of any number.

;; Taken apart clause by clause, recurring at a new world each time.
(define (let-by kind name)
  (define clauses (if (eq? kind 'rib) '(rib s a s1) '(tele a s1)))
  `(define-syntax ,name
     (Λ (s world) (Λ (s1 world)
       (λ ((r ,(if (eq? kind 'rib) '(rib s s s1) '(tele s s1))) (body (code s1)))
         ((inst (fix (go (all (a world) (-> (,clauses (code s1)) pure (code a))))
                  (Λ (a world)
                    (λ ((r ,clauses) (b (code s1)))
                      (rib-case r (code a) b
                        ((w x c rest) (c-let x c ((inst go w) rest b)))))))
                s)
          r body))))))

(define my-let (let-by 'rib 'my-let))
(define my-let* (let-by 'tele 'my-let*))

;; In parallel the inits see the outer `x` and `y`; in sequence, the new.
(check-equal? (value-of `(seq ,my-let (define x 1) (define y 2)
                              (my-let ((x y) (y x)) (+ x (+ x y))))) 5)
(check-equal? (value-of `(seq ,my-let* (define x 1) (define y 2)
                              (my-let* ((x y) (y x)) (+ x (+ x y))))) 6)
(check-equal? (value-of `(seq ,my-let (my-let () 7))) 7)
(check-equal? (value-of `(seq ,my-let (my-let ((a 1) (b 2) (c 3)) (+ a (+ b c))))) 6)

;; A clause that names a later binder: refused at the use.
(check-regexp-match #rx"does not check"
                    (refused? `(seq ,my-let* (my-let* ((x y) (y 1)) x))))
;; In parallel, an init that names a binder of its own list: refused.
(check-regexp-match #rx"does not check"
                    (refused? `(seq ,my-let (my-let ((x 1) (y x)) y))))

;; A template that drops a clause's binder: refused at the definition (the
;; rest's code is of the new world, not the clause's first).
(define drops-binder
  '(define-syntax bad
     (Λ (s world) (Λ (s1 world)
       (λ ((r (rib s s s1)) (body (code s1)))
         ((inst (fix (go (all (a world) (-> ((rib s a s1) (code s1)) pure (code a))))
                  (Λ (a world)
                    (λ ((r (rib s a s1)) (b (code s1)))
                      (rib-case r (code a) b
                        ((w x c rest) ((inst go w) rest b))))))
                s)
          r body))))))
(check-regexp-match #rx"does not check" (refused? `(seq ,drops-binder 0)))

;; One that binds a clause's binder twice: refused.
(define binds-twice
  '(define-syntax bad
     (Λ (s world) (Λ (s1 world)
       (λ ((r (rib s s s1)) (body (code s1)))
         ((inst (fix (go (all (a world) (-> ((rib s a s1) (code s1)) pure (code a))))
                  (Λ (a world)
                    (λ ((r (rib s a s1)) (b (code s1)))
                      (rib-case r (code a) b
                        ((w x c rest) (c-let x c (c-let x c ((inst go w) rest b))))))))
                s)
          r body))))))
(check-regexp-match #rx"does not check" (refused? `(seq ,binds-twice 0)))

;; ---- Binders of descriptions: type, region and effect variables in the
;; code a template makes (README.md, "Descriptions").

;; A type operand, read in the use's world: it may name the use's type
;; variables.
(define typed-let1
  '(define-syntax typed-let1
     (Λ (s world) (Λ (s1 world)
       (λ ((x (binder val s s1)) (t (desc ty s)) (i (code s)) (b (code s1)))
         (c-app (c-λ x t b) i))))))
(check-equal? (value-of `(seq ,typed-let1 (define y 10) (typed-let1 z int (+ y 1) (+ z y)))) 21)
(check-equal? (value-of `(seq ,typed-let1
                              ((inst (Λ (a type) (λ ((v a)) (typed-let1 z a v z))) int) 4)))
              4)
;; The operand is checked as a type where the expansion is: `bool` is not
;; the init's.
(check-regexp-match #rx"does not check"
                    (refused? `(seq ,typed-let1 (typed-let1 z bool 1 z))))

;; A template that binds a type variable, then a value of that type.
(define poly-λ
  '(define-syntax poly-λ
     (Λ (s world) (Λ (s1 world) (Λ (s2 world)
       (λ ((a (binder ty s s1)) (x (binder val s1 s2)) (b (code s2)))
         (c-Λ ty a (c-λ x (d-ref a) b))))))))
(check-equal? (value-of `(seq ,poly-λ ((inst (poly-λ a x x) int) 5))) 5)
;; The use's `a` and the use's outer `a` are distinct, as values' are.
(check-equal? (value-of `(seq ,poly-λ
                              ((inst (Λ (a type) (λ ((v a)) ((inst (poly-λ a x x) a) v))) int) 6)))
              6)

;; The binders in the wrong order: the annotation names `a` outside it.
(define poly-λ-wrong
  '(define-syntax poly-λ
     (Λ (s world) (Λ (s1 world) (Λ (s2 world)
       (λ ((a (binder ty s s1)) (x (binder val s s2)) (b (code s2)))
         (c-λ x (d-ref a) (c-Λ ty a b))))))))
(check-regexp-match #rx"does not check" (refused? `(seq ,poly-λ-wrong 0)))

;; Sorts kept apart: a type variable is not a value, nor a value a type,
;; nor a type variable a region.
(define (sort-confused body)
  `(define-syntax bad
     (Λ (s world) (Λ (s1 world) (Λ (s2 world)
       (λ ((a (binder ty s s1)) (x (binder val s1 s2)) (b (code s2)))
         ,body))))))
(check-regexp-match #rx"does not check"
                    (refused? `(seq ,(sort-confused '(c-Λ ty a (c-λ x (d-ref a) (c-ref a)))) 0)))
(check-regexp-match #rx"does not check"
                    (refused? `(seq ,(sort-confused '(c-Λ ty a (c-λ x (d-ref x) b))) 0)))
(check-regexp-match #rx"does not check"
                    (refused? `(seq ,(sort-confused '(c-letregion a (c-λ x (d-int) b))) 0)))
(check-regexp-match #rx"does not check"
                    (refused? `(seq ,(sort-confused '(c-Λ rgn a (c-λ x (d-int) b))) 0)))

;; A region binder given by the use.
(define with-region
  '(define-syntax with-region
     (Λ (s world) (Λ (s1 world)
       (λ ((r (binder rgn s s1)) (b (code s1)))
         (c-letregion r b))))))
(check-equal? (value-of `(seq ,with-region (with-region r (get (new r 5))))) 5)
;; The region escapes in the use's body: found where the expansion is
;; checked, not where `with-region` is defined (README.md, "Findings").
(check-regexp-match #rx"does not check"
                    (refused? `(seq ,with-region (with-region r (new r 5)))))

;; A region of the template's own: the use's code cannot name it, and a
;; use's region of the same name is another.
(define scratch
  '(define-syntax scratch
     (Λ (s world)
       (λ ((e (code s)))
         (fresh rgn (w r) s
           (c-letregion r (c-get (c-new (d-ref r) e))))))))
(check-equal? (value-of `(seq ,scratch (scratch 5))) 5)
(check-equal? (value-of `(seq ,scratch ,with-region
                              (with-region r (scratch (get (new r 7))))))
              7)
;; The use names `r` where only the template's is: unbound, refused.
(check-regexp-match #rx"does not check" (refused? `(seq ,scratch (scratch (new r 7)))))

;; The template's own region escaping: the template checks (scoping is
;; all a `(code W)` says), and the expansion does not.  Layer 3's case.
(define scratch-escapes
  '(define-syntax scratch
     (Λ (s world)
       (λ ((e (code s)))
         (fresh rgn (w r) s
           (c-letregion r (c-new (d-ref r) e)))))))
(check-regexp-match #rx"does not check" (refused? `(seq ,scratch-escapes (scratch 5))))
(check-false (refused? `(seq ,scratch-escapes 0)))

;; An effect variable bound by a template, in an annotation's arrow.
(define eff-λ
  '(define-syntax eff-λ
     (Λ (s world) (Λ (s1 world) (Λ (s2 world)
       (λ ((e (binder eff s s1)) (f (binder val s1 s2)) (b (code s2)))
         (c-Λ eff e (c-λ f (d-arrow (d-int) (d-ref e) (d-int)) b))))))))
(check-equal? (value-of `(seq ,eff-λ ((inst (eff-λ e f (f 3)) pure) (λ ((n int)) (+ n 1))))) 4)
;; Its type says the effect is the one given: `pure`, so the call is pure.
(check-equal? (first (go `(seq ,eff-λ ((inst (eff-λ e f (f 3)) pure) (λ ((n int)) (+ n 1))))))
              'int)
(check-equal? (second (type-of (third (go `(seq ,eff-λ
                                               ((inst (eff-λ e f (f 3)) pure)
                                                (λ ((n int)) (+ n 1)))))))) 'pure)

;; An `all` in a use's annotation is a binder too, renamed with the rest.
(check-equal? (value-of `(seq ,typed-let1
                              (typed-let1 f (all (a type) (-> (a) pure a))
                                          (Λ (b type) (λ ((v b)) v))
                                          ((inst f int) 3))))
              3)
(check-regexp-match #rx"[(]all [(]a[.][0-9]+ type[)] [(]-> [(]a[.][0-9]+[)]"
                    (format "~s" (third (go `(seq ,typed-let1
                                                  (typed-let1 f (all (a type) (-> (a) pure a))
                                                              (Λ (b type) (λ ((v b)) v))
                                                              ((inst f int) 3)))))))

;; ---- Layer 3: code that knows its type (README.md, "Layer 3").

;; `my-or`, typed: its operands and result are `bool` code.  The template is
;; checked against that at its definition.
(define (my-or3 arm)
  `(define-syntax my-or
     (all (s world) (-> ((tcode s bool io) (tcode s bool io)) pure (tcode s bool io)))
     (Λ (s world)
       (λ ((a (tcode s bool io)) (b (tcode s bool io)))
         (fresh (val bool) (s1 t) s
           (c-let t a (c-if (c-ref t) ,arm b)))))))
(check-equal? (value-of `(seq ,(my-or3 '(c-ref t)) (define t #t) (my-or #f t))) #t)
(check-equal? (value-of `(seq ,(my-or3 '(c-ref t)) (my-or #f #f))) #f)
;; An arm of another type: refused where it is defined (the request's "the
;; branches are a bool and a int / in the expansion of `my-or`")...
(check-regexp-match #rx"not the" (refused? `(seq ,(my-or3 '(c-lit 1)) 0)))
;; ...where at Layer 2 it is accepted, and the use is what fails.
(define my-or2-int-arm
  '(define-syntax my-or
     (Λ (s world)
       (λ ((a (code s)) (b (code s)))
         (fresh val (s1 t) s
           (c-let t a (c-if (c-ref t) (c-lit 1) b)))))))
(check-false (refused? `(seq ,my-or2-int-arm 0)))
(check-regexp-match #rx"does not check" (refused? `(seq ,my-or2-int-arm (my-or #f #t))))

;; A temporary of a type other than its init's: refused.
(define my-or3-bad-temp
  '(define-syntax my-or
     (all (s world) (-> ((tcode s bool io) (tcode s bool io)) pure (tcode s bool io)))
     (Λ (s world)
       (λ ((a (tcode s bool io)) (b (tcode s bool io)))
         (fresh (val int) (s1 t) s
           (c-let t a (c-if a (c-lit 1) b)))))))
(check-regexp-match #rx"does not check" (refused? `(seq ,my-or3-bad-temp 0)))

;; `let1`, typed and polymorphic in its operands' types: the binder says
;; its type, the init has it, and the result is the body's.
(define let1-3
  '(define-syntax let1
     (all (s world) (all (s1 world) (all (τ (dty s)) (all (ρ (dty s))
       (-> ((binder (val τ) s s1) (tcode s τ io) (tcode s1 ρ io)) pure (tcode s ρ io))))))
     (Λ (s world) (Λ (s1 world) (Λ (τ (dty s)) (Λ (ρ (dty s))
       (λ ((x (binder (val τ) s s1)) (init (tcode s τ io)) (body (tcode s1 ρ io)))
         (c-let x init body))))))))
(check-equal? (value-of `(seq ,let1-3 (define y 10) (let1 z (+ y 1) (+ z y)))) 21)
(check-equal? (value-of `(seq ,let1-3 (let1 z #t (if z 1 2)))) 1)
;; The two swapped: refused at the definition.
(define let1-3-wrong
  '(define-syntax let1
     (all (s world) (all (s1 world) (all (τ (dty s)) (all (ρ (dty s))
       (-> ((binder (val τ) s s1) (tcode s τ io) (tcode s1 ρ io)) pure (tcode s ρ io))))))
     (Λ (s world) (Λ (s1 world) (Λ (τ (dty s)) (Λ (ρ (dty s))
       (λ ((x (binder (val τ) s s1)) (init (tcode s τ io)) (body (tcode s1 ρ io)))
         (c-let x body init))))))))
(check-regexp-match #rx"does not check|not the" (refused? `(seq ,let1-3-wrong 0)))
;; Binding the use's binder to code of the body's type, not its own: refused.
(define let1-3-mixed
  '(define-syntax let1
     (all (s world) (all (s1 world) (all (τ (dty s)) (all (ρ (dty s))
       (-> ((binder (val τ) s s1) (tcode s τ io) (tcode s ρ io)) pure (tcode s ρ io))))))
     (Λ (s world) (Λ (s1 world) (Λ (τ (dty s)) (Λ (ρ (dty s))
       (λ ((x (binder (val τ) s s1)) (init (tcode s τ io)) (other (tcode s ρ io)))
         (c-let x other other))))))))
(check-regexp-match #rx"does not check" (refused? `(seq ,let1-3-mixed 0)))

;; A region of the template's own, typed: the result's type is the
;; operand's, which cannot name the region.  Accepted.
(define scratch3
  '(define-syntax scratch
     (all (s world) (all (τ (dty s)) (-> ((tcode s τ io)) pure (tcode s τ io))))
     (Λ (s world) (Λ (τ (dty s))
       (λ ((e (tcode s τ io)))
         (fresh rgn (w r) s
           (c-letregion r (c-get (c-new (d-ref r) e)))))))))
(check-equal? (value-of `(seq ,scratch3 (scratch 5))) 5)
;; The escape: a box in the template's region returned.  At Layer 2 every
;; use failed; here the definition is refused, as the template's result is
;; code whose type names a world it may not.  No signature can say its
;; type, so try the nearest: a box in the heap.
(define scratch3-escapes
  '(define-syntax scratch
     (all (s world) (all (τ (dty s)) (-> ((tcode s τ io)) pure (tcode s (box heap τ) io))))
     (Λ (s world) (Λ (τ (dty s))
       (λ ((e (tcode s τ io)))
         (fresh rgn (w r) s
           (c-letregion r (c-new (d-ref r) e))))))))
(check-regexp-match #rx"not the" (refused? `(seq ,scratch3-escapes 0)))

;; `poly-λ`, typed: the result is the identity's type, over the variable
;; the use names.
(define poly-λ3
  '(define-syntax poly-λ
     (all (s world) (all (s1 world) (all (s2 world)
       (-> ((binder ty s s1) (binder (val (tvar s1)) s1 s2) (tcode s2 (tvar s1) pure))
           pure (tcode s (dall s1 (-> ((tvar s1)) pure (tvar s1))) pure)))))
     (Λ (s world) (Λ (s1 world) (Λ (s2 world)
       (λ ((a (binder ty s s1)) (x (binder (val (tvar s1)) s1 s2)) (b (tcode s2 (tvar s1) pure)))
         (c-Λ ty a (c-λ x (d-ref a) b))))))))
(check-equal? (value-of `(seq ,poly-λ3 ((inst (poly-λ a x x) int) 5))) 5)
;; The annotation of another type than the binder says: refused.
(define poly-λ3-int
  '(define-syntax poly-λ
     (all (s world) (all (s1 world) (all (s2 world)
       (-> ((binder ty s s1) (binder (val (tvar s1)) s1 s2) (tcode s2 (tvar s1) pure))
           pure (tcode s (dall s1 (-> ((tvar s1)) pure (tvar s1))) pure)))))
     (Λ (s world) (Λ (s1 world) (Λ (s2 world)
       (λ ((a (binder ty s s1)) (x (binder (val (tvar s1)) s1 s2)) (b (tcode s2 (tvar s1) pure)))
         (c-Λ ty a (c-λ x (d-int) b))))))))
(check-regexp-match #rx"does not check" (refused? `(seq ,poly-λ3-int 0)))
;; The template's own type variable may not leave in the result's type.
(define tyvar-escapes
  '(define-syntax m
     (all (s world) (-> ((tcode s int pure)) pure (tcode s (-> (int) pure int) pure)))
     (Λ (s world)
       (λ ((e (tcode s int pure)))
         (fresh ty (w a) s
           (fresh (val (tvar w)) (w2 x) w
             (c-λ x (d-ref a) (c-ref x))))))))
(check-regexp-match #rx"does not check|not the" (refused? `(seq ,tyvar-escapes 0)))

;; ---- Code taken apart (README.md, "Code taken apart"; GADTS.md, entry 11).

(define fold-sig '(all (s world) (all (τ (dty s)) (-> ((tcode s τ io)) pure (tcode s τ io)))))

;; One level: `(+ m n)` of literals made one literal.  The `plus` arm
;; learns τ = int, so a literal is code of τ there: refinement, and the
;; template checks only by it.
(define fold1
  `(define-syntax fold ,fold-sig
     (Λ (s world) (Λ (τ (dty s))
       (λ ((e (tcode s τ io)))
         (code-case e (tcode s τ io)
           ((plus a b)
            (code-case a (tcode s int io)
              ((int-lit m) (code-case b (tcode s int io)
                             ((int-lit n) (c-lit (+ m n)))
                             (else e)))
              (else e)))
           (else e)))))))
(check-equal? (third (go `(seq ,fold1 (fold (+ 1 2))))) '(seq 3))
(check-equal? (value-of `(seq ,fold1 (define u 4) (fold (+ u 2)))) 6)
(check-equal? (value-of `(seq ,fold1 (if (fold (< 1 2)) 1 0))) 1)

;; An arm is checked with what it learns: in `less`'s, τ = bool, and a
;; literal `0` is not code of it.
(define fold-wrong
  `(define-syntax fold ,fold-sig
     (Λ (s world) (Λ (τ (dty s))
       (λ ((e (tcode s τ io)))
         (code-case e (tcode s τ io)
           ((less a b) (c-lit 0))
           (else e)))))))
(check-regexp-match #rx"does not check" (refused? `(seq ,fold-wrong 0)))
;; Without refinement (no type variable to learn), the same is refused:
;; at a fixed `bool`, `plus`'s arm cannot be reached...
(define bool-only-int-arm
  '(define-syntax m
     (all (s world) (-> ((tcode s bool io)) pure (tcode s bool io)))
     (Λ (s world)
       (λ ((e (tcode s bool io)))
         (code-case e (tcode s bool io)
           ((plus a b) (c-lit 0))
           (else e))))))
;; ...and is checked for scoping alone, so its `int` literal is accepted.
(check-false (refused? `(seq ,bool-only-int-arm 0)))
;; But not for less: an unreachable arm naming the template's own binder
;; out of its scope is refused.
(define unreachable-escapes
  '(define-syntax m
     (all (s world) (-> ((tcode s bool io)) pure (tcode s bool io)))
     (Λ (s world)
       (λ ((e (tcode s bool io)))
         (fresh (val int) (w t) s
           (code-case e (tcode s bool io)
             ((plus a b) (c-ref t))
             (else e)))))))
(check-regexp-match #rx"does not check" (refused? `(seq ,unreachable-escapes 0)))

;; Everywhere, by polymorphic recursion at the operand's type: `go` is
;; called at `int`, `bool`, τ, and the `app` arm's existential σ.
(define fold*
  `(define-syntax fold* ,fold-sig
        (fix (go ,fold-sig)
          (Λ (s world) (Λ (τ (dty s))
            (λ ((e (tcode s τ io)))
              (code-case e (tcode s τ io)
                ((plus a b)
                 (let ((a2 ((inst (inst go s) int) a)))
                   (let ((b2 ((inst (inst go s) int) b)))
                     (code-case a2 (tcode s int io)
                       ((int-lit m) (code-case b2 (tcode s int io)
                                      ((int-lit n) (c-lit (+ m n)))
                                      (else (c-op + a2 b2))))
                       (else (c-op + a2 b2))))))
                ((less a b)
                 (let ((a2 ((inst (inst go s) int) a)))
                   (let ((b2 ((inst (inst go s) int) b)))
                     (code-case a2 (tcode s bool io)
                       ((int-lit m) (code-case b2 (tcode s bool io)
                                      ((int-lit n) (c-lit (< m n)))
                                      (else (c-op < a2 b2))))
                       (else (c-op < a2 b2))))))
                ((if c x y)
                 (let ((c2 ((inst (inst go s) bool) c)))
                   (code-case c2 (tcode s τ io)
                     ((bool-lit t) (if t ((inst (inst go s) τ) x) ((inst (inst go s) τ) y)))
                     (else (c-if c2 ((inst (inst go s) τ) x) ((inst (inst go s) τ) y))))))
                ((app (σ) f a)
                 (c-app ((inst (inst go s) (-> (σ) io τ)) f) ((inst (inst go s) σ) a)))
                (else e))))))))
(check-equal? (third (go `(seq ,fold* (fold* (if (< 1 2) (+ 1 (+ 2 3)) 0))))) '(seq 6))
;; A call's argument folded, under the `app` arm's existential type.
(check-match (third (go `(seq ,fold* (fold* ((λ ((v int)) v) (+ 1 2))))))
             `(seq ((λ ((,v int)) ,v) 3)))

;; ---- Names of the definition site, and keywords (README.md, "Names of
;; the definition site").

;; A template naming `step` as defined where it is: the signature says so,
;; and the expander hands the evidence over.
(define inc
  '(define-syntax inc
     (all (s world) (-> ((code s) (has s step)) pure (code s)))
     (Λ (s world)
       (λ ((a (code s)) (h (has s step)))
         (c-op + a (c-name h))))))
(check-equal? (value-of `(seq (define step 10) ,inc (inc 5))) 15)
;; A use's own `step` does not capture it.
(check-equal? (value-of `(seq (define step 10) ,inc (let ((step 1)) (inc step)))) 11)
;; `step` not defined where `inc` is: refused at the definition.
(check-regexp-match #rx"not defined where" (refused? `(seq ,inc (define step 10) (inc 5))))
;; Nor can a template name it any other way: with no evidence, `(c-name h)`
;; has nothing to name, and a plain name is not code.
(define inc-no-evidence
  '(define-syntax inc
     (all (s world) (-> ((code s)) pure (code s)))
     (Λ (s world) (λ ((a (code s))) (c-op + a step)))))
(check-regexp-match #rx"does not check"
                    (refused? `(seq (define step 10) ,inc-no-evidence (inc 5))))

;; Keywords: `then` and `else` are trailmarks, compared by what they mean.
(define my-if
  '(define-syntax my-if
     (all (s world) (-> ((code s) (kw then) (code s) (kw else) (code s)) pure (code s)))
     (Λ (s world)
       (λ ((c (code s)) (k1 (kw then)) (a (code s)) (k2 (kw else)) (b (code s)))
         (c-if c a b)))))
(check-equal? (value-of `(seq ,my-if (my-if #f then 1 else 2))) 2)
(check-regexp-match #rx"where the keyword `else` goes"
                    (refused? `(seq ,my-if (my-if #f then 1 otherwise 2))))
;; An `else` bound at the use is a variable there, not the keyword.
(check-regexp-match #rx"where the keyword `else` goes"
                    (refused? `(seq ,my-if (let ((else 3)) (my-if #f then 1 else 2)))))

;; ---- `syntax-rules`, elaborated into the core and checked by the one
;; judgment (README.md, "`syntax-rules`").

(define (sr name sig rule [lits '()]) `(define-syntax ,name ,sig (syntax-rules ,lits ,rule)))
(define let1-sig '(all (s world) (all (s1 world) (-> ((binder val s s1) (code s) (code s1)) pure (code s)))))

(define let1-sr (sr 'let1 let1-sig '((_ x init body) (let ((x init)) body))))
(check-equal? (value-of `(seq ,let1-sr (define y 10) (let1 z (+ y 1) (+ z y)))) 21)
;; The wrong template, refused where it is defined, as `let1-wrong` was.
(check-regexp-match #rx"does not check"
                    (refused? `(seq ,(sr 'let1 let1-sig '((_ x init body) (let ((x body)) init))) 0)))
;; The request's target 3: the contract broken.
(check-regexp-match #rx"not the"
                    (refused? `(seq ,(sr 'm let1-sig '((_ x i b) (+ b (let ((x i)) b)))) 0)))

;; The template's own binder is made fresh: hygiene.
(define my-or-sr
  (sr 'my-or '(all (s world) (-> ((code s) (code s)) pure (code s)))
      '((_ a b) (let ((t a)) (if t t b)))))
(check-equal? (value-of `(seq ,my-or-sr (define t #t) (my-or #f t))) #t)
(check-equal? (value-of `(seq ,my-or-sr (define t #f) (my-or #f t))) #f)

;; Typed: the temporary takes its init's type, and an `int` arm is refused.
(define my-or3-sig '(all (s world) (-> ((tcode s bool io) (tcode s bool io)) pure (tcode s bool io))))
(check-equal? (value-of `(seq ,(sr 'my-or my-or3-sig '((_ a b) (let ((t a)) (if t t b))))
                              (my-or #f #t)))
              #t)
(check-regexp-match #rx"not the"
                    (refused? `(seq ,(sr 'my-or my-or3-sig '((_ a b) (let ((t a)) (if t 1 b)))) 0)))

;; Macros that define.
(define define-chain-sig
  '(all (s world) (all (s1 world) (all (s2 world)
     (-> ((binder val s s1) (binder val s1 s2) (code s) (code s1)) pure (form s s2))))))
(check-equal? (value-of `(seq ,(sr 'define-chain define-chain-sig
                                   '((_ a b e1 e2) (seq (define a e1) (define b e2))))
                              (define-chain p q 1 (+ p 1)) (+ p q)))
              3)
(check-regexp-match #rx"does not check"
                    (refused? `(seq ,(sr 'define-chain define-chain-sig
                                         '((_ a b e1 e2) (seq (define b e2) (define a e1))))
                                    0)))

;; A free name of the template is evidence, and its type says so.
(define inc-sig '(all (s world) (-> ((code s)) pure (code s))))
(define inc-sr (sr 'inc inc-sig '((_ a) (+ a step))))
(check-equal? (value-of `(seq (define step 10) ,inc-sr (inc 5))) 15)
(check-equal? (value-of `(seq (define step 10) ,inc-sr (let ((step 1)) (inc step)))) 11)
(check-regexp-match #rx"not defined where" (refused? `(seq ,inc-sr (define step 10) (inc 5))))
(let-values ([(T t) (elaborate 'inc inc-sig '() '(((_ a) (+ a step))))])
  (check-equal? T '(all (s world) (-> ((code s) (has s step)) pure (code s)))))

;; Keywords.
(define my-if-sr
  (sr 'my-if '(all (s world) (-> ((code s) (kw then) (code s) (kw else) (code s)) pure (code s)))
      '((_ c then a else b) (if c a b)) '(then else)))
(check-equal? (value-of `(seq ,my-if-sr (my-if #f then 1 else 2))) 2)
(check-regexp-match #rx"keyword `else`"
                    (refused? `(seq ,my-if-sr (let ((else 3)) (my-if #f then 1 else 2)))))

;; Regions: the use's, and the template's own, typed.
(define with-region-sr
  (sr 'with-region '(all (s world) (all (s1 world) (-> ((binder rgn s s1) (code s1)) pure (code s))))
      '((_ r b) (letregion (r) b))))
(check-equal? (value-of `(seq ,with-region-sr (with-region r (get (new r 5))))) 5)
(define scratch-sig '(all (s world) (all (τ (dty s)) (-> ((tcode s τ io)) pure (tcode s τ io)))))
(check-equal? (value-of `(seq ,(sr 'scratch scratch-sig '((_ e) (letregion (r) (get (new r e)))))
                              (scratch 5)))
              5)
(check-regexp-match #rx"not the"
                    (refused? `(seq ,(sr 'scratch '(all (s world) (all (τ (dty s))
                                                      (-> ((tcode s τ io)) pure (tcode s (box heap τ) io))))
                                         '((_ e) (letregion (r) (new r e))))
                                    0)))

;; A type variable and a value of it, from the use.
(check-equal? (value-of `(seq ,(sr 'poly-λ '(all (s world) (all (s1 world) (all (s2 world)
                                               (-> ((binder ty s s1) (binder val s1 s2) (code s2))
                                                   pure (code s)))))
                                   '((_ a x b) (Λ (a type) (λ ((x a)) b))))
                              ((inst (poly-λ a x x) int) 5)))
              5)

;; ---- A choice among shapes, and lists of them (README.md, "Several
;; shapes").

;; Two rules of different binding structure: `(my-let1 x init body)` binds,
;; `(my-let1 e)` does not.  The first alternative the use fits is taken.
(define my-let1-sig
  '(all (s world) (all (s1 world)
     (-> ((alt (bind (binder val s s1) (code s) (code s1)) (plain (code s)))) pure (code s)))))
(define (my-let1-with bind-arm)
  `(define-syntax my-let1 ,my-let1-sig
     (Λ (s world) (Λ (s1 world)
       (λ ((a (alt (bind (binder val s s1) (code s) (code s1)) (plain (code s)))))
         (alt-case a (code s) ((bind x i b) ,bind-arm) ((plain e) e)))))))
(define my-let1 (my-let1-with '(c-let x i b)))
(check-equal? (value-of `(seq ,my-let1 (my-let1 z 5 (+ z 1)))) 6)
(check-equal? (value-of `(seq ,my-let1 (my-let1 7))) 7)
(check-regexp-match #rx"fits none" (refused? `(seq ,my-let1 (my-let1 1 2))))
;; An alternative's template is checked as any: the body outside its binder.
(check-regexp-match #rx"does not check" (refused? `(seq ,(my-let1-with '(c-let x b i)) 0)))

;; `cond`: any number of clauses, each a test or `else`, the keyword
;; compared by binding.  `else` is tried first, as a rule before another.
(define cond-clause '(alt (else (kw else) (code s)) (test (code s) (code s))))
(define my-cond
  `(define-syntax my-cond
     (all (s world) (-> ((list-of ,cond-clause)) pure (code s)))
     (Λ (s world)
       (λ ((cs (list-of ,cond-clause)))
         ((fix (go (-> ((list-of ,cond-clause)) pure (code s)))
            (λ ((cs2 (list-of ,cond-clause)))
              (list-case cs2 (code s) (c-lit 0)
                ((c rest) (alt-case c (code s)
                            ((else k e) e)
                            ((test t e) (c-if t e (go rest))))))))
          cs)))))
(check-equal? (value-of `(seq ,my-cond (my-cond (#f 1) ((< 1 2) 2) (else 3)))) 2)
(check-equal? (value-of `(seq ,my-cond (my-cond (#f 1) (else 3)))) 3)
(check-equal? (value-of `(seq ,my-cond (my-cond))) 0)
;; An `else` the use has bound is a test, here an `int` where a `bool` is
;; wanted: the expansion does not check.
(check-regexp-match #rx"does not check"
                    (refused? `(seq ,my-cond (let ((else 5)) (my-cond (#f 1) (else 3))))))

;; `syntax-rules` of several rules: one alternative per rule, in order.
(define (srs name sig rules [lits '()]) `(define-syntax ,name ,sig (syntax-rules ,lits ,@rules)))
(define my-or-sig '(all (s world) (-> ((alt (zero) (one (code s)) (two (code s) (code s)))) pure (code s))))
(define my-or-rules
  (srs 'my-or my-or-sig '(((_) #f) ((_ e) e) ((_ e1 e2) (let ((t e1)) (if t t e2))))))
(check-equal? (value-of `(seq ,my-or-rules (my-or))) #f)
(check-equal? (value-of `(seq ,my-or-rules (my-or #t))) #t)
(check-equal? (value-of `(seq ,my-or-rules (define t #t) (my-or #f t))) #t)
;; A rule whose template adds a `bool`: an object type error, which
;; Layer 2 does not see; refused where the expansion is checked.
(check-regexp-match #rx"does not check|not the"
                    (refused? `(seq ,(srs 'my-or my-or-sig
                                          '(((_) #f) ((_ e) e) ((_ e1 e2) (let ((t e1)) (+ t e2)))))
                                    (my-or #f #t))))
;; As many rules as shapes.
(check-regexp-match #rx"2 rules, and 3 shapes"
                    (refused? `(seq ,(srs 'my-or my-or-sig '(((_) #f) ((_ e) e))) 0)))
;; Rules of different binding structure, elaborated.
(define my-let1-rules
  (srs 'my-let1 my-let1-sig '(((_ x i b) (let ((x i)) b)) ((_ e) e))))
(check-equal? (value-of `(seq ,my-let1-rules (my-let1 z 5 (+ z 1)))) 6)
(check-equal? (value-of `(seq ,my-let1-rules (my-let1 7))) 7)
(check-regexp-match #rx"does not check|not the"
                    (refused? `(seq ,(srs 'my-let1 my-let1-sig '(((_ x i b) (let ((x b)) i)) ((_ e) e))) 0)))
