;;; The FX-26 run-time environment, as Scheme.
;;;
;;; Lowering (`lower.rs`) sends each standard FX-26 name either straight to
;;; the Scheme procedure of the same meaning (`car`, `+`, `null?`, `call/cc`,
;;; ...) or to one of these, where FX-26 and Scheme differ: FX-26's mutators
;;; return the unit value, a reference is a box, and the control operations
;;; take their arguments as procedures rather than as syntax.
;;;
;;; Every name here starts with `%fx26-`. A program's own names are lowered
;;; with an `fx:` prefix, so the two can never meet.

;;; ---- unit ----
;;; Written `#u`, as FX-87 writes it; the symbol `|#u|` prints that way.
(define %fx26-unit (string->symbol "#u"))

;;; ---- references ----
(define (%fx26-new v) (%make-box v))
(define (%fx26-get r) (%box-ref r))
(define (%fx26-set r v) (%box-set! r v) %fx26-unit)

;;; ---- bloblets ----
;;; The forms lower to the `%bloblet` primitives; these are the ones whose
;;; FX-26 result differs from Scheme's.
(define (%fx26-bloblet-set! b k v) (%bloblet-set! b k v) %fx26-unit)
(define (%fx26-bloblet-set-byte! b i n) (%bloblet-set-byte! b i n) %fx26-unit)
(define (%fx26-bloblet-freeze b) (%bloblet-freeze! b #t #f) b)


;;; ---- products and sums ----
;;; Immutable, so bloblets frozen, fields and suffix, as they are made: of
;;; kind `product` (37) and `sum` (36), so that what one is can be told.
(define (%fx26-product . fields) (apply %make-frozen 37 fields))
(define (%fx26-sum tag v) (%make-frozen 36 tag v))
;; `stage` lowered (`docs/research/eval.md`): the code, with what it is
;; checked against, checked and lowered by the checker written in Rust
;; (`%fx26-stage-lower`), the datum that makes the procedure of the module
;; given `eval`, and the procedure the module: the thunk. Or the refusal.
;; A session's steps lowered (`sessions.rs`): a form checked in it, an
;; expression's datum, which makes the procedure that evaluates it, given
;; `eval`, or a definition, pending, given back as it is; one committed,
;; the datum that defines it given `eval` when the program runs the
;; initializer (`session-commit!`), and nothing more to record after.
(define (%fx26-session-check-lowered s staged given)
  (let ((made (%fx26-session-lower s staged given)))
    (if (pair? made) (%fx26-sum 'ok (%fx26-sum 'expression (eval (car made)))) made)))
(define (%fx26-session-ready-lowered s d decision)
  (let ((made (%fx26-session-commit-lower s d decision)))
    (if (pair? made)
        (%fx26-sum 'go (lambda () (eval (car made)) %fx26-unit))
        made)))
(define (%fx26-session-committed-lowered s d) (%fx26-sum 'defined (vector-ref d 2)))
(define (%fx26-stage-lowered m staged given)
  (let ((made (%fx26-stage-lower staged given)))
    (if (pair? made)
        (%fx26-sum 'ok ((eval (car made)) m))
        made)))
;; A `vsubr` (`vlambda`): Scheme's own variadic procedure, giving `f` the
;; list of its arguments; `apply`, Scheme's. (The cellular machines have
;; runtime primitives of these names, which this Scheme shadows.)
(define (%fx26-vlambda f) (lambda xs (f xs)))
;; The list copied, and so checked for a cycle (`apply` says no `spin`):
;; Scheme's `apply` copies it too, but loops on a cycle.
(define (%fx26-apply v xs) (apply v (%fx26-list-copy xs)))
(define (%fx26-no-arm v) (error "tagcase: no arm for this value" v))


;;; ---- arrays ----
;;; A bloblet with a field per element; element `i` is field `i + 2`.
(define (%fx26-make-array n fill) (%make-bloblet-filled 0 n fill))
(define (%fx26-array-ref a i) (%bloblet-ref a (+ i 2)))
(define (%fx26-array-set! a i v) (%bloblet-set! a (+ i 2) v) %fx26-unit)
(define (%fx26-array-length a) (- (%bloblet-fields a) 1))

;;; ---- pairs ----
(define (%fx26-set-car! p v) (set-car! p v) %fx26-unit)
(define (%fx26-set-cdr! p v) (set-cdr! p v) %fx26-unit)

;;; ---- delimited control ----
;;; A prompt is the `prompt` form, lowered to `call-with-continuation-prompt`
;;; directly. These are the constants.
(define (%fx26-make-prompt-tag) (make-continuation-prompt-tag 'fx26))
(define (%fx26-abort tag v) (abort-current-continuation tag v))
(define (%fx26-call/comp proc tag) (call-with-composable-continuation proc tag))
;; One-shot (`TODO.md` §98): the continuation given to `proc` fails if
;; given a value a second time.
(define (%fx26-call/one proc tag)
  (call-with-composable-continuation
    (lambda (k)
      (let ((spent #f))
        (proc (lambda (v)
                (if spent
                    (error "a one-shot continuation resumed twice")
                    (begin (set! spent #t) (k v)))))))
    tag))

;;; ---- continuation marks ----
;;; A key is any value compared with `eq?`, so a fresh pair makes one.
(define (%fx26-make-mark-key) (list 'fx26-mark-key))
(define (%fx26-with-mark key v thunk) (with-continuation-mark key v (thunk)))
(define (%fx26-first-mark key default) (continuation-mark-set-first #f key default))
(define (%fx26-current-marks key)
  (continuation-mark-set->list (current-continuation-marks) key))
(define (%fx26-marks-of k key) (continuation-mark-set->list (continuation-marks k) key))


;;; ---- data ----
;;; A datum is the Scheme value itself. The operations the ordinary
;;; procedures do not cover are runtime primitives (`%fx26-…` in
;;; `fixpt_runtime::prim`), so that cellular code can call them too.
(define (%fx26-identity x) x)

;;; ---- cost predictions, in check mode ----
;;; (`docs/research/cost-predictions.md` §4; `lower_cost.rs` emits the calls.)
;;; A call whose callee states a prediction is marked with
;;; `(vector callee-id caller records)`, each record handed as `(position d .
;;; record)`, `d` the pairs of the level before the value handed (a tail's);
;;; the callee takes the mark only if it names it. A level record is
;;; `#(info thunk names k size max exact (p . t) reported caller)`; an
;;; activation's counter `#(info thunk names k count (p . t) entries next
;;; lasts)`, each entry `#(position record d)`; `lasts`, if an entry listens,
;;; holds by position the value each walked argument had last. An iteration adds one to the
;;; count where it is, and calls `%cp-tick!` only when the count reaches
;;; `next`, the least threshold left to compare it with (-1: none). `info` is
;;; `(site what bound-as-written blame id)`.
(define %cp-key (list 'cost-prediction-call))
(define %cp-broken '())
(define %cp-undecided 0)
(define (%cp-bitlen n) (let loop ((n n) (b 0)) (if (<= n 0) b (loop (quotient n 2) (+ b 1)))))
(define (%cp-threshold p k) (expt 2 (+ (%cp-bitlen (if (< p 0) 0 p)) k)))
(define (%cp-call-mark id)
  (let ((m (continuation-mark-set-first #f %cp-key #f)))
    (if (and m (eq? (vector-ref m 0) id)) m #f)))
;; A value's size where that is O(1), by its level's kind, which its type
;; says (`LevelKind`): an array's length, a string's, a mapping's count;
;; #f for a list, or a kind not known.
(define (%cp-length v kind)
  (case kind
    ((array) (%fx26-array-length v))
    ((string) (cond ((string? v) (string-length v)) ((bytevector? v) (bytevector-length v)) (else #f)))
    ((mapping) (%fx26-eqtable-count v))
    (else #f)))
(define (%cp-size r) (if (vector-ref r 6) (vector-ref r 4) (vector-ref r 5)))
;; A level record never known: a size a bound names where no record of it is
;; made (`lower_cost`'s `cp_size`), whose comparison stays undecided.
(define %cp-never (vector #f #f '() 1 0 0 #f #f #f #f))
(define (%cp-all-known? rs) (or (null? rs) (and (vector-ref (car rs) 6) (%cp-all-known? (cdr rs)))))
;; A bound: a thunk, or a constant's `(p . threshold)` worked out in lowering.
(define (%cp-bound thunk k) (if (pair? thunk) thunk (let ((p (thunk))) (cons p (%cp-threshold p k)))))
(define (%cp-level info thunk names k id v kind)
  (let ((m (%cp-call-mark id)))
    (%cp-level-by (if m (vector-ref m 1) #f) info thunk names k v kind)))
;; A level record whose caller is known where it is made: a loop's
;; iteration, called by the loop itself, made under no mark.
(define (%cp-level-by caller info thunk names k v kind)
  (let* ((n (and v (%cp-length v kind)))
         (r (vector info thunk names k (or n 0) (or n 0) (if n #t #f) #f #f caller)))
    (%cp-settle-level r #f)
    r))
;; `by`: the walk that counted it, its `info`, or #f for a length read.
(define (%cp-settle-level r by)
  (if (and (not (vector-ref r 7)) (vector-ref r 1) (%cp-all-known? (vector-ref r 2)))
      (vector-set! r 7 (%cp-bound (vector-ref r 1) (vector-ref r 3))))
  (let ((t (vector-ref r 7)))
    (if (and t (>= (%cp-size r) (cdr t)))
        (%cp-report-level r (%cp-size r) (vector-ref r 6) by))))
;; The records a call's mark hands procedure `id`, at positions `ps` it walks.
(define (%cp-handed id ps)
  (let ((m (%cp-call-mark id)))
    (if m (%cp-at-positions (vector-ref m 2) ps) '())))
(define (%cp-at-positions es ps)
  (cond ((null? es) '())
        ((memv (car (car es)) ps) (cons (car es) (%cp-at-positions (cdr es) ps)))
        (else (%cp-at-positions (cdr es) ps))))
;; Records `rs`, handed on in a tail `d` pairs further.
(define (%cp-tail rs d)
  (map (lambda (e) (cons (car e) (cons (+ d (cadr e)) (cddr e)))) rs))
;; Those of `h` at position `j`, passed on at position `i`.
(define (%cp-pass h j i)
  (cond ((null? h) '())
        ((= (car (car h)) j) (cons (cons i (cdr (car h))) (%cp-pass (cdr h) j i)))
        (else (%cp-pass (cdr h) j i))))
;; A walking operation's count `n` of an argument, for records `rs`
;; (`(position d . record)`): with the `d` pairs before it, the size, if
;; `whole`, else a least size.
(define (%cp-feed rs by n0 whole)
  (for-each
   (lambda (e)
     (let ((r (cddr e)) (n (+ n0 (cadr e))))
       (if (> n (vector-ref r 5)) (vector-set! r 5 n))
       (if (and whole (not (vector-ref r 6)))
           (begin (vector-set! r 4 n) (vector-set! r 6 #t)))
       (%cp-settle-level r by)
       (if (vector-ref r 8) (%cp-note-most! (vector-ref r 0) (%cp-size r)))))
   rs))
;; How far `equal?` compared lists `a` and `b`: `#(n a-whole b-whole)`, `n`
;; the places equal and the first unequal, if any; each whole if it ended
;; there. A walk as far as `equal?`'s own, so no more cost than it.
(define (%cp-equal-steps a b)
  (let loop ((a a) (b b) (n 0))
    (cond ((and (pair? a) (pair? b))
           (if (%fx26-equal? (car a) (car b)) (loop (cdr a) (cdr b) (+ n 1)) (vector (+ n 1) #f #f)))
          ((or (pair? a) (pair? b)) (vector n (not (pair? a)) (not (pair? b))))
          (else (vector n #t #t)))))
(define (%cp-activate info thunk names k id own ps args)
  (let* ((m (%cp-call-mark id))
         (given (if m (%cp-at-positions (vector-ref m 2) ps) '()))
         (entries (if (and (null? own) (null? given)) '()
                      (map (lambda (e) (vector (car e) (cddr e) (cadr e)))
                           (append own given))))
         (lasts (and (pair? entries) (list->vector args)))
         (c (vector info thunk names k 0 #f entries -1 lasts)))
    (if (and thunk (%cp-all-known? names)) (vector-set! c 5 (%cp-bound thunk k)))
    ;; A tail's level has its `d` pairs before the walk begins.
    (for-each
     (lambda (e)
       (let ((r (vector-ref e 1)) (d (vector-ref e 2)))
         (if (> d (vector-ref r 5))
             (begin (vector-set! r 5 d) (%cp-settle-level r info)))))
     entries)
    (%cp-next! c)
    c))
;; A walking call's argument, of kind `kind`, measured whole: a list by its
;; pairs, the others by their length or count.
(define (%cp-measure v kind)
  (if (eq? kind 'list)
      (let loop ((v v) (n 0)) (if (pair? v) (loop (cdr v) (+ n 1)) n))
      (or (%cp-length v kind) 0)))
;; A walking call's cost `n`, against its bound.
(define (%cp-walk info thunk names k n exact)
  (if (and thunk (%cp-all-known? names))
      (let ((t (%cp-bound thunk k)))
        (if (>= n (cdr t)) (%cp-report-loop (vector info thunk names k) (car t) n exact)))))
;; The least count above the count at which a threshold is reached, of the
;; activation's and its records' (a record's `d` pairs on).
(define (%cp-next! c)
  (let ((n (vector-ref c 4)))
    (define (least best t d) (if (and t (> (- (cdr t) d) n) (or (< best 0) (< (- (cdr t) d) best))) (- (cdr t) d) best))
    (let loop ((es (vector-ref c 6)) (best (least -1 (vector-ref c 5) 0)))
      (if (pair? es)
          (loop (cdr es) (least best (vector-ref (vector-ref (car es) 1) 7) (vector-ref (car es) 2)))
          (vector-set! c 7 best)))))
;; The count has reached `next`.
(define (%cp-tick! c)
  (let ((n (vector-ref c 4)))
    (let ((t (vector-ref c 5)))
      (if (and t (= n (cdr t))) (%cp-report-loop c (car t) n #f)))
    (let loop ((es (vector-ref c 6)))
      (if (pair? es)
          (let ((r (vector-ref (car es) 1)) (m (+ n (vector-ref (car es) 2))))
            (if (> m (vector-ref r 5)) (vector-set! r 5 m))
            (let ((t (vector-ref r 7)))
              (if (and t (= m (cdr t))) (%cp-report-level r m #f (vector-ref c 0))))
            (loop (cdr es)))))
    (%cp-next! c)))
(define (%cp-done c v)
  (let ((n (vector-ref c 4)))
    (let ((t (vector-ref c 5)))
      (if (and t (>= n (cdr t))) (%cp-note-most! (vector-ref c 0) n)))
    (for-each
     (lambda (e)
       (let ((r (vector-ref e 1)) (m (+ n (vector-ref e 2))))
         (if (> m (vector-ref r 5)) (vector-set! r 5 m))
         ;; The walk reached the end: the size is its count, and the
         ;; pairs before.
         (if (and (null? (vector-ref (vector-ref c 8) (vector-ref e 0))) (not (vector-ref r 6)))
             (begin (vector-set! r 4 m) (vector-set! r 6 #t) (%cp-settle-level r (vector-ref c 0))))
         (if (vector-ref r 8) (%cp-note-most! (vector-ref r 0) (%cp-size r)))))
     (vector-ref c 6))
    (let ((thunk (vector-ref c 1)))
      (if (and thunk (not (vector-ref c 5)))
          (let ((t (%cp-bound thunk (vector-ref c 3))))
            (if (>= n (cdr t))
                (if (%cp-all-known? (vector-ref c 2))
                    (%cp-report-loop c (car t) n #t)
                    (set! %cp-undecided (+ %cp-undecided 1))))))))
  v)
(define (%cp-say . parts) (%fx26-write-err (apply string-append parts)))
(define (%cp-shown bound p)
  (let ((v (number->string p)))
    (if (string=? bound v) v (string-append bound " = " v))))
(define (%cp-observed n exact k)
  (string-append "observed " (if exact "" "at least ") (number->string n)
                 " (" (number->string (%cp-bitlen n)) " bits); k = " (number->string k)))
(define (%cp-predicted bound p)
  (string-append "predicted at most " (%cp-shown bound p) " (" (number->string (%cp-bitlen p)) " bits)"))
;; Noted as broken: the first time, said; each time, counted with the most seen.
;; An entry of `%cp-broken`: `#(info times most)`.
(define (%cp-note! info n)
  (let loop ((es %cp-broken))
    (cond ((null? es)
           (set! %cp-broken (cons (vector info 1 n) %cp-broken))
           #t)
          ((eq? (list-ref (vector-ref (car es) 0) 4) (list-ref info 4))
           (let ((e (car es)))
             (vector-set! e 1 (+ (vector-ref e 1) 1))
             (if (> n (vector-ref e 2)) (vector-set! e 2 n))
             #f))
          (else (loop (cdr es))))))
;; The most a broken site has seen, raised to `n`.
(define (%cp-note-most! info n)
  (let loop ((es %cp-broken))
    (if (pair? es)
        (if (eq? (list-ref (vector-ref (car es) 0) 4) (list-ref info 4))
            (if (> n (vector-ref (car es) 2)) (vector-set! (car es) 2 n))
            (loop (cdr es))))))
(define (%cp-report-loop c p n exact)
  (let ((info (vector-ref c 0)))
    (if (%cp-note! info n)
        (%cp-say "fixpt: cost prediction broken: " (list-ref info 0) ", " (list-ref info 1) "\n"
                 "  " (%cp-predicted (list-ref info 2) p) "; " (%cp-observed n exact (vector-ref c 3)) "\n"
                 "  blame: " (list-ref info 3) "\n"))))
(define (%cp-report-level r n exact by)
  (if (not (vector-ref r 8))
      (let ((info (vector-ref r 0)) (caller (vector-ref r 9)))
        (vector-set! r 8 #t)
        (if (%cp-note! info n)
            (%cp-say "fixpt: cost prediction broken: " (list-ref info 0) ", " (list-ref info 1) "\n"
                     "  " (%cp-predicted (list-ref info 2) (car (vector-ref r 7))) "; "
                     (%cp-observed n exact (vector-ref r 3)) "\n"
                     "  blame: the caller, "
                     (or caller "not known (called through a value whose type states no prediction)") "\n"
                     (cond ((string? by) (string-append "  counted by: " by "\n"))
                           ((pair? by) (string-append "  counted by: " (list-ref by 1) ", at " (list-ref by 0) "\n"))
                           (else "")))))))
;;; ---- cost predictions, checked by fuel ----
;;; (`--cost-prediction-fuel N`.) A predicted loop's entry runs it under
;;; `%cpf-run`, which samples the machine's steps (`%steps`) as it starts and
;;; ends. Its own steps are its run's less those of predicted loops it
;;; started, which add their whole to it through the mark `%cpf-key`
;;; (`#(steps)`): an escape leaves nothing to undo. The bound's sizes are
;;; measured before the first sample; that and the check after the last are
;;; neither the loop's nor, being in the whole it adds, its caller's.
(define %cpf-key (list 'cost-prediction-fuel))
(define (%cpf-run info thunk n k run)
  (let* ((m0 (%steps))
         (p (cond ((pair? thunk) (car thunk)) (thunk (thunk)) (else #f)))
         (s0 (%steps))
         (frame (vector 0))
         (parent (continuation-mark-set-first #f %cpf-key #f))
         (v (with-continuation-mark %cpf-key frame (run)))
         (s1 (%steps))
         (own (- (- s1 s0) (vector-ref frame 0))))
    (cond ((or (not p) (< s1 s0)) (set! %cp-undecided (+ %cp-undecided 1)))
          (else
           ;; A loop bounded by `p` runs at most `p + 1` times, the last
           ;; finding the end: `n` steps each.
           (let ((most (* n (+ (if (< p 0) 0 p) 1))))
             (if (>= own (%cp-threshold most k)) (%cpf-report info p n most own k)))))
    ;; The whole, its bookkeeping too, for the loop that started it: sampled
    ;; last, so that none of a check's own steps are charged to the caller.
    (if parent (vector-set! parent 0 (+ (vector-ref parent 0) (- (%steps) m0))))
    v))
(define (%cpf-report info p n most own k)
  (if (%cp-note! info own)
      (%cp-say "fixpt: cost prediction broken: " (list-ref info 0) ", " (list-ref info 1) "\n"
               "  predicted at most " (%cp-shown (list-ref info 2) p) ", so " (number->string n)
               " steps for each of " (number->string (+ (if (< p 0) 0 p) 1)) ": " (number->string most)
               " steps (" (number->string (%cp-bitlen most)) " bits); observed " (number->string own)
               " steps of its own (" (number->string (%cp-bitlen own)) " bits), "
               (number->string (quotient own (+ (if (< p 0) 0 p) 1))) " each; k = " (number->string k) "\n"
               "  blame: " (list-ref info 3) "\n")
      (%cp-note-most! info own)))
;; The exit summary: each site broken, how often and the most seen.
(define (%cp-summary)
  (for-each
   (lambda (e)
     (let ((info (vector-ref e 0)) (times (vector-ref e 1)))
       (%cp-say "fixpt: cost prediction summary: " (list-ref info 0) ", " (list-ref info 1)
                ": broken " (number->string times) (if (= times 1) " time" " times")
                ", at most " (number->string (vector-ref e 2)) " seen\n")))
   (reverse %cp-broken))
  (if (> %cp-undecided 0)
      (%cp-say "fixpt: cost prediction summary: " (number->string %cp-undecided)
               (if (= %cp-undecided 1) " comparison" " comparisons")
               " undecided (a size not known exactly)\n")))
