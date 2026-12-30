;;; What Rust calls of the front end (`conductor.fx`'s `front-end-entries`),
;;; at top level, after the conductor and `make-front-end` (`lib.rs`'s
;;; `front_end`): the front ends made again, and the entries named.

;; A front end of its own for `stage`, whose checking leaves the
;; program's alone: made when a program first stages code (`stage.rs`).
(define make-stage-check (lambda () (extract (make-front-end) stage-check)))
;; And one for `stage` on the evaluator (`fx-ast-eval`), made at its first,
;; given the standard environment as the front end read it (`stage.rs`).
(define make-eval-stage!
  (lambda ((standard (listof syn acyclic)))
    ((extract front-end-entries eval-stage!) standard
     (lambda () (extract (make-front-end) stage-runs)))))
;; And one for each session on a machine that runs the compilers written in
;; FX-26 (`sessions.rs`): its compiler, whose globals are the session's; how
;; a global is made in it for the driver to fill (the session's module); and
;; how a name's next definition keeps its global (one every use can take).
(define make-session-compiler
  (lambda ()
    (let ((fe (make-front-end)))
      (product (compile (extract fe session-compile)) (global (extract fe compile-new-global))
               (keep (extract fe compile-keep-global!))
               ;; And its checker (`sessions26.rs`): a step; whether re-runs wait; whether
               ;; reading a global is an effect; a global's type and users; what the steps
               ;; kept run, taken (a session on the evaluator, `eval-sessions.fx`).
               (step (extract fe session-step)) (defer (extract fe check-defer-reruns!))
               (globals-effects (extract fe check-globals-effects!))
               (redefines (extract fe check-redefines)) (take (extract fe session-take))
               ;; And a name's global, in a list, if it has one: what a phase-1
               ;; namespace's definition made (`phase1.rs`); and the names a file's macro may name.
               (cell (extract fe compile-global-cell)) (names (extract fe standard-names!))
               ;; And how far the program's front end has numbered trees, which its go past;
               ;; and whether its steps are the front end's own text (phase 1's prelude).
               (walk (extract fe session-walk!)) (own (extract fe own-reading!))))))
;; A session's front end on the evaluator, given by number, which it runs
;; the steps of as that front end checked them (`eval-sessions.fx`); and
;; told, before each step, how far this one has numbered trees.
(define eval-session! (extract front-end-entries eval-session!))
(define eval-session-sync! (extract front-end-entries eval-session-sync!))

(define parse-program (extract front-end-entries parse-program))
(define read-text-at (extract front-end-entries read-text-at))
(define own-reading! (extract front-end-entries own-reading!))
(define stale-fasl-answer (extract front-end-entries stale-fasl-answer))
(define stale-fasl-policy! (extract front-end-entries stale-fasl-policy!))
(define loaded-files! (extract front-end-entries loaded-files!))
(define includes-given! (extract front-end-entries includes-given!))
(define standard-names! (extract front-end-entries standard-names!))
(define expansions-made (extract front-end-entries expansions-made))
(define macro-source (extract front-end-entries macro-source))
(define program-walked (extract front-end-entries program-walked))
(define program-shaped (extract front-end-entries program-shaped))
(define elaborator-said (extract front-end-entries elaborator-said))
(define run-checked (extract front-end-entries run-checked))
(define run-checked-more (extract front-end-entries run-checked-more))
(define run-program (extract front-end-entries run-program))
(define native-assemble (extract front-end-entries native-assemble))
(define native-assemble-x64 (extract front-end-entries native-assemble-x64))
(define native-assemble-x64-regs (extract front-end-entries native-assemble-x64-regs))
(define native-adapter-x64 (extract front-end-entries native-adapter-x64))
(define native-assemble-arm64-regs (extract front-end-entries native-assemble-arm64-regs))
(define native-adapter-arm64 (extract front-end-entries native-adapter-arm64))
(define native-compile-x64-proc (extract front-end-entries native-compile-x64-proc))
(define native-compile-arm64-proc (extract front-end-entries native-compile-arm64-proc))
(define compile-forget-globals! (extract front-end-entries compile-forget-globals!))
(define compile-keep-global! (extract front-end-entries compile-keep-global!))
(define compile-new-global (extract front-end-entries compile-new-global))
(define compile-adopt-globals! (extract front-end-entries compile-adopt-globals!))
(define compile-adopt-broken? (extract front-end-entries compile-adopt-broken?))
(define compile-name-word! (extract front-end-entries compile-name-word!))
(define compile-defining! (extract front-end-entries compile-defining!))
(define compile-global-cell (extract front-end-entries compile-global-cell))
(define compile-checked (extract front-end-entries compile-checked))
(define compile-program (extract front-end-entries compile-program))
(define compile-note-inline! (extract front-end-entries compile-note-inline!))
(define compile-note-loaded! (extract front-end-entries compile-note-loaded!))
(define compile-registers! (extract front-end-entries compile-registers!))
(define compile-conv-native! (extract front-end-entries compile-conv-native!))
(define check-defer-reruns! (extract front-end-entries check-defer-reruns!))
(define checked-settings (extract front-end-entries checked-settings))
(define check-hold-breaks! (extract front-end-entries check-hold-breaks!))
(define check-break! (extract front-end-entries check-break!))
(define check-lines! (extract front-end-entries check-lines!))
(define check-more (extract front-end-entries check-more))
(define check-more-typed (extract front-end-entries check-more-typed))
(define check-text-typed (extract front-end-entries check-text-typed))
(define import-types (extract front-end-entries import-types))
(define check-program (extract front-end-entries check-program))
(define check-macro-uses! (extract front-end-entries check-macro-uses!))
(define keys-mirrored! (extract front-end-entries keys-mirrored!))
(define check-global-shapes! (extract front-end-entries check-global-shapes!))
(define checked-tops (extract front-end-entries checked-tops))
(define checked-reps (extract front-end-entries checked-reps))
(define checked-reps-again (extract front-end-entries checked-reps-again))
(define check-conv-native! (extract front-end-entries check-conv-native!))
(define check-globals-effects! (extract front-end-entries check-globals-effects!))
(define check-built-in! (extract front-end-entries check-built-in!))
(define check-syscalls! (extract front-end-entries check-syscalls!))
(define kept-code! (extract front-end-entries kept-code!))
(define check-marked-open! (extract front-end-entries check-marked-open!))
(define checked-effects (extract front-end-entries checked-effects))
(define checked-extracts (extract front-end-entries checked-extracts))
(define checked-reshapes! (extract front-end-entries checked-reshapes!))
(define checked-withs! (extract front-end-entries checked-withs!))
(define k-ok (extract front-end-entries k-ok))
(define k-err (extract front-end-entries k-err))
(define k-done (extract front-end-entries k-done))
