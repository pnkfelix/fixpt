;;; One checker for macros, step 2b: the elaborator's worlds, types and terms
;;; (`macros-elaborate.fx`, which loads this file and gives on what it loads;
;;; `macros/elaborate.rs`'s `W`, `Ty` and `Term`):
;;; worlds proposed and unified, the library's types read from a translation's text, and terms
;;; written out, the same text as the Rust elaborator's.

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
(define own-module ((proj (load-module "fx26:macros-library-own.fx") rs re rm rc rp)))
(define templates-module (with own-module templates-module))
(define macros-module (with templates-module macros-module))
(define files-module (with macros-module files-module))
(define align-module (with files-module align-module))
(define worlds-module (with align-module worlds-module))
(import worlds-module spaced (type families))
(import templates-module fam-name words-of inner shape-number nth-family count-families mac-sort?
        datum-type?)
(define-type strs (listof string acyclic))
;; The clause's result's type, which `m-fresh` makes; and the effect of a clause with loops.
(define el-result-lib (ref string rs) (new ""))
(define el-eff (ref string rs) (new ""))

;;; ------------------------------------------------------------ types and worlds

;; A world: one of the clause's, `wN`, or one proposed, `?N`, bound in `el-binds` once proposed.
(define el-binds (ref (listof (tupleof string string) acyclic) rs) (new nil))
(define el-count (ref int rs) (new 0))
(define fresh! (->* () string)
  (lambda ()
    (let ((k (get el-count))) (begin (set el-count (+ k 1)) (string-append "?" (int->string k))))))
(define var? (->* (string) bool) (lambda (w) (char=? (string-ref w 0) #\?)))
(define bound-to (->* (string (listof (tupleof string string) acyclic)) strs)
  (lambda (w bs)
    (cond ((null? bs) nil)
          ((string=? w (extract (car bs) 1)) (list (extract (car bs) 2)))
          (else (bound-to w (cdr bs))))))
(define world-found (->* (string) string)
  (lambda (w)
    (if (var? w)
        (let ((b (bound-to w (get el-binds)))) (if (null? b) w (world-found (car b))))
        w)))
;; Worlds `a` and `b` one, if they may be; else left as they are.
(define unify! (->* (string string) unit)
  (lambda (a b)
    (let ((x (world-found a)) (y (world-found b)))
      (cond ((var? x) (if (string=? x y) #u (set el-binds (cons (tuple x y) (get el-binds)))))
            ((var? y) (set el-binds (cons (tuple y x) (get el-binds))))
            (else #u)))))
(define unify-all! (->* (strs strs) unit)
  (lambda (a b)
    (if (or (null? a) (null? b)) #u (begin (unify! (car a) (car b)) (unify-all! (cdr a) (cdr b))))))
;; A world of the clause's type: one proposed and left open is a world of its own, `vN`.
(define type-world (->* (string) string)
  (lambda (w)
    (let ((f (world-found w)))
      (if (var? f) (string-append "v" (substring f 1 (string-length f))) f))))

;; A type of the library, read from a translation's text: 0 a sort (`code`, `binder`, …), its
;; name; 1 a family, its shape's text; each with its worlds; 2 a datum; 3 another, its text.
(define-type ty (tupleof int string strs))
(define sort-word? (->* (string) bool)
  (lambda (h)
    (or (string=? h "code") (string=? h "lambda-code") (string=? h "ident") (string=? h "desc")
        (string=? h "binder") (string=? h "dbinder") (string=? h "pbinder")
        (string=? h "form") (mac-sort? h))))
(define nested? (->* (strs) bool)
  (lambda (ws)
    (and (not (null? ws))
         (or (has-paren? (car ws) 0) (nested? (cdr ws))))))
(define has-paren? (->* (string int) bool)
  (lambda (w i)
    (and (< i (string-length w))
         (or (char=? (string-ref w i) #\() (char=? (string-ref w i) #\)) (has-paren? w (+ i 1))))))
;; Type text `t` read, its `shapeK`s of `fs`, its worlds as written.
(define ty-of (->* (string families) ty)
  (lambda (t fs)
    (if (not (char=? (string-ref t 0) #\())
        (if (datum-type? t)
            (tuple 2 "" nil)
            (tuple 3 t nil))
        (let* ((ws (words-of (inner t))) (h (car ws)) (k (shape-number h)))
          (cond ((nested? (cdr ws)) (tuple 3 t nil))
                ((>= k 0) (if (< k (count-families fs))
                              (tuple 1 (extract (nth-family fs k) 1) (cdr ws))
                              (tuple 3 t nil)))
                ((sort-word? h) (tuple 0 h (cdr ws)))
                (else (tuple 3 t nil)))))))
(define sort-ty? (->* (ty string) bool)
  (lambda (t h) (and (= (extract t 1) 0) (string=? (extract t 2) h))))
;; Type `t` as the library writes it, its worlds as proposed.
(define lib-ty (->* (ty) string)
  (lambda (t)
    (cond ((= (extract t 1) 0)
           (string-append "(m-" (extract t 2) " " (spaced (type-worlds (extract t 3))) ")"))
          ((= (extract t 1) 1)
           (string-append "(" (fam-name (extract t 2)) " " (spaced (type-worlds (extract t 3)))
                          ")"))
          ((= (extract t 1) 2) "datum")
          (else (extract t 2)))))
(define type-worlds (->* (strs) strs)
  (lambda (ws) (if (null? ws) nil (cons (type-world (car ws)) (type-worlds (cdr ws))))))

;;; ------------------------------------------------------------ terms

;; A term: a parameter, a quoted datum, or a constructor applied to its worlds and arguments.
;; Or an own binder made: its name, the world it is from, and its own world, around what is in
;; its scope.
;; A name the user wrote (a part's, a template's own binder's, one from outside the macro a
;; template defines), as the witness binds it: `%:` before it, as the writer writes a symbol.
;; Apart from every name the witness makes and the library defines, none of which begins `%:`,
;; and one name the user's alone, whatever it is (`elaborate.rs`'s `user_var`).
(define user-var (->* (string) string)
  (lambda (n) (%written (§string->symbol (string-append "%:" n)))))
(define user (->* (string) term) (lambda (n) (t-var (user-var n))))
(define-datatype term
  (t-var string) (t-quote string) (t-app string strs (listof term acyclic))
  (t-fresh string string string term)
  ;; A template's `T ...` over a group (`elaborate.rs`'s `Term::Loop`): its name, where along the
  ;; group's binders it is ("" if they are none), the group's family, the family it builds, the
  ;; world it starts at, the group, and its body; a group taken apart (`Term::Case`); and a family
  ;; value cast (`Term::Cast`).
  (t-loop string string ty ty string term term)
  (t-case ty ty string (listof (tupleof string strs term) acyclic))
  (t-cast ty string string string term)
  ;; A description of the first world where one of the second is wanted (`Term::Moved`).
  (t-moved string string term)
  ;; A template's own binder under an ellipsis, made in each repetition, and the form around the
  ;; list it binds (`Term::OwnLoop`): its number, its worlds where a repetition is and where the
  ;; list ends, where it starts; the group's family, the list's, the form's type; the group;
  ;; whether its end's arm is first, the repeated member's parameters, what the list's end makes,
  ;; the repetition; the binder's parameter and world; the family of a list of code, its end's
  ;; constructor and its member's, whether the end's arm is first; and the form.
  (t-own-loop string string string string ty ty ty term bool strs term term string string string
              string string bool term)
  ;; A list of a use's binders, by ellipsis, placed under the template's own binders, and the form
  ;; around it (`Term::UseLoop`): its number, the world where the list ends, where it starts, where
  ;; the group ends; the group's family, the list's, the form's type; the group; whether its end's
  ;; arm is first, the repeated member's own world and parameters, what the list makes with no
  ;; element, code of where the group ends lifted there; the first element, the rest; the form.
  (t-use-loop string string string string ty ty ty term bool string strs term term term term term))
(define-type terms (listof term acyclic))
;; An own binder's loop being elaborated (`elaborate.rs`'s `LoopAt`): its number, the binder's
;; name, the worlds where a repetition is and where the list ends, where it starts, how many loops
;; are around its repetition, whether its repetition is being elaborated, and the world of the
;; binder it made ("" if none); innermost first. The own binders' names bound under an ellipsis,
;; by the first pass; the worlds of those made in each repetition; the loops elaborated whose form
;; is not yet, innermost first.
(define-type loop-at (tupleof string string string string string int bool string))
(define el-loops-at (ref (listof loop-at acyclic) rs) (new nil))
(define el-loop-names (ref strs rs) (new nil))
(define el-looped (ref strs rs) (new nil))
(define el-pending (ref terms rs) (new nil))
;; Each world left open where `t` moves a description (outermost first), proposed: the world on
;; the move's other side (`elaborate.rs`'s `settle`).
(define settled! (->* (term) unit)
  (lambda (t)
    (tagcase t
      (t-moved (have want inner)
        (begin
          (if (or (var? (world-found have)) (var? (world-found want))) (unify! have want) #u)
          (settled! inner)))
      (t-fresh (n from own inner) (settled! inner))
      (t-cast (t end same at v) (settled! v))
      (t-loop (name at scrut built start group body) (begin (settled! body) (settled! group)))
      (t-case (t built scrut arms) (settled-arms! arms))
      (t-app (c ws args) (settled-each! args))
      (t-own-loop (n at en st sc bu an group ef ps et arm v fk rf r0 r1 rfe form)
        (begin (settled! form) (settled! group) (settled! et) (settled! arm)))
      (t-use-loop (n en st fr sc bu an group ef po ps et le fi re form)
        (begin (settled! form) (settled! group) (settled! et) (settled! le) (settled! fi)
               (settled! re)))
      (else y #u))))
(define settled-arms! (->* ((listof (tupleof string strs term) acyclic)) unit)
  (lambda (as)
    (if (null? as) #u (begin (settled! (extract (car as) 3)) (settled-arms! (cdr as))))))
(define settled-each! (->* (terms) unit)
  (lambda (ts) (if (null? ts) #u (begin (settled! (car ts)) (settled-each! (cdr ts))))))
;; Term `t` written, its worlds as proposed; each left open onto `el-open`.
(define el-open (ref strs rs) (new nil))
(define rendered (->* (term) string)
  (lambda (t)
    (tagcase t
      (t-var (n) n)
      (t-quote (d) (string-append "'" d))
      (t-fresh (n from own inner)
        (let* ((f (type-world from)) (u (opened! (list f))) (i (rendered inner)))
          (string-append "((proj m-fresh " f " " (get el-result-lib) ") (plambda ((" own " type)) "
                         "(lambda ((" n " (m-own " f " " own "))) " i ")))")))
      (t-loop (name at scrut built start group body)
        (let* ((sig (string-append "(subr " (get el-eff) " (" (lib-ty-open scrut) ") "
                                   (lib-ty-open built) ")"))
               (b (rendered body)) (g (rendered group)))
          (if (string=? at "")
              (string-append "(letrec ((" name " " sig " (lambda (%g) " b "))) (" name " " g "))")
              (string-append "(letrec ((" name " (poly ((" at " type)) " sig ") (plambda ((" at
                             " type)) (lambda (%g) " b ")))) ((proj " name " " (type-world start)
                             ") " g "))"))))
      (t-case (t built scrut arms)
        (let* ((ws (type-worlds (extract t 3))) (b (lib-ty-open built)) (as (arms-rendered arms)))
          (string-append "((proj " (fam-name (extract t 2)) "-case " (spaced ws) " " b " "
                         (get el-eff) ") " scrut " " (spaced as) ")")))
      (t-cast (t end same at v)
        (let* ((x (rendered v)) (to (worlds-open (extract t 3))) (e (world-open end)))
          (string-append "((proj " (fam-name (extract t 2)) "-cast " (spaced (cast-from to at e))
                         " " (spaced to) ") " (spaced (cast-sames to at same)) " " x ")")))
      (t-moved (have want t)
        (if (string=? (type-world have) (type-world want))
            (rendered t)
            (let* ((h (world-open have)) (w (world-open want)))
              (string-append "((proj m-desc-moved " h " " w ") " (rendered t) ")"))))
      (t-app (c ws args)
        (let* ((tw (type-worlds ws))
               (u (opened! tw))
               (f (if (null? tw) c (string-append "(proj " c " " (spaced tw) ")")))
               (as (rendered-each args)))
          (string-append "(" f (if (null? as) "" " ") (spaced as) ")")))
      (t-own-loop (n at en st sc bu an group ef ps et arm v fk rf r0 r1 rfe form)
        (own-loop-rendered n at en st sc bu an group ef ps et arm v fk rf r0 r1 rfe form))
      (t-use-loop (n en st fr sc bu an group ef po ps et le fi re form)
        (use-loop-rendered n en st fr sc bu an group ef po ps et le fi re form)))))
;; A `t-use-loop` written (`elaborate.rs`'s `render_use_loop`).
(define use-loop-rendered
  (->* (string string string string ty ty ty term bool string strs term term term term term) string)
  (lambda (n en st fr sc bu an group ef po ps et le fi re form)
    (let* ((eff (get el-eff)) (a (lib-ty-open an)) (built (lib-ty-open bu)) (from (world-open fr))
           (start (world-open st))
           (k-ty (string-append "(poly ((" en " type)) (subr " eff " (" built " "
                                (lift-ty eff from en) ") " a "))"))
           (gws (type-worlds (extract sc 3)))
           (end-arm (string-append "(lambda (q" n ") ((proj %k" n " " start ") " (rendered et)
                                   " (lambda (%c) " (rendered le) ")))"))
           (r (rendered re)) (f1 (rendered fi))
           (one (string-append "(lambda (" (spaced ps) ") ((proj %k" n " " from ") (let ((%rest" n
                               " " r ")) " f1 ") (lambda (%c) %c)))"))
           (one (if (string=? po "") one (string-append "(plambda ((" po " type)) " one ")")))
           (g (rendered group))
           (case (string-append "((proj " (fam-name (extract sc 2)) "-case " (spaced gws) " " a " "
                                eff ") " g " " (if ef (string-append end-arm " " one)
                                                   (string-append one " " end-arm))
                                ")"))
           (f (rendered form)))
      (string-append "((lambda ((%k" n " " k-ty ")) " case ") (plambda ((" en " type)) (lambda (%cl"
                     n " %lifte" n ") " f ")))"))))
;; A `t-own-loop` written (`elaborate.rs`'s `render_own_loop`).
(define own-loop-rendered
  (->* (string string string string ty ty ty term bool strs term term string string string string
        string bool term)
       string)
  (lambda (n at en st sc bu an group ef ps et arm v fk refs r0 r1 rfe form)
    (let* ((eff (get el-eff)) (rf (fam-name refs)) (s (world-open st)) (a (lib-ty-open an))
           (scrut (lib-ty-open sc)) (built (lib-ty-open bu))
           (pa (string-append "pa" n)) (pf (string-append "pf" n)) (pp (string-append pa " " pf))
           (push-end (string-append "(lambda () ((proj " r1 " " pf ") ((proj m-ref " pp ") ((proj "
                                    "m-own-binder " pp ") %t)) ((proj " r0 " " pf "))))"))
           (push-one (string-append "(lambda (%c %rest) ((proj " r1 " " pf ") ((proj m-weaken " pp
                                    ") %t %c) ((proj %push" n " " pp ") %t %rest)))"))
           (push (string-append "(%push" n " (poly ((" pa " type) (" pf " type)) (subr " eff
                                " ((m-own " pp ") (" rf " " pa ")) (" rf " " pf "))) (plambda (("
                                pa " type) (" pf " type)) (lambda (%t %rs) ((proj " rf "-case " pa
                                " (" rf " " pf ") " eff ") %rs "
                                (if rfe (string-append push-end " " push-one)
                                    (string-append push-one " " push-end))
                                "))))"))
           (k-ty (string-append "(poly ((" en " type)) (subr " eff " (" built " (" rf " " en ") "
                                (lift-ty eff s en) ") " a "))"))
           (go-ty (string-append "(poly ((" at " type)) (subr " eff " (" scrut " "
                                 (lift-ty eff s at) " (" rf " " at ") " k-ty ") " a "))"))
           (gws (type-worlds (extract sc 3)))
           (end-arm (string-append "(lambda () ((proj %k" n " " at ") " (rendered et) " %refs" n
                                   " %lift" n "))"))
           (then (string-append "(plambda ((" en " type)) (lambda (%cl" n " %refs" n " %lifte" n
                                ") ((proj %k" n " " en ") " (rendered arm) " %refs" n " %lifte" n
                                ")))"))
           (next (string-append "((proj %go" n " " fk ") %r" n " (lambda (%c) ((proj m-weaken " at
                                " " fk ") " v " (%lift" n " %c))) ((proj %push" n " " at " " fk ") "
                                v " %refs" n ") " then ")"))
           (one-arm (string-append "(lambda (" (spaced ps) ") ((proj m-fresh " at " " a
                                   ") (plambda ((" fk " type)) (lambda ((" v " (m-own " at " " fk
                                   "))) " next "))))"))
           (case (string-append "((proj " (fam-name (extract sc 2)) "-case " (spaced gws) " " a " "
                                eff ") %g " (if ef (string-append end-arm " " one-arm)
                                                (string-append one-arm " " end-arm))
                                ")"))
           (go (string-append "(%go" n " " go-ty " (plambda ((" at " type)) (lambda (%g %lift" n
                              " %refs" n " %k" n ") " case ")))"))
           (f (rendered form)) (g (rendered group)))
      (string-append "(letrec (" push " " go ") ((proj %go" n " " s ") " g " (lambda (%c) %c) "
                     "((proj " r0 " " s ")) (plambda ((" en " type)) (lambda (%cl" n " %refs" n
                     " %lifte" n ") " f "))))"))))
(define lift-ty (->* (string string string) string)
  (lambda (eff s w) (string-append "(subr " eff " ((m-code " s ")) (m-code " w "))")))
(define arms-rendered (->* ((listof (tupleof string strs term) acyclic)) strs)
  (lambda (as)
    (if (null? as)
        nil
        (let* ((b (rendered (extract (car as) 3)))
               (l (string-append "(lambda (" (spaced (extract (car as) 2)) ") " b ")"))
               (a (if (string=? (extract (car as) 1) "")
                      l
                      (string-append "(plambda ((" (extract (car as) 1) " type)) " l ")"))))
          (cons a (arms-rendered (cdr as)))))))
;; World `w` as proposed, left open onto `el-open` if it is; each of `ws`.
(define world-open (->* (string) string)
  (lambda (w) (let ((n (type-world w))) (begin (opened! (list n)) n))))
(define worlds-open (->* (strs) strs)
  (lambda (ws)
    (if (null? ws) nil (let ((w (world-open (car ws)))) (cons w (worlds-open (cdr ws)))))))
(define lib-ty-open (->* (ty) string)
  (lambda (t)
    (begin (if (< (extract t 1) 2) (begin (worlds-open (extract t 3)) #u) #u) (lib-ty t))))
;; A cast's worlds: from those where the binders end, `end` where `to` has `at`; and its words that
;; they are one, `same` there, elsewhere the same world.
(define cast-from (->* (strs string string) strs)
  (lambda (to at end)
    (if (null? to)
        nil
        (cons (if (string=? (car to) at) end (car to)) (cast-from (cdr to) at end)))))
(define cast-sames (->* (strs string string) strs)
  (lambda (to at same)
    (if (null? to)
        nil
        (cons (if (string=? (car to) at) same (string-append "((proj m-refl " (car to) "))"))
              (cast-sames (cdr to) at same)))))
(define rendered-each (->* (terms) strs)
  (lambda (ts)
    (if (null? ts) nil (let ((x (rendered (car ts)))) (cons x (rendered-each (cdr ts)))))))
(define opened! (->* (strs) unit)
  (lambda (ws)
    (if (null? ws)
        #u
        (begin
          (if (and (char=? (string-ref (car ws) 0) #\v) (not (str-in? (car ws) (get el-open))))
              (set el-open (append (get el-open) (list (car ws))))
              #u)
          (opened! (cdr ws))))))
(define str-in? (->* (string strs) bool)
  (lambda (x xs) (and (not (null? xs)) (or (string=? x (car xs)) (str-in? x (cdr xs))))))
