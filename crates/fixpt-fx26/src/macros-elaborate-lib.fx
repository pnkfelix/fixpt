;;; The elaborator's view of the library (`macros-elaborate.fx`, below it): its entries indexed,
;;; each constructor's name, whether a template part fits a signature, and a family member's arm;
;;; as `macros/elaborate.rs` has them. On top of `macros-inner.fx`, which it loads and gives on,
;;; so that the elaborator's state is one. Also what places a pattern variable where a part is
;;; wanted (`param`), an own binder referred to, and a family's value weakened, none of which
;;; elaborates a template.

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
(define inner-module ((proj (load-module "fx26:macros-inner.fx") rs re rm rc rp)))
(define terms-module (with inner-module terms-module))
(define templates-module (with terms-module templates-module))
(define macros-module (with templates-module macros-module))
(define files-module (with macros-module files-module))
(define align-module (with files-module align-module))
(define types-module (with align-module types-module))
(define parser-module (with types-module parser-module))
(define reader-types (with parser-module reader-types))
(define worlds-module (with align-module worlds-module))
(import reader-types vec (type syn))
(import parser-module syn-symbol? syn-symbol len nth (type syns-a))
(import types-module split syn-nil? s-pair s-import s-export s-nil s-literal s-mark s-bvar s-dvar
        s-label literal-word-syn? show-syn s-data s-leaf s-kind s-var s-mu s-many s-union
        proper-items
        (type sty))
(import worlds-module (type families said-params))
(import templates-module kernel-entries fam-name words-of inner head-of lib-subs mac-word?
        kernel-families (type entry))
(import terms-module world-found unify! ty-of bound-to fresh! sort-ty? str-in? t-var t-app
        t-own-loop t-use-loop t-moved unify-all! var? el-loop-names el-loops-at el-pending
        (type ty strs term terms loop-at))
(import inner-module last-param not-in params-why no! last-syn el-groups el-params el-ok? names-in
        only-in member-car same-names ty-count entry-count length own-at-world dref el-not-yet
        evidence binder-lifted el-lifted past-use? reaches? scope-of sub-pair? weakened within-rib?
        param-of group-var? el-own-dnames typed (type scope scopes))

;;; ------------------------------------------------------------ the library, indexed

;; The library's entries (`kernel-entries`): a kernel form's (0) or definition's (1) members, by
;; the name before their `/i`, in their names' order; a family's (2), by its text, in order.
(define candidates (->* (int string) (listof entry acyclic))
  (lambda (kind h) (by-name (entries-of kind h (get kernel-entries)) nil)))
(define entries-of (->* (int string (listof entry acyclic)) (listof entry acyclic))
  (lambda (kind h es)
    (cond ((null? es) nil)
          ((and (= (extract (car es) 1) kind)
                (string=? h (if (= kind 2) (extract (car es) 2) (head-of (extract (car es) 2)))))
           (cons (car es) (entries-of kind h (cdr es))))
          (else (entries-of kind h (cdr es))))))
(define entry-key (->* (entry) string)
  (lambda (e)
    (if (= (extract e 1) 2)
        (string-append (padded (int->string (extract e 3))) (extract e 2))
        (extract e 2))))
(define padded (->* (string) string)
  (lambda (s) (if (>= (string-length s) 6) s (padded (string-append "0" s)))))
(define by-name (->* ((listof entry acyclic) (listof entry acyclic)) (listof entry acyclic))
  (lambda (es out) (if (null? es) out (by-name (cdr es) (entry-into (car es) out)))))
(define entry-into (->* (entry (listof entry acyclic)) (listof entry acyclic))
  (lambda (e out)
    (cond ((null? out) (list e))
          ((string<? (entry-key e) (entry-key (car out))) (cons e out))
          (else (cons (car out) (entry-into e (cdr out)))))))
;; Entry `e`'s constructor's name in the library.
(define ctor (->* (entry) string)
  (lambda (e)
    (cond ((= (extract e 1) 0) (string-append "k-" (extract e 2)))
          ((= (extract e 1) 1) (string-append "kd-" (extract e 2)))
          ((= (extract e 1) 3) (string-append "u-" (extract e 2)))
          ((= (extract e 1) 4) (string-append "m-mac" (int->string (extract e 3)) "-use"))
          (else (string-append (fam-name (extract e 2)) "-" (int->string (extract e 3)))))))
;; The members of `es` whose last part is not (`end`), or is, of family `gf`.
(define members-ending (->* ((listof entry acyclic) string bool) (listof entry acyclic))
  (lambda (es gf end)
    (cond ((null? es) nil)
          ((eq? end (not (recursive? (car es) gf)))
           (cons (car es) (members-ending (cdr es) gf end)))
          (else (members-ending (cdr es) gf end)))))
(define recursive? (->* (entry string) bool)
  (lambda (e gf)
    (let ((ps (extract e 5)))
      (and (not (null? ps))
           (let ((t (ty-of (extract (last-param ps) 2) (extract e 8))))
             (and (= (extract t 1) 1) (string=? (extract t 2) gf)))))))
;; Each of `hs` one with `tws`' world, or, where that is `at` along a chain, with `to`.
(define rest-unified! (->* (strs strs bool string string) unit)
  (lambda (hs tws chain at to)
    (if (or (null? hs) (null? tws))
        #u
        (begin
          (if (and chain (string=? (world-found (car tws)) at)) (unify! (car hs) to)
              (unify! (car hs) (car tws)))
          (rest-unified! (cdr hs) (cdr tws) chain at to)))))
(define found-each (->* (strs) strs)
  (lambda (ws) (if (null? ws) nil (cons (world-found (car ws)) (found-each (cdr ws))))))
(define ends-at (->* (strs string string) strs)
  (lambda (tws at end)
    (if (null? tws)
        nil
        (cons (if (string=? (world-found (car tws)) at) end (car tws))
              (ends-at (cdr tws) at end)))))
;; Member `e`'s arm (`elaborate.rs`'s `arm_types`), the value's worlds `ws`: its own world, named
;; `own` ("" if none); the worlds it is told are one; its parts' types (none if it has two worlds
;; of its own).
(define-type pairs (listof (tupleof string string) acyclic))
(define arm-types (->* (entry strs string) (tupleof string pairs (listof ty acyclic)))
  (lambda (e ws own)
    (let* ((r (cdr (words-of (inner (extract e 6))))) (sg (sigma-of r ws nil nil))
           (extra (not-in (extract e 7) (firsts (extract sg 1))))
           (sigma (if (null? extra) (extract sg 1)
                      (append (extract sg 1) (list (tuple (car extra) own))))))
      (if (and (not (null? extra)) (not (null? (cdr extra))))
          (tuple "" nil nil)
          (tuple (if (null? extra) "" own) (extract sg 2)
                 (instanced-each (extract e 5) (firsts sigma) (seconds sigma) (extract e 8)))))))
(define sigma-of (->* (strs strs (listof (tupleof string string) acyclic)
                       (listof (tupleof string string) acyclic))
                      (tupleof (listof (tupleof string string) acyclic)
                               (listof (tupleof string string) acyclic)))
  (lambda (r ws sigma same)
    (if (or (null? r) (null? ws))
        (tuple sigma same)
        (let ((to (bound-to (car r) sigma)))
          (if (null? to)
              (sigma-of (cdr r) (cdr ws) (append sigma (list (tuple (car r) (car ws)))) same)
              (sigma-of (cdr r) (cdr ws) sigma (append same (list (tuple (car ws) (car to))))))))))
(define firsts (->* ((listof (tupleof string string) acyclic)) strs)
  (lambda (ps) (if (null? ps) nil (cons (extract (car ps) 1) (firsts (cdr ps))))))
(define seconds (->* ((listof (tupleof string string) acyclic)) strs)
  (lambda (ps) (if (null? ps) nil (cons (extract (car ps) 2) (seconds (cdr ps))))))
;; Whether `s` has the structure of signature `t`: its pairs, `()` and words; and its other parts,
;; in order.
(define fits (->* (sty syn) (tupleof bool syns-a))
  (lambda (t s)
    (tagcase t
      (s-pair (a d)
        (let ((p (if (tagcase s (vec (i d a b x) #t) (else y #f)) nil (split s))))
          (if (null? p)
              (tuple #f nil)
              (let ((x (fits a (car p))))
                (if (not (extract x 1))
                    (tuple #f nil)
                    (let ((y (fits d (car (cdr p)))))
                      (tuple (extract y 1) (append (extract x 2) (extract y 2)))))))))
      (s-import (u b) (fits u s))
      (s-export (u b) (fits u s))
      (s-nil () (tuple (syn-nil? s) nil))
      (s-literal (w) (tuple (and (syn-symbol? s) (symbol=? (syn-symbol s) w)) nil))
      (s-mark (w k) (tuple (and (syn-symbol? s) (symbol=? (syn-symbol s) w)) nil))
      ;; A binder is a name: `(x T)` is no untyped parameter.
      (s-bvar () (tuple (syn-symbol? s) (list s)))
      (s-dvar () (tuple (syn-symbol? s) (list s)))
      ;; A label is no word the kernel's forms read by name.
      (s-label () (tuple (not (literal-word-syn? s)) (list s)))
      (else y (tuple #t (list s))))))
;; Why the clause's parameters or families cannot be written yet, the first; "" if they can.
(define first-why (->* (said-params families) string)
  (lambda (ps fs)
    (let ((p (params-why ps fs)))
      (if (string=? p "") (families-why fs) p))))
(define families-why (->* (families) string)
  (lambda (fs)
    (cond ((null? fs) "")
          ((null? (candidates 2 (extract (car fs) 1)))
           (string-append "a family the kernel has not, `" (extract (car fs) 1) "`: not yet"))
          (else (families-why (cdr fs))))))

;;; ------------------------------------------------------------ an entry's types

;; Why a use of macro `h` is not elaborated, by `ws`; entries `es` of sort `sort`.
(define use-why (->* (string (listof (tupleof string string) acyclic)) string)
  (lambda (h ws)
    (cond ((null? ws) "not yet") ((string=? h (extract (car ws) 1)) (extract (car ws) 2))
          (else (use-why h (cdr ws))))))
(define named-in? (->* (string (listof (tupleof string string) acyclic)) bool)
  (lambda (h ws)
    (and (not (null? ws)) (or (string=? h (extract (car ws) 1)) (named-in? h (cdr ws))))))
(define of-sort (->* ((listof entry acyclic) string) (listof entry acyclic))
  (lambda (es sort)
    (cond ((null? es) nil)
          ((string=? sort (car (words-of (inner (extract (car es) 6)))))
           (cons (car es) (of-sort (cdr es) sort)))
          (else (of-sort (cdr es) sort)))))
(define last-ty (->* ((listof ty acyclic)) ty)
  (lambda (ts) (if (null? (cdr ts)) (car ts) (last-ty (cdr ts)))))
;; Entry `e`'s parameters' and result's types, its worlds made new; and those worlds.
(define instance (->* (entry) (tupleof (listof ty acyclic) ty strs))
  (lambda (e)
    (let* ((names (extract e 7)) (fresh (fresh-each names)) (fs (extract e 8)))
      (tuple (instanced-each (extract e 5) names fresh fs)
             (instanced (ty-of (extract e 6) fs) names fresh)
             fresh))))
;; Types `ts` of an entry, its worlds `names` made new, `fresh` (`instance`).
(define fresh-each (->* (strs) strs)
  (lambda (ns) (if (null? ns) nil (let ((w (fresh!))) (cons w (fresh-each (cdr ns)))))))
(define instanced-each (->* (said-params strs strs families) (listof ty acyclic))
  (lambda (ps names fresh fs)
    (if (null? ps)
        nil
        (cons (instanced (ty-of (extract (car ps) 2) fs) names fresh)
              (instanced-each (cdr ps) names fresh fs)))))
(define instanced (->* (ty strs strs) ty)
  (lambda (t names fresh)
    (if (< (extract t 1) 2)
        (tuple (extract t 1) (extract t 2) (renamed (extract t 3) names fresh))
        t)))
(define renamed (->* (strs strs strs) strs)
  (lambda (ws names fresh)
    (if (null? ws) nil (cons (renamed-one (car ws) names fresh) (renamed (cdr ws) names fresh)))))
(define renamed-one (->* (string strs strs) string)
  (lambda (w names fresh)
    (cond ((null? names) w)
          ((string=? w (car names)) (car fresh))
          (else (renamed-one w (cdr names) (cdr fresh))))))

;;; ------------------------------------------------------------ a group taken apart

;; Whether `s` is `(t ... . rest)`.
(define dotted-tail? (->* (syn) bool)
  (lambda (s)
    (let ((p (split s)))
      (and (not (null? p))
           (let ((q (split (car (cdr p)))))
             (and (not (null? q)) (syn-symbol? (car q))
                  (string=? (symbol->string (syn-symbol (car q))) "...")))))))
;; Group `g` taken apart in the `n`th loop's arms, its value of worlds `ws`, the repeated member's
;; own world named `next` (`elaborate.rs`'s `take_apart`): its end, its repeated member, that
;; one's own world and parameters (the group's elements' pattern variables put in scope), and the
;; group's members; in a list of one, none where it cannot be.
(define-type taken (tupleof entry entry string strs (listof entry acyclic)))
(define take-apart (->* (scope int strs string) (listof taken acyclic))
  (lambda (g n ws next)
    (let* ((gf (extract (extract g 2) 2)) (gms (candidates 2 gf))
           (ends (members-ending gms gf #t)) (ones (members-ending gms gf #f)))
      (cond
        ((null? gms)
         (begin (no! (string-append "a family the kernel has not, `" gf "`: not yet")) nil))
        ((not (and (not (null? ends)) (null? (cdr ends)) (not (null? ones)) (null? (cdr ones))))
         (begin (no! (string-append "a list by ellipsis of a family of "
                                    (int->string (entry-count gms 0)) " members: not yet"))
                nil))
        ((not (null? (extract (car ends) 5)))
         (begin (no! "a list by ellipsis whose end has parts: not yet") nil))
        (else
          (let* ((arm (arm-types (car ones) ws next))
                 (params (extract arm 3)) (car-sig (member-car (extract (car ones) 4))))
            (cond
              ((null? params)
               (begin (no! "a list by ellipsis whose member has two worlds of its own: not yet")
                      nil))
              ((null? car-sig)
               (begin (no! "a list by ellipsis whose member is not a pair: not yet") nil))
              (else
                (let ((fit (fits (car car-sig) (extract g 3))))
                  (if (not (and (extract fit 1)
                                (= (+ (len (extract fit 2)) 1) (ty-count params 0))))
                      (begin (no! (string-append "`" (show-syn (extract g 3)) "`, a list by "
                                                 "ellipsis's elements, the family's member does "
                                                 "not fit: not yet"))
                             nil)
                      (let* ((ps0 (same-names n (extract arm 2) 0))
                             (ps (arm-bound (extract fit 2) params g n ps0)))
                        (if (el-ok?)
                            (list (tuple (car ends) (car ones) (extract arm 1) ps gms))
                            nil))))))))))))
;; The element's parts `parts`, of types `ts`, bound onto arm parameters `ps`: each pattern
;; variable the part it is; a list by ellipsis a group of its own.
(define arm-bound (->* (syns-a (listof ty acyclic) scope int strs) strs)
  (lambda (parts ts g n ps)
    (cond
      ((or (null? parts) (not (el-ok?))) ps)
      ((syn-symbol? (car parts))
       (let ((v (symbol->string (syn-symbol (car parts)))))
         (begin (set el-params (cons (tuple v (car ts)) (get el-params)))
                (arm-bound (cdr parts) (cdr ts) g n (append ps (list v))))))
      ((and (= (extract (car ts) 1) 1) (dotted-tail? (car parts))
            (syn-nil? (car (cdr (split (car (cdr (split (car parts)))))))))
       (let* ((x (car (split (car parts))))
              (name (string-append "%e" (int->string n) "_" (int->string (length ps)))))
         (begin
           (set el-groups (append (get el-groups)
                                  (list (tuple name (car ts) x (only-in (names-in x nil)
                                                                         (extract g 4))))))
           (arm-bound (cdr parts) (cdr ts) g n (append ps (list name))))))
      (else (begin (no! (string-append "`" (show-syn (car parts)) "`, a part of a list by "
                                       "ellipsis's elements: not yet"))
                   ps)))))

;;; ------------------------------------------------------------ own binders' loops

;; Why an own binder's loop, of `n`, is not elaborated.
(define loop-no! (->* (string string) term)
  (lambda (n why)
    (no! (string-append "a template's own binder, `" n "`, under an ellipsis, " why ": not yet"))))
;; Each name in syntax `s` under no ellipsis in it, onto `out` (`elaborate.rs`'s
;; `syms_unrepeated`).
(define names-unrepeated (->* (syn strs) strs)
  (lambda (s out)
    (if (syn-symbol? s)
        (append out (list (symbol->string (syn-symbol s))))
        (let ((p (split s)))
          (if (null? p)
              out
              (names-unrepeated (car (cdr p)) (if (dots-next? (car (cdr p))) out
                                                  (names-unrepeated (car p) out))))))))
(define dots-next? (->* (syn) bool)
  (lambda (d)
    (let ((q (split d)))
      (and (not (null? q)) (syn-symbol? (car q))
           (string=? (symbol->string (syn-symbol (car q))) "...")))))
;; Of `names`, each an own binder's bound under an ellipsis, not of a group's `vars`; whether all of
;; `xs` are `x`.
(define loop-named (->* (strs strs) strs)
  (lambda (names vars)
    (cond ((null? names) nil)
          ((and (str-in? (car names) (get el-loop-names)) (not (str-in? (car names) vars)))
           (cons (car names) (loop-named (cdr names) vars)))
          (else (loop-named (cdr names) vars)))))
(define all-same? (->* (strs string) bool)
  (lambda (xs x) (or (null? xs) (and (string=? (car xs) x) (all-same? (cdr xs) x)))))
;; Whether `n` is a part of a list of references to an own binder's (`%refsN`) of `gs`.
(define refs-var? (->* (string scopes) bool)
  (lambda (n gs)
    (and (not (null? gs))
         (or (and (refs-scope? (car gs)) (str-in? n (extract (car gs) 4)))
             (refs-var? n (cdr gs))))))
(define refs-scope? (->* (scope) bool)
  (lambda (g)
    (let ((x (extract g 1)))
      (and (>= (string-length x) 5) (string=? (substring x 0 5) "%refs")))))
;; Whether `n` is the own binder of a loop of `ls` whose repetition, being elaborated, is at `w`.
(define loop-at-named? (->* (string string (listof loop-at acyclic)) bool)
  (lambda (n w ls)
    (and (not (null? ls))
         (or (and (extract (car ls) 7) (string=? (extract (car ls) 3) w)
                  (string=? (extract (car ls) 2) n))
             (loop-at-named? n w (cdr ls))))))
;; Loop `l`, its repetition elaborated; or the world of the binder it made `fk`.
(define loop-at-armed (->* (loop-at) loop-at)
  (lambda (l) (tuple (extract l 1) (extract l 2) (extract l 3) (extract l 4) (extract l 5)
                     (extract l 6) #f (extract l 8))))
(define loop-at-owned (->* (loop-at string) loop-at)
  (lambda (l fk) (tuple (extract l 1) (extract l 2) (extract l 3) (extract l 4) (extract l 5)
                        (extract l 6) (extract l 7) fk)))
;; The first of entries `es` that `s` fits, its last part `d`, and its parts; in a list of one.
(define hole-fit (->* ((listof entry acyclic) syn syn) (listof (tupleof entry syns-a) acyclic))
  (lambda (es s d)
    (if (null? es)
        nil
        (let ((fit (fits (extract (car es) 4) s)))
          (if (and (extract fit 1) (not (null? (extract fit 2)))
                   (string=? (show-syn (last-syn (extract fit 2))) (show-syn d)))
              (list (tuple (car es) (extract fit 2)))
              (hole-fit (cdr es) s d))))))
;; The part of `ps`, of types `ts`, a binder named `n`, and the world it is from; in a list of one.
(define binder-part (->* (syns-a (listof ty acyclic) string) (listof (tupleof syn string) acyclic))
  (lambda (ps ts n)
    (cond ((or (null? ps) (null? ts)) nil)
          ((and (sort-ty? (car ts) "binder") (syn-symbol? (car ps))
                (string=? (symbol->string (syn-symbol (car ps))) n))
           (list (tuple (car ps) (car (extract (car ts) 3)))))
          (else (binder-part (cdr ps) (cdr ts) n)))))
;; The positions of `ws`, from `k`, whose world is `w` as found.
(define positions-of (->* (strs string int) (listof int acyclic))
  (lambda (ws w k)
    (cond ((null? ws) nil)
          ((string=? (world-found (car ws)) w) (cons k (positions-of (cdr ws) w (+ k 1))))
          (else (positions-of (cdr ws) w (+ k 1))))))
;; The positions of `ws`, from `j`, not of `cur`, whose world is one of `all`'s at `cur`.
(define ends-where (->* (strs strs (listof int acyclic) int) (listof int acyclic))
  (lambda (ws all cur j)
    (cond ((null? ws) nil)
          ((and (not (int-in? j cur)) (str-in? (world-found (car ws)) (found-at all cur)))
           (cons j (ends-where (cdr ws) all cur (+ j 1))))
          (else (ends-where (cdr ws) all cur (+ j 1))))))
(define found-at (->* (strs (listof int acyclic)) strs)
  (lambda (ws ks)
    (if (null? ks) nil (cons (world-found (nth-world ws (car ks))) (found-at ws (cdr ks))))))
(define nth-world (->* (strs int) string)
  (lambda (ws k) (if (= k 0) (car ws) (nth-world (cdr ws) (- k 1)))))
(define int-in? (->* (int (listof int acyclic)) bool)
  (lambda (x xs) (and (not (null? xs)) (or (= x (car xs)) (int-in? x (cdr xs))))))
;; Entries `es` of no parameters; the first of them whose parameters are none if `end`, else some.
(define ends-of (->* ((listof entry acyclic)) (listof entry acyclic))
  (lambda (es)
    (cond ((null? es) nil) ((null? (extract (car es) 5)) (cons (car es) (ends-of (cdr es))))
          (else (ends-of (cdr es))))))
(define first-with (->* ((listof entry acyclic) bool) (listof entry acyclic))
  (lambda (es end)
    (cond ((null? es) nil) ((eq? end (null? (extract (car es) 5))) (list (car es)))
          (else (first-with (cdr es) end)))))
;; Whether a world of `ws` at `es` is known, not `en`; each made `en`; each at `cur` made `start`.
(define end-known? (->* (strs (listof int acyclic) string) bool)
  (lambda (ws es en)
    (and (not (null? es))
         (or (let ((w (world-found (nth-world ws (car es)))))
               (and (not (var? w)) (not (string=? w en))))
             (end-known? ws (cdr es) en)))))
(define each-unified! (->* (strs (listof int acyclic) string) unit)
  (lambda (ws ks w)
    (if (null? ks) #u (begin (unify! (nth-world ws (car ks)) w) (each-unified! ws (cdr ks) w)))))
;; Worlds `ws`, from `j`, each at `cur` made `at`; each found `at` or `en` made `at`.
(define at-each (->* (strs (listof int acyclic) string int) strs)
  (lambda (ws cur at j)
    (if (null? ws) nil (cons (if (int-in? j cur) at (car ws)) (at-each (cdr ws) cur at (+ j 1))))))
(define ended-each (->* (strs string string) strs)
  (lambda (ws at en)
    (if (null? ws)
        nil
        (cons (let ((w (world-found (car ws))))
                (if (or (string=? w at) (string=? w en)) at (car ws)))
              (ended-each (cdr ws) at en)))))
;; Each of `hs`, from `j`, one with `fk` at `cur`, else with `tws`'.
(define holes-unified! (->* (strs strs (listof int acyclic) string int) unit)
  (lambda (hs tws cur fk j)
    (if (or (null? hs) (null? tws))
        #u
        (begin (unify! (car hs) (if (int-in? j cur) fk (car tws)))
               (holes-unified! (cdr hs) (cdr tws) cur fk (+ j 1))))))
;; The family of a list of code, `%app`'s operands'; in a list of one.
(define refs-family (->* () strs)
  (lambda ()
    (let ((as (candidates 0 "%app")))
      (if (or (null? as) (null? (extract (car as) 5)))
          nil
          (let ((t (ty-of (extract (last-param (extract (car as) 5)) 2) (extract (car as) 8))))
            (if (= (extract t 1) 1) (list (extract t 2)) nil))))))
;; Form `t`, of type `result`, a part of it a list an own binder's loop makes, the loops pending
;; but the last `before` (`elaborate.rs`'s `own_loops_made`): made, each loop told to make it, the
;; first outermost; or, `result` a family's, left for the form around it.
(define own-loops-made (->* (term ty int) term)
  (lambda (t result before)
    (let* ((ps (get el-pending)) (k (- (terms-count ps 0) before)))
      (cond
        ((or (not (= (extract result 1) 0)) (= k 0)) t)
        ((loop-worlds-in? (extract result 3) (terms-first ps k))
         (no! "a form whose type is of where its own binders' list ends: not yet"))
        (else (begin (set el-pending (terms-after ps k))
                     (loops-around t result (terms-first ps k))))))))
(define loops-around (->* (term ty terms) term)
  (lambda (t result ls)
    (if (null? ls)
        t
        (tagcase (car ls)
          (t-own-loop (n at en st sc bu an group ef ps et arm v fk rf r0 r1 rfe form)
            (begin
              (set el-groups (scopes-not (string-append "%refs" n) (get el-groups)))
              (set el-loops-at (loops-not n (get el-loops-at)))
              (loops-around
                (t-own-loop n at en st sc bu result group ef ps et arm v fk rf r0 r1 rfe t)
                result (cdr ls))))
          (t-use-loop (n en st fr sc bu an group ef po ps et le fi re form)
            (begin
              (set el-loops-at (loops-not n (get el-loops-at)))
              (loops-around (t-use-loop n en st fr sc bu result group ef po ps et le fi re t) result
                            (cdr ls))))
          (else y t)))))
(define loop-worlds-in? (->* (strs terms) bool)
  (lambda (ws ls)
    (and (not (null? ws))
         (or (str-in? (world-found (car ws)) (loops-worlds ls)) (loop-worlds-in? (cdr ws) ls)))))
(define loops-worlds (->* (terms) strs)
  (lambda (ls)
    (if (null? ls)
        nil
        (tagcase (car ls)
          (t-own-loop (n at en st sc bu an group ef ps et arm v fk rf r0 r1 rfe form)
            (cons at (cons en (loops-worlds (cdr ls)))))
          (t-use-loop (n en st fr sc bu an group ef po ps et le fi re form)
            (cons en (cons en (loops-worlds (cdr ls)))))
          (else y (loops-worlds (cdr ls)))))))
(define scopes-not (->* (string scopes) scopes)
  (lambda (x gs)
    (cond ((null? gs) nil) ((string=? x (extract (car gs) 1)) (scopes-not x (cdr gs)))
          (else (cons (car gs) (scopes-not x (cdr gs)))))))
(define loops-not (->* (string (listof loop-at acyclic)) (listof loop-at acyclic))
  (lambda (n ls)
    (cond ((null? ls) nil) ((string=? n (extract (car ls) 1)) (loops-not n (cdr ls)))
          (else (cons (car ls) (loops-not n (cdr ls)))))))
(define terms-count (->* (terms int) int)
  (lambda (ts k) (if (null? ts) k (terms-count (cdr ts) (+ k 1)))))
(define terms-first (->* (terms int) terms)
  (lambda (ts k) (if (or (= k 0) (null? ts)) nil (cons (car ts) (terms-first (cdr ts) (- k 1))))))
(define terms-after (->* (terms int) terms)
  (lambda (ts k) (if (or (= k 0) (null? ts)) ts (terms-after (cdr ts) (- k 1)))))
;;; ------------------------------------------------------------ a family's value weakened

;; Description `t` of world `have`, where one of `want` is wanted: moved (`m-desc-moved`) if the
;; worlds proposed are not one, as Herman places a description part whatever its scope. A
;; description proposes no world.
(define desc-moved (->* (term string string) term)
  (lambda (t have want) (t-moved have want t)))
;; Own binder `n` referred to, code of `w` wanted: the innermost of its name where `w` is. Through
;; own binders alone, weakened (`m-weaken`); past a use's binder, by its scope (`m-own-ref`).
(define own-ref (->* (string string) term)
  (lambda (n w)
    (let* ((f (scope-of n w #f)) (o (extract f 2)))
      (cond
        ;; Where a repetition is, before its own binder: the binder of the repetition before, or
        ;; one around the loop in the first, which its name does not tell apart.
        ((loop-at-named? n (world-found w) (get el-loops-at))
         (no! (string-append "refused: `" n "` is bound by the repetitions before this one, which "
                             "its name does not tell apart: a repeated part refers to no binder it "
                             "repeats in its own scope")))
        ((= (extract f 1) 2)
         (no! (string-append "a template's own binder, `" n "`, bound twice, referred to where "
                             "its scope is not known: not yet")))
        ((= (extract f 1) 0)
         (no! (string-append "a template's own binder, `" n "`, referred to where it is not "
                             "bound: not yet")))
        ((and (extract f 3) (past-use? (extract f 4)))
         (t-app "m-own-ref" (list (extract o 3) (extract o 4) w)
                (list (t-var (extract o 2)) (evidence o #t (extract f 4)))))
        (else
          (let ((ws (list (extract o 3) (extract o 4))))
            (weakened (t-app "m-ref" ws
                             (list (t-app "m-own-binder" ws (list (t-var (extract o 2))))))
                      (extract o 4) w)))))))
;; Own description or place binder `n` named in a description of `w`: the innermost of its name
;; where `w` is, by its scope (`m-own-dref`); of where it is named, not moved, so that one named
;; outside its scope is refused (`elaborate.rs`'s `own_dref`).
(define own-dref (->* (string string) term)
  (lambda (n w)
    (let* ((f (scope-of n w #t)) (o (extract f 2)))
      (cond
        ((= (extract f 1) 2)
         (no! (string-append "a template's own description binder, `" n "`, bound twice, named "
                             "where its scope is not known: not yet")))
        ((= (extract f 1) 0)
         (no! (string-append "a template's own description binder, `" n "`, named where it is "
                             "not bound: not yet")))
        (else (t-app "m-own-dref" (list (extract o 3) (extract o 4) w)
                     (list (t-var (extract o 2)) (evidence o (extract f 3) (extract f 4)))))))))
;; Pattern variable `n`, of type `t`, where a `want` is wanted.
(define param (->* (string ty ty) term)
  (lambda (n t want)
    (let ((ws (extract t 3)) (vs (extract want 3)))
      (cond
        ;; A use's binder referred to: code of the world after it.
        ((and (sort-ty? t "binder") (sort-ty? want "code"))
         (begin
           ;; Past another use's binder (a `define-rec` group's member in the scope of those
           ;; after it): no weakening crosses one (decision A), not yet.
           (if (and (not (reaches? (car (cdr ws)) (car vs))) (within-rib? n (car (cdr ws)) (car vs))
                    (string=? (get el-not-yet) ""))
               (set el-not-yet (string-append "`" n "`, a use's binder, referred to past another "
                                              "use's binder: not yet"))
               #u)
           (weakened (t-app "m-ref" ws (list (t-var n))) (car (cdr ws)) (car vs))))
        ;; A use's place binder referred to as a value (`letrena`'s): code of the world after it.
        ((and (sort-ty? t "pbinder") (sort-ty? want "code"))
         (weakened (t-app "m-pref" ws (list (t-var n))) (car (cdr ws)) (car vs)))
        ;; A use's description or place binder referred to in a description: one of the world
        ;; just after it, and not moved, so that one outside its scope, or past another binder
        ;; (Herman's K), is refused.
        ((and (or (sort-ty? t "dbinder") (sort-ty? t "pbinder")) (sort-ty? want "desc"))
         (dref n t want))
        ;; An expression part, under the template's own binders.
        ((and (sort-ty? t "code") (sort-ty? want "code")) (weakened (t-var n) (car ws) (car vs)))
        ;; An identifier part, an expression (Herman's `id`).
        ((and (sort-ty? t "ident") (sort-ty? want "code"))
         (weakened (t-app "m-ident-code" ws (list (t-var n))) (car ws) (car vs)))
        ;; An expression part where a `lambda` is wanted.
        ((and (sort-ty? t "code") (sort-ty? want "lambda-code"))
         (let ((c (weakened (t-var n) (car ws) (car vs))))
           (t-app "m-as-lambda" vs (list c))))
        ;; A description part, placed whatever its scope.
        ((and (sort-ty? t "desc") (sort-ty? want "desc")) (desc-moved (t-var n) (car ws) (car vs)))
        ;; A family's value where one that includes it is wanted: coerced.
        ((and (= (extract t 1) 1) (= (extract want 1) 1)
              (not (string=? (extract t 2) (extract want 2)))
              (sub-pair? (extract t 2) (extract want 2) (get lib-subs)))
         (t-app (string-append (fam-name (extract t 2)) "-as-" (fam-name (extract want 2))) vs
                (list (param n t (tuple 1 (extract t 2) vs)))))
        ;; A use's binder placed past the template's own binders: what is in its scope is the
        ;; use's, which no code of an own world reaches (step 2g).
        ((and (= (extract t 1) 0) (= (extract want 1) 0) (string=? (extract t 2) (extract want 2))
              (or (string=? (extract t 2) "binder") (mac-word? (extract t 2)))
              (not (string=? (world-found (car ws)) (world-found (car vs))))
              (not (null? (own-at-world (world-found (car vs))))))
         (lifted n (extract t 2) ws vs))
        ;; A family's value of one world under the template's own binders: weakened by its map.
        ((and (= (extract t 1) 1) (= (extract want 1) 1) (string=? (extract t 2) (extract want 2))
              (= (length ws) 1) (not (string=? (world-found (car ws)) (world-found (car vs)))))
         (let ((r (fam-weakened (t-var n) (extract t 2) (car ws) (car vs))))
           (cond ((not (string=? (extract r 1) ""))
                  (begin (if (string=? (get el-not-yet) "")
                             (set el-not-yet (string-append "`" n "`, a part under the template's "
                                                            "own binder: " (extract r 1)))
                             #u)
                         (t-var n)))
                 ((null? (extract r 2)) (t-var n))
                 (else (car (extract r 2))))))
        ;; A family's value of data alone (literals, `()`, pairs of them) where a datum is wanted:
        ;; its datum, by its map, as a literal part is one.
        ((and (= (extract t 1) 1) (= (extract want 1) 2)
              (data-family? (extract t 2) (get kernel-families)))
         (quoted-part n (fam-name (extract t 2)) ws))
        ((or (and (= (extract t 1) 0) (= (extract want 1) 0))
             (and (= (extract t 1) 1) (= (extract want 1) 1)))
         (begin
           ;; Only code, and a family's value of one world, is weakened yet: another part under
           ;; the template's own binders is not elaborated.
           (if (and (not (null? ws)) (not (null? vs))
                    (not (string=? (world-found (car ws)) (world-found (car vs))))
                    (not (var? (world-found (car vs))))
                    (not (null? (own-at-world (world-found (car vs)))))
                    (string=? (get el-not-yet) ""))
               (set el-not-yet (string-append "`" n "`, a part not code, under the template's own "
                                              "binder: not yet"))
               #u)
           (unify-all! ws vs) (t-var n)))
        (else (t-var n))))))
;; The families of data alone whose values are placed where a datum is wanted, each made its datum
;; by its map (`elaborate.rs`'s `quoted`): the library's name, and how many worlds it takes, in the
;; order met.
(define el-quoted (ref (listof (tupleof string int) acyclic) rs) (new nil))
(define quoted-part (->* (string string strs) term)
  (lambda (n x ws)
    (begin
      (if (quoted-in? x (get el-quoted))
          #u
          (set el-quoted (append (get el-quoted) (list (tuple x (length ws))))))
      (t-app (string-append x "-datum") ws (list (t-var n))))))
(define quoted-in? (->* (string (listof (tupleof string int) acyclic)) bool)
  (lambda (x qs)
    (and (not (null? qs)) (or (string=? x (extract (car qs) 1)) (quoted-in? x (cdr qs))))))
;; The maps written beside the clause: each family's a value under own binders needs, and each
;; part's a datum is made of.
(define maps-beside (->* () string)
  (lambda ()
    (string-append (maps-text (all-maps (get el-weakens) nil)) (datum-maps (get el-quoted)))))
;; Each family's map to its datum, `m-famK-datum` (`elaborate.rs`'s `datum_map`), of data alone:
;; what the expansion is made of, unsealed, as a family's cast is; a datum, which binds and names
;; nothing.
(define datum-maps (->* ((listof (tupleof string int) acyclic)) string)
  (lambda (qs)
    (if (null? qs)
        ""
        (let* ((x (extract (car qs) 1)) (ws (q-worlds (extract (car qs) 2) nil))
               (ty (spaced-words (typed ws))) (ws (spaced-words ws)))
          (string-append "(define* " x "-datum (poly (" ty ") (subr pure ((" x " " ws ")) datum))\n"
                         "  (plambda (" ty ") (lambda (%x) ((proj down-" x " " ws ") %x))))\n"
                         (datum-maps (cdr qs)))))))
;; Whether family `f` of `fs` is of data alone: literals, `()`, trailmarks, labels and data, and
;; pairs and choices of them (`worlds.rs`'s `data_only`).
(define data-family? (->* (string families) bool)
  (lambda (f fs)
    (and (not (null? fs))
         (if (string=? f (extract (car fs) 1)) (data-only? (extract (car fs) 2))
             (data-family? f (cdr fs))))))
(define data-only? (->* (sty) bool)
  (lambda (t)
    (tagcase t
      (s-data () #t) (s-nil () #t) (s-leaf (c) #t) (s-literal (x) #t) (s-mark (x k) #t)
      (s-label () #t) (s-kind () #t) (s-var (j) #t)
      (s-pair (a d) (and (data-only? a) (data-only? d)))
      (s-mu (b r p) (data-only? b)) (s-many (b) (data-only? b)) (s-union (ms) (all-data-only? ms))
      (else y #f))))
(define all-data-only? (->* ((listof sty acyclic)) bool)
  (lambda (ms) (or (null? ms) (and (data-only? (car ms)) (all-data-only? (cdr ms))))))
(define q-worlds (->* (int strs) strs)
  (lambda (k out)
    (if (= k 0) out (q-worlds (- k 1) (cons (string-append "q" (int->string (- k 1))) out)))))
;; Each family's map a value placed under own binders needs (`weaken-maps`), and their text.
(define all-maps (->* (strs pairs) pairs)
  (lambda (fs out) (if (null? fs) out (all-maps (cdr fs) (extract (weaken-maps (car fs) out) 2)))))
(define maps-text (->* (pairs) string)
  (lambda (ms) (if (null? ms) "" (string-append (extract (car ms) 2) (maps-text (cdr ms))))))
;; A use's binder `n` of sort `h`, of worlds `ws`, placed past the template's own binders, at `vs`.
(define lifted (->* (string string strs strs) term)
  (lambda (n h ws vs)
    (let ((t (binder-lifted (t-var n) h (car ws) (car vs) (car (cdr ws)))))
      (if (null? t)
          (begin
            (if (string=? (get el-not-yet) "")
                (set el-not-yet (string-append "`" n "`, a use's binder, placed under the "
                                               "template's own binder not after its own start: "
                                               "not yet"))
                #u)
            (t-var n))
          (begin (unify! (car (cdr ws)) (car (cdr vs)))
                 (set el-lifted (cons (tuple n (car vs) (car t)) (get el-lifted)))
                 (car t))))))
;; A use's head, a template's own binder `n` of a macro: the innermost of its name where the use is.
(define own-mac-ref (->* (string ty) term)
  (lambda (n want)
    (let* ((k (substring (extract want 2) 4 (string-length (extract want 2))))
           (w (car (extract want 3))) (f (scope-of n w #f)) (o (extract f 2)) (m (extract o 5)))
      (cond
        ((not (= (extract f 1) 1))
         (no! (string-append "`" n "`, a template's own binder, used as a macro where its scope "
                             "is not known: not yet")))
        ((not (and (> (string-length m) 3) (string=? (substring m 3 (string-length m)) k)))
         (no! (string-append "`" n "`, a template's own binder, used as a macro of another "
                             "signature: not yet")))
        (else (t-app (string-append "m-own-mac" k "-ref") (list (extract o 3) (extract o 4) w)
                     (list (t-var (extract o 2)) (evidence o (extract f 3) (extract f 4)))))))))
;; The families whose values are placed under the template's own binders, each weakened by its map,
;; in the order met (`elaborate.rs`'s `weakens`).
(define el-weakens (ref strs rs) (new nil))
;; Value `t` of family `f`, of one world `have`, where one of `want` is wanted (`elaborate.rs`'s
;; `fam_weakened`): why not, if the family has no map; and the value weakened through each own
;; binder between, none if `want` is no template's own world after `have`.
(define fam-weakened (->* (term string string string) (tupleof string terms))
  (lambda (t f have want)
    (let ((h (world-found have)) (w (world-found want)))
      (if (or (string=? h w) (var? h) (var? w))
          (begin (unify! have want) (tuple "" (list t)))
          (let ((o (own-at-world w)))
            (if (null? o)
                (tuple "" nil)
                (let ((why (extract (weaken-maps f nil) 1)))
                  (if (not (string=? why ""))
                      (tuple why nil)
                      (let ((inner (fam-weakened t f have (extract (car o) 3))))
                        (if (or (not (string=? (extract inner 1) "")) (null? (extract inner 2)))
                            inner
                            (begin
                              (if (str-in? f (get el-weakens)) #u
                                  (set el-weakens (append (get el-weakens) (list f))))
                              (tuple "" (list (t-app (string-append (fam-name f) "-weaken")
                                                     (list (extract (car o) 3) (extract (car o) 4))
                                                     (list (t-var (extract (car o) 2))
                                                           (car (extract inner 2)))))))))))))))))
;; Family `f`'s map, `m-famK-weaken`, onto `out` with those of the families it needs, each once
;; (`elaborate.rs`'s `weaken_maps`, which says how); or why not.
(define weaken-maps (->* (string pairs) (tupleof string pairs))
  (lambda (f out)
    (if (not (null? (bound-to f out)))
        (tuple "" out)
        (let ((r (member-arms (candidates 2 f) (fam-name f) (append out (list (tuple f ""))) nil)))
          (if (string=? (extract r 1) "")
              (tuple "" (pair-set (extract r 2) f (map-text (fam-name f) (extract r 3))))
              (tuple (extract r 1) out))))))
(define pair-set (->* (pairs string string) pairs)
  (lambda (ps k v)
    (cond ((null? ps) nil)
          ((string=? (extract (car ps) 1) k) (cons (tuple k v) (cdr ps)))
          (else (cons (car ps) (pair-set (cdr ps) k v))))))
(define map-text (->* (string strs) string)
  (lambda (fam arms)
    (let ((eff "(maxeff (read @globals) spin)"))
      (string-append "(define* " fam "-weaken (poly ((a type) (b type)) (subr " eff
                     " ((m-own a b) (" fam " a)) (" fam " b)))\n  (plambda ((a type) (b type)) "
                     "(lambda (o v) ((proj " fam "-case a (" fam " b) " eff ") v "
                     (spaced-words arms) "))))\n"))))
(define spaced-words (->* (strs) string)
  (lambda (xs)
    (cond ((null? xs) "") ((null? (cdr xs)) (car xs))
          (else (string-append (car xs) " " (spaced-words (cdr xs)))))))
;; The arms of members `es` of family `fam`, onto `arms`, the maps they need onto `out`; or why not.
(define member-arms (->* ((listof entry acyclic) string pairs strs) (tupleof string pairs strs))
  (lambda (es fam out arms)
    (if (null? es)
        (tuple "" out arms)
        (let* ((e (car es)) (rt (ty-of (extract e 6) (extract e 8))))
          (cond
            ((not (= (extract rt 1) 1))
             (tuple (string-append "`" fam "`'s member not of it") out arms))
            ((not (= (length (extract rt 3)) 1))
             (tuple (string-append "`" fam "`'s member of other worlds: not yet") out arms))
            (else
              (let* ((r (car (extract rt 3))) (xs (not-in (extract e 7) (list r)))
                     (a (part-args (extract e 5) 0 r xs e fam out nil)))
                (if (string=? (extract a 1) "")
                    (member-arms (cdr es) fam (extract a 2)
                                 (append arms (list (arm-text e r xs (extract a 3)))))
                    (tuple (extract a 1) out arms)))))))))
;; World `w` of a member whose world is `r`, its own `xs`, as the map names it.
(define map-named (->* (string string strs int) string)
  (lambda (w r xs k)
    (cond ((string=? w r) "b") ((null? xs) w)
          ((string=? w (car xs)) (string-append "x" (int->string k)))
          (else (map-named w r (cdr xs) (+ k 1))))))
(define map-named-each (->* (strs string strs) strs)
  (lambda (ws r xs)
    (if (null? ws) nil (cons (map-named (car ws) r xs 0) (map-named-each (cdr ws) r xs)))))
(define arm-text (->* (entry string strs strs) string)
  (lambda (e r xs args)
    (let* ((ps (p-names (length args) nil))
           (body (string-append "((proj " (ctor e) " "
                                (spaced-words (map-named-each (extract e 7) r xs)) ")"
                                (if (null? args) "" " ") (spaced-words args) ")"))
           (l (string-append "(lambda (" (spaced-words ps) ") " body ")")))
      (if (null? xs) l
          (string-append "(plambda (" (spaced-words (x-typed (length xs) nil)) ") " l ")")))))
;; `p0` … the `n`th's, `(x0 type)` …, before `acc`.
(define p-names (->* (int strs) strs)
  (lambda (n acc)
    (if (<= n 0) acc (p-names (- n 1) (cons (string-append "p" (int->string (- n 1))) acc)))))
(define x-typed (->* (int strs) strs)
  (lambda (n acc)
    (if (<= n 0) acc
        (x-typed (- n 1) (cons (string-append "(x" (int->string (- n 1)) " type)") acc)))))
;; Each part of params `ps`, the `k`th on, weakened, a member's of world `r`, its own `xs`.
(define part-args (->* (said-params int string strs entry string pairs strs)
                       (tupleof string pairs strs))
  (lambda (ps k r xs e fam out args)
    (if (null? ps)
        (tuple "" out args)
        (let* ((t (ty-of (extract (car ps) 2) (extract e 8))) (ws (extract t 3))
               (p (string-append "p" (int->string k)))
               (m (part-weakened t ws p r xs fam out)))
          (if (string=? (extract m 1) "")
              (part-args (cdr ps) (+ k 1) r xs e fam (extract m 2) (append args (extract m 3)))
              (tuple (if (string=? (extract m 1) "?")
                         (string-append "a family's value, `" fam "`, of a part of type `"
                                        (extract (car ps) 2) "`: not yet")
                         (extract m 1))
                     out args))))))
;; Part `p`, of type `t`, its worlds `ws`, weakened: why not ("?" no weakening), the maps needed,
;; and it.
(define part-weakened (->* (ty strs string string strs string pairs) (tupleof string pairs strs))
  (lambda (t ws p r xs fam out)
    (cond
      ((or (> (extract t 1) 1) (not (str-in? r ws))) (tuple "" out (list p)))
      ((sort-n? t "code" 1) (tuple "" out (list (string-append "((proj m-weaken a b) o " p ")"))))
      ((sort-n? t "desc" 1) (tuple "" out (list (string-append "((proj m-desc-moved a b) " p ")"))))
      ((and (sort-n? t "binder" 2) (not (string=? (car (cdr ws)) r)))
       (tuple "" out (list (string-append "((proj m-weaken-binder a b "
                                          (map-named (car (cdr ws)) r xs 0) ") o " p ")"))))
      ((and (= (extract t 1) 1) (= (length ws) 1))
       (let ((m (weaken-maps (extract t 2) out)))
         (if (string=? (extract m 1) "")
             (tuple "" (extract m 2)
                    (list (string-append "((proj " (fam-name (extract t 2)) "-weaken a b) o " p
                                         ")")))
             (tuple (extract m 1) out nil))))
      (else (tuple "?" out nil)))))
(define sort-n? (->* (ty string int) bool)
  (lambda (t h n)
    (and (= (extract t 1) 0) (string=? (extract t 2) h) (= (length (extract t 3)) n))))
;;; ------------------------------------------------------------ a use's binders under own binders

;; Whether a list of a use's binders, the group's worlds `gws`, is placed under the template's own
;; binders, at `ws`: where the group's binders start, an own world (`elaborate.rs`'s `ellipsis`).
(define use-under-own? (->* (strs strs) bool)
  (lambda (ws gws)
    (and (= (length gws) 3) (= (length ws) 3) (own-apart? ws gws (world-found (car (cdr gws)))))))
(define own-apart? (->* (strs strs string) bool)
  (lambda (ws gws g1)
    (and (not (null? ws)) (not (null? gws))
         (or (and (own-world? (car ws)) (string=? (world-found (car gws)) g1)
                  (not (string=? g1 (world-found (car ws)))))
             (own-apart? (cdr ws) (cdr gws) g1)))))
(define own-world? (->* (string) bool)
  (lambda (w) (let ((x (world-found w))) (and (not (var? x)) (not (null? (own-at-world x)))))))
;; Each of `tws` one with `ws`' where that is the template's own world and the group's, `gws`, not
;; where its binders start (along a chain): the group's parts placed there, weakened.
(define own-pre-unified! (->* (strs strs strs bool int) unit)
  (lambda (ws tws gws chain k)
    (if (or (null? ws) (null? tws))
        #u
        (begin
          (if (and (own-world? (car ws))
                   (or (not chain) (not (string=? (world-found (nth-world gws k))
                                                  (world-found (car (cdr gws)))))))
              (unify! (car tws) (car ws))
              #u)
          (own-pre-unified! (cdr ws) (cdr tws) gws chain (+ k 1))))))
;; The world a part of `ps`, of types `ts`, a binder named one of `ns`, is from; in a list of one.
(define binder-part-of (->* (syns-a (listof ty acyclic) strs) strs)
  (lambda (ps ts ns)
    (cond ((or (null? ps) (null? ts)) nil)
          ((and (sort-ty? (car ts) "binder") (syn-symbol? (car ps))
                (str-in? (symbol->string (syn-symbol (car ps))) ns))
           (list (car (extract (car ts) 3))))
          (else (binder-part-of (cdr ps) (cdr ts) ns)))))
(define use-no! (->* (scope string) term)
  (lambda (g why)
    (no! (string-append "`" (extract g 1) "`, a list by ellipsis repeated under the template's own "
                        "binder, " why ": not yet"))))
(define scope-replaced (->* (scopes int scope) scopes)
  (lambda (gs k g)
    (if (= k 0) (cons g (cdr gs)) (cons (car gs) (scope-replaced (cdr gs) (- k 1) g)))))
;; Whether every part `s` mentions is a description part: no binder of the use's, nor a family's
;; value, a list by ellipsis or a datum, nor a template's own description binder, which a form
;; there might bind again (`elaborate.rs`'s `only_desc_parts`).
(define only-desc-parts? (->* (syn) bool)
  (lambda (s)
    (if (syn-symbol? s)
        (let* ((n (symbol->string (syn-symbol s))) (p (param-of n (get el-params))))
          (and (not (str-in? n (get el-own-dnames))) (not (group-var? n (get el-groups)))
               (or (null? p) (sort-ty? (car p) "desc"))))
        (let ((p (split s)))
          (or (null? p) (and (only-desc-parts? (car p)) (only-desc-parts? (car (cdr p)))))))))
;; The worlds of family part `s`, where `want` is wanted, as the constructors that fit it say, and
;; those of its family parts, none elaborated, none of a repetition's (`elaborate.rs`'s
;; `tail_worlds`).
(define tail-worlds! (->* (syn ty) unit)
  (lambda (s want)
    (if (or (not (= (extract want 1) 1)) (dotted-tail? s)) #u
        (tail-fit! (candidates 2 (extract want 2)) s want))))
(define tail-fit! (->* ((listof entry acyclic) syn ty) unit)
  (lambda (es s want)
    (if (null? es) #u
        (let ((fit (fits (extract (car es) 4) s)))
          (if (not (extract fit 1)) (tail-fit! (cdr es) s want)
              (let* ((inst (instance (car es))) (r (extract inst 2)))
                (begin (if (= (extract r 1) 1) (unify-all! (extract r 3) (extract want 3)) #u)
                       (tail-parts! (extract fit 2) (extract inst 1)))))))))
(define tail-parts! (->* (syns-a (listof ty acyclic)) unit)
  (lambda (ps ts)
    (if (or (null? ps) (null? ts)) #u
        (begin (if (= (extract (car ts) 1) 1) (tail-worlds! (car ps) (car ts)) #u)
               (tail-parts! (cdr ps) (cdr ts))))))
;; Of entry parameters `bs`, those whose `poly`s bind around another part, a rib the entry's type
;; leaves out (`Said::binding`), each of parts `ps` there: why not, if one is a use's description
;; (`binds-nothing-named`); "" if none is.
(define-type mac-pred (subr (maxeff (read @globals) (read rs) spin) (string) bool))
(define binding-why (->* ((listof int acyclic) syns-a mac-pred
                          (listof (tupleof string string) acyclic))
                         string)
  (lambda (bs ps mac? as)
    (if (null? bs)
        ""
        (let ((why (if (< (car bs) (len ps)) (binds-nothing-named (nth ps (car bs)) mac? as) "")))
          (if (string=? why "") (binding-why (cdr bs) ps mac? as) why)))))
;; Description `s`, placed where a form puts what the `poly`s at its top bind around another part,
;; a rib its constructor's type leaves out: "" unless those are not the template's own, which
;; nothing the part is made of names. A use's description there, or one a macro gives that says
;; what it binds, a description of two worlds: not yet (`elaborate.rs`'s `binds_nothing_named`,
;; `CLAUDE_CHOICES.md` 294). `mac?` says which names are macros, `as` the kernel forms' aliases.
(define binds-nothing-named (->* (syn mac-pred (listof (tupleof string string) acyclic)) string)
  (lambda (s mac? as)
    (if (syn-symbol? s)
        (let* ((n (symbol->string (syn-symbol s))) (p (param-of n (get el-params))))
          (if (or (and (not (null? p)) (sort-ty? (car p) "desc")) (group-var? n (get el-groups)))
              (two-worlds (string-append "`" n "`, a use's description"))
              ""))
        (let* ((items (proper-items s))
               (h (if (and (pair? items) (syn-symbol? (car items)))
                      (symbol->string (syn-symbol (car items)))
                      ""))
               (given (or (not (null? (param-of h (get el-params))))
                          (group-var? h (get el-groups)))))
          (cond ((or (string=? h "") given) "")
                ((and (string=? h "poly") (= (len items) 3))
                 (binds-nothing-named (nth items 2) mac? as))
                ((mac? h)
                 (let ((is (desc-uses h as)))
                   (if (and (not (null? is)) (unexporting? is))
                       ""
                       (two-worlds (string-append "a use of `" h "`, a description that says what "
                                                  "it binds")))))
                (else ""))))))
(define two-worlds (->* (string) string)
  (lambda (what)
    (string-append what ", where a form puts what its `poly`s bind around another part: not yet")))
;; The entries of macro `h`'s uses that make a description (`Lib::uses_of`'s), `as` the kernel
;; forms' aliases.
(define desc-uses (->* (string (listof (tupleof string string) acyclic)) (listof entry acyclic))
  (lambda (h as)
    (of-sort (if (named-in? h as)
                 (append (candidates 0 (use-why h as)) (candidates 1 (use-why h as)))
                 (candidates 3 h))
             "desc")))
(define unexporting? (->* ((listof entry acyclic)) bool)
  (lambda (es)
    (or (null? es)
        (and (tagcase (extract (car es) 4) (s-export (b x) #f) (else y #t))
             (unexporting? (cdr es))))))
