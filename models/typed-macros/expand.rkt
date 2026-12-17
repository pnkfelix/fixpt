#lang racket
;; The expander: a use read by its transformer's type (the request's bridge
;; item 2), the transformer run, its code made a term again.
;;
;; A program is `(seq form ...)`.  `(define-syntax m e)` or
;; `(define-syntax m T e)` checks `e` with the one judgment (against `T`, if
;; given: a signature is a type) and keeps its value.  A use `(m arg ...)`
;; is read by the parameters of `m`'s type,
;;   (all (w world) ... (-> (P ...) pure R)),
;; the first world being the use's:
;;   (binder W1 W2)  an identifier, renamed fresh; W2 is W1 with it;
;;   (code W)        an expression of the names of W, expanded first;
;; and R is `(code w0)`, an expression, or `(form w0 Wn)`, which defines
;; what Wn has past w0 for the forms after the use (definitions as an
;; effect, read by the enclosing `seq`, the handler).
;;
;; Every binder of the program is renamed apart (`x` to `x.k`), and a
;; transformer's own are made fresh as it runs (`t#k`), so no two binders
;; share a name: weakening is inclusion of worlds, and nothing is shifted.

(require redex/reduction-semantics "fx.rkt")
(provide (all-defined-out))

(struct macro (type value) #:transparent)

(define rename-count 0)
(define (rename x)
  (set! rename-count (add1 rename-count))
  (string->symbol (format "~a.~a" x rename-count)))

;; A transformer's type taken apart, or an error saying what it lacks.
(define (macro-shape m T)
  (define (fail why) (error 'define-syntax "`~a`: ~a, in ~s" m why T))
  (define-values (ws body)
    (let loop ([T T] [ws '()])
      (match T
        [`(all (,w world) ,B) (loop B (cons w ws))]
        [`(all (,w ,_) ,_) (fail "a parameter not a world")]
        [_ (values (reverse ws) T)])))
  (when (null? ws) (fail "no world for the use"))
  (match body
    [`(-> ,Ps pure ,R)
     (define w0 (first ws))
     (when (check-duplicates (for/list ([P Ps] #:when (eq? (car P) 'binder)) (third P)))
       (fail "two binders to one world"))
     ;; Each binder's second world new, and its first reached before it.
     (define reached
       (let loop ([reached (list w0 'empty)] [todo (filter (λ (p) (eq? (car p) 'binder)) Ps)])
         (define ready (filter (λ (p) (memq (second p) reached)) todo))
         (cond [(null? todo) reached]
               [(null? ready) (fail "a binder whose world no binder reaches")]
               [else
                (for ([p ready])
                  (when (memq (third p) reached) (fail "two binders to one world")))
                (loop (append reached (map third ready)) (remove* ready todo))])))
     (for ([P Ps])
       (match P
         [`(binder ,_ ,_) (void)]
         [`(code ,w) (unless (memq w reached) (fail "code of a world no binder reaches"))]
         [_ (fail (format "a parameter ~s neither a binder nor code" P))]))
     (match R
       [`(code ,(== w0)) (void)]
       [`(form ,(== w0) ,w) (unless (memq w reached) (fail "a result past every binder"))]
       [_ (fail "a result neither code nor a form of the use's world")])
     (values ws Ps R)]
    [`(-> ,_ io ,_) (fail "a transformer that is not pure")]
    [_ (fail "not a procedure")]))

;; ------------------------------------------------------------ expansion

;; `env`: the names in scope, each use name with the name it was renamed to,
;; innermost first.
(define (expand e env macros)
  (match e
    [(? symbol? x) (cond [(assq x env) => cdr] [else x])]
    [`(λ ,ps ,body)
     (define new (for/list ([p ps]) (cons (first p) (rename (first p)))))
     `(λ ,(for/list ([p ps] [n new]) (list (cdr n) (second p)))
         ,(expand body (append (reverse new) env) macros))]
    [`(let ((,x ,e1)) ,body)
     (define x2 (rename x))
     `(let ((,x2 ,(expand e1 env macros))) ,(expand body (cons (cons x x2) env) macros))]
    [`(seq . ,forms) (let-values ([(out env2) (expand-seq forms env macros)]) `(seq . ,out))]
    [`(block ,body) `(block ,(expand body env macros))]
    [`(define . ,_) (expand `(seq ,e) env macros)]
    [`(,m . ,args)
     #:when (and (symbol? m) (not (assq m env)) (hash-ref macros m #f))
     (let-values ([(out _) (expand-use m args env macros)]) out)]
    [(? list?) (for/list ([s e]) (expand s env macros))]
    [_ e]))

;; Forms in order, each seeing what those before it defined.
(define (expand-seq forms env macros)
  (for/fold ([out '()] [env env] #:result (values (reverse out) env)) ([f forms])
    (match f
      [`(define-syntax ,m ,T ,t) (define-macro! m T t macros) (values out env)]
      [`(define-syntax ,m ,t) (define-macro! m #f t macros) (values out env)]
      [`(define ,x ,e1)
       (define x2 (rename x))
       (values (cons `(define ,x2 ,(expand e1 env macros)) out) (cons (cons x x2) env))]
      [`(seq . ,inner)
       (define-values (o env2) (expand-seq inner env macros))
       (values (cons `(seq . ,o) out) env2)]
      [`(,m . ,args)
       #:when (and (symbol? m) (not (assq m env)) (hash-ref macros m #f))
       (define-values (o exports) (expand-use m args env macros))
       (values (cons o out) (append exports env))]
      [_ (values (cons (expand f env macros) out) env)])))

;; Checked by the one judgment, at its definition.
(define (define-macro! m T t macros)
  (define r (type-of t))
  (unless r (error 'define-syntax "`~a`: its transformer does not check" m))
  (match-define (list T-found E _) r)
  (unless (eq? E 'pure) (error 'define-syntax "`~a`: its transformer is not pure" m))
  (when (and T (not (sub? '() T-found T)))
    (error 'define-syntax "`~a`: its transformer is a ~s, not the ~s it says" m T-found T))
  (define T-used (or T T-found))
  (macro-shape m T-used)
  (hash-set! macros m (macro T-used (run t))))

(define (expand-use m args env macros)
  (match-define (macro T v) (hash-ref macros m))
  (define-values (ws Ps R) (macro-shape m T))
  (unless (= (length Ps) (length args))
    (error 'expand "`~a` takes ~a operands, given ~a" m (length Ps) (length args)))
  (define worlds (make-hasheq (list (cons (first ws) env) (cons 'empty '()))))
  (define vals (make-vector (length Ps) #f))
  ;; Binders, as their worlds are reached.
  (let loop ([todo (for/list ([P Ps] [a args] [i (in-naturals)]
                              #:when (eq? (car P) 'binder))
                     (list P a i))])
    (unless (null? todo)
      (define-values (ready rest)
        (partition (λ (t) (hash-has-key? worlds (second (first t)))) todo))
      (for ([t ready])
        (match-define (list `(binder ,w1 ,w2) a i) t)
        (unless (symbol? a) (error 'expand "`~a`: ~s is where a name goes" m a))
        (define a2 (rename a))
        (hash-set! worlds w2 (cons (cons a a2) (hash-ref worlds w1)))
        (vector-set! vals i `(bnd ,a2)))
      (loop rest)))
  ;; Code, each operand in its world's names.
  (for ([P Ps] [a args] [i (in-naturals)])
    (match P
      [`(code ,w) (vector-set! vals i `(quoted ,(expand a (hash-ref worlds w) macros)))]
      [_ (void)]))
  ;; The world arguments are erased at run time.
  (define call
    `(,(for/fold ([f v]) ([_ ws]) `(inst ,f empty)) ,@(vector->list vals)))
  (define out (code->exp (run call)))
  (define exports
    (match R
      [`(form ,_ ,wn) (let ([all (hash-ref worlds wn)])
                        (take all (- (length all) (length env))))]
      [_ '()]))
  (values out exports))

;; Code made a term again.
(define (code->exp c)
  (match c
    [`(c-lit ,n) n]
    [`(c-ref (bnd ,x)) x]
    [`(c-let (bnd ,x) ,a ,b) `(let ((,x ,(code->exp a))) ,(code->exp b))]
    [`(c-app . ,cs) (map code->exp cs)]
    [`(c-if ,a ,b ,c) `(if ,(code->exp a) ,(code->exp b) ,(code->exp c))]
    [`(c-op ,op ,a ,b) `(,op ,(code->exp a) ,(code->exp b))]
    [`(c-define (bnd ,x) ,a) `(define ,x ,(code->exp a))]
    [`(c-seq ,a ,b) `(seq ,(code->exp a) ,(code->exp b))]
    [`(c-block ,a) `(block ,(code->exp a))]
    [`(quoted ,e) e]
    [_ (error 'code->exp "not code: ~s" c)]))

;; A whole program: expanded, checked by the same judgment, run.
(define (expand-program p)
  (expand p '() (make-hasheq)))

;; Free names of a core term, by its binders (a `seq`'s definitions bind
;; what follows them).
(define (free-names e)
  (match e
    [(? symbol? x) (if (memq x '(unit)) '() (list x))]
    [`(λ ,ps ,body) (remove* (map first ps) (free-names body))]
    [`(let ((,x ,e1)) ,body) (append (free-names e1) (remq* (list x) (free-names body)))]
    [`(seq . ,forms)
     (let loop ([forms forms])
       (match forms
         ['() '()]
         [(cons `(define ,x ,e1) rest) (append (free-names e1) (remq* (list x) (loop rest)))]
         [(cons f rest) (append (free-names f) (loop rest))]))]
    [`(define ,x ,e1) (free-names e1)]
    [`(,(or 'if 'block 'print '+ '<) . ,es) (append-map free-names es)]
    [(? list?) (append-map free-names e)]
    [_ '()]))
