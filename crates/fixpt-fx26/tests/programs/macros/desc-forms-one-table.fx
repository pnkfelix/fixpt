;; => 5
;; Forms of descriptions a template writes, read by Herman's walk from the
;; kernel's `description-forms`, as the elaborator's library reads them: a
;; `moduleof`'s `abs` with its `#:show` text binding its name over the items
;; after it (which Herman's rules by hand missed), a `productof` of a use's
;; descriptions, a `sumof` by ellipsis.
(define-syntax shown-box
  (macro (_ dvar desc) desc)
  (syntax-rules ((_ n e) (moduleof (abs #:t n type #:show "box") (val #:get (subr pure (n) e))))))
(define-syntax pair-of
  (macro (_ desc desc) desc)
  (syntax-rules ((_ a b) (productof (#:left a) (#:right b)))))
(define-syntax tags
  (macro (_ label ...) desc)
  (syntax-rules ((_ t ...) (sumof (t unit) ...))))
(define p (pair-of int int) (product (#:left 2) (#:right 3)))
(define k (tags #:on #:off) (sum #:on #u))
(define boxed? (lambda ((m (shown-box b int))) #t))
(+ (extract p #:left) (extract p #:right))
