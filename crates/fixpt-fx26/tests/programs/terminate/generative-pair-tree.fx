; Accepted, pure but for the globals it reads: a generative tree whose node
; is a pair at `acyclic`, walked by the `car` and `cdr` of what its unseal
; gives, which is its representation, so the pair's parts are smaller (The
; Effectful Fixer's report, 2026-12-17; until then only a `tupleof` node was).
(define-generative tree (sumof (#:leaf int) (#:node (pairof tree tree acyclic)))
  #:seal mk #:unseal un)
(define* total (subr pure (tree) int)
  (lambda (t0)
    (letrec ((go (subr (read (globals un)) (tree) int)
               (lambda (t) (tagcase (un t) (#:leaf n n) (#:node p (+ (go (car p)) (go (cdr p))))))))
      (go t0))))
