;; A module file that defines aliases, `my-if` of `if`'s form and
;; `my-else` of `else`, which it uses and an importer's
;; `import-with-syntax` brings (`main-alias.fx`).
(define-syntax my-if #%fx::if)
(define-syntax my-else else)
(define pick (lambda ((x int)) (cond ((< x 0) 0) (my-else (my-if (= x 0) 1 2)))))
