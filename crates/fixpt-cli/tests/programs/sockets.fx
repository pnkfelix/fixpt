;; Sockets (TODO.md §337, 7), in the directory the argument names: a
;; listener, a connection to it and its accept, by the calls themselves; a
;; write and a read; a message framed by its length, read exactly; the end
;; once the peer closes. Then a process that connects and writes while this
;; task waits with `pselect` arms, an accept and then a read, each beside a
;; deadline. 0 if each is as said, else a bit for each that is not.
(define-type out (bytevectorof @t))
(define* sent (subr (maxeff (io socket) (read @t)) (socket out) int)
  (lambda (s b) (tagcase (socket-write s b) (done u 0) (failed e 1))))
(define* text (subr (alloc @t) (bytes) out) (lambda (b) (bytes->bytevector b)))
(define* direct (subr (maxeff (io socket) (alloc @t) (read @t) (write @t)) (string) int)
  (lambda (p)
    (tagcase (listen-local p)
      (listening l
        (tagcase (connect-local p)
          (connected c
            (tagcase (accept l)
              (connected s
                (let* ((a (sent c (text #u8"hello")))
                       (b (tagcase (socket-read s)
                            (data x (if (bytes=? x #u8"hello") 0 2)) (eof u 2) (failed e 2)))
                       (frame (the out (make-bytevector 4 (int->u8 0))))
                       (f (bytevector-u32-set! frame 0 5 'little))
                       (c1 (sent c frame))
                       (c2 (sent c (text #u8"world")))
                       (n (tagcase (socket-read-exactly s 4)
                            (data x (bytes-u32-ref x 0 'little)) (eof u -1) (failed e -1)))
                       (d (tagcase (socket-read-exactly s 5)
                            (data x (if (bytes=? x #u8"world") 0 4)) (eof u 4) (failed e 4)))
                       (closed (socket-close c))
                       (end (tagcase (socket-read s) (eof u 0) (data x 8) (failed e 8))))
                  (begin (socket-close s) (listener-close l)
                         (+ (+ (+ a b) (+ c1 c2)) (+ (if (= n 5) 0 16) (+ d end))))))
              (failed e 32)))
          (failed e 64)))
      (failed e 128))))
(define main (subr (maxeff spin nondet (read @globals) (io args) (io socket) (io clock)
                           (alloc @t) (read @t) (write @t))
                   () int)
  (lambda ()
    (let* ((d (car (the (listof string @t) (args))))
           (p (string-append d "/direct")) (q (string-append d "/selected"))
           (later (lambda () (i64+ (clock) (int->i64 5000000000)))))
      (+ (direct p)
         (tagcase (listen-local q)
           (listening l
             (begin
               (spawn (box int r)
                 (tagcase (connect-local q)
                   (connected c (begin (socket-write c #u8"ping") (socket-close c)))
                   (failed e #u)))
               (pselect
                 ((accept l) c
                  (tagcase c
                    (connected s
                      (pselect ((socket-read s) r
                                (tagcase r (data b (if (bytes=? b #u8"ping") 0 256))
                                  (eof u 256) (failed e 256)))
                               ((sleep-until (later)) u 512)))
                    (failed e 1024)))
                 ((sleep-until (later)) u 2048))))
           (failed e 4096))))))
