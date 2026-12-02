;; ! `t` is bound as sendable, and a (arrayof int @a) is not: a array at @a, which can be written
;; An I-cell holds only what may cross into a process, whether or not it
;; ever does (kayak's docs/requests/fixpt-icell-sendable.md; the user's,
;; 2026-12-02): so nothing is shared but what is, and a heap shared by
;; workers holds nothing written but cells and mailboxes.
(define cell (icell (arrayof int @a) @r) (make-icell))
(icell-put! cell (make-array 3 0))
