//! Sockets (`fixpt_runtime::sockets`, `TODO.md` §337, 7), on the heap
//! alone: a listener, a connection and its accept, a write and a read; a
//! handle no one holds, its socket closed by `reclaim` after a full
//! collection (the other end then reads the end), and one held kept; a
//! socket reclaimed with a read in flight.

use fixpt_heap::{Heap, Value};
use fixpt_runtime::sockets::{Read, Sockets};

fn path(tag: &str) -> String {
    let p = std::env::temp_dir().join(format!("fixpt-sockets-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_file(&p);
    p.to_str().unwrap().to_string()
}

/// A listener at `p`, a connection to it, and the connection accepted.
fn three(s: &mut Sockets, h: &mut Heap, p: &str) -> (Value, Value, Value) {
    let l = s.listen(h, p).expect("listens");
    let c = s.connect(h, p).expect("connects");
    let ln = s.number(h, l, true).expect("a listener");
    let a = s.accept(h, ln).expect("accepts");
    (l, c, a)
}

#[test]
fn written_and_read() {
    let (mut s, mut h, p) = (Sockets::default(), Heap::new(), path("rw"));
    let (_l, c, a) = three(&mut s, &mut h, &p);
    let (cn, an) = (s.number(&h, c, false).unwrap(), s.number(&h, a, false).unwrap());
    s.write(cn, b"hello").expect("written");
    match s.read_exactly(an, 5) {
        Read::Data(v) => assert_eq!(v, b"hello"),
        _ => panic!("no data"),
    }
    s.close(cn);
    assert!(matches!(s.read(an, 10), Read::End));
    let _ = std::fs::remove_file(&p);
}

#[test]
fn a_handle_no_one_holds_is_reclaimed() {
    let (mut s, mut h, p) = (Sockets::default(), Heap::new(), path("reclaim"));
    let (l, c, a) = three(&mut s, &mut h, &p);
    let an = s.number(&h, a, false).unwrap();
    assert_eq!(s.open(), 3);
    assert_eq!(s.reclaim(&mut h), 0, "each held still (no collection yet)");
    // The connection's handle let go; the others held.
    let _ = c;
    let mut roots = [l, a];
    h.collect(&mut [&mut roots]);
    assert_eq!(s.reclaim(&mut h), 1);
    assert_eq!(s.open(), 2);
    assert_eq!(s.number(&h, roots[1], false), Some(an), "the one held kept, where it is");
    // Its descriptor closed: the accepted end reads the end.
    assert!(matches!(s.read(an, 10), Read::End));
    let _ = std::fs::remove_file(&p);
}

#[test]
fn reclaimed_with_a_read_in_flight() {
    let (mut s, mut h, p) = (Sockets::default(), Heap::new(), path("flight"));
    let (l, c, a) = three(&mut s, &mut h, &p);
    let an = s.number(&h, a, false).unwrap();
    assert!(!s.ready(an), "a read asked, nothing written");
    let _ = a;
    let mut roots = [l, c];
    h.collect(&mut [&mut roots]);
    assert_eq!(s.reclaim(&mut h), 1);
    // The client writes to a peer closed: the kernel has let it go.
    let cn = s.number(&h, roots[1], false).unwrap();
    let r = s.write(cn, b"x");
    let r2 = s.write(cn, b"y");
    assert!(r.is_err() || r2.is_err(), "the accepted end is closed");
    let _ = std::fs::remove_file(&p);
}
