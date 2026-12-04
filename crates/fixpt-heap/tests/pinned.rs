//! Pinned bytevectors (`Heap::make_pinned_bytevector`, `TODO.md` §336):
//! laid out as any bytevector, at an address that never changes while the
//! bytevector lives; a full collection marks one where it is and gives back
//! the run of one it does not reach, a minor collection never does.

use fixpt_heap::{Heap, Value};

fn bytes(h: &Heap, v: Value) -> Vec<u8> {
    (0..h.bytevector_len(v)).map(|i| h.bytevector_ref(v, i)).collect()
}

/// Lists made and dropped, enough for the nursery to fill.
fn garbage(h: &mut Heap) {
    for _ in 0..50 {
        (0..1_000).fold(Value::NULL, |l, i| h.cons(Value::fixnum(i), l));
    }
}

#[test]
fn a_pinned_bytevector_stays_where_it_is_through_every_collection() {
    let mut h = Heap::new();
    h.set_nursery(4096);
    let v = h.make_pinned_bytevector(100_003, 7);
    assert!(h.is_pinned(v));
    for i in 0..1_000 {
        h.bytevector_set(v, i, (i % 251) as u8);
    }
    // Held from an ordinary object, which moves.
    let holder = h.cons(v, Value::NULL);
    let mut roots = [holder];
    for round in 0..4 {
        garbage(&mut h);
        if round % 2 == 0 {
            h.collect_due(&mut [&mut roots]);
        } else {
            h.collect(&mut [&mut roots]);
        }
        h.verify().expect("sound");
        assert_eq!(h.car(roots[0]), v, "not moved, round {round}");
    }
    let got = bytes(&h, v);
    assert_eq!(got.len(), 100_003);
    assert!(got[..1_000].iter().enumerate().all(|(i, &b)| b == (i % 251) as u8));
    assert!(got[1_000..].iter().all(|&b| b == 7), "the rest as filled");
}

#[test]
fn one_not_reached_is_given_back_and_its_run_reused() {
    let mut h = Heap::new();
    let dropped = h.make_pinned_bytevector(10, 1);
    let kept = h.make_pinned_bytevector(10, 2);
    let mut roots = [kept];
    h.collect(&mut [&mut roots]);
    h.verify().expect("sound");
    assert!(!h.is_pinned(dropped), "its run given back");
    assert!(h.is_pinned(kept) && roots[0] == kept);
    let next = h.make_pinned_bytevector(10, 3);
    assert_eq!(next, dropped, "the run given back, reused");
    assert_eq!(bytes(&h, next), vec![3; 10], "made afresh");
    assert_eq!(bytes(&h, kept), vec![2; 10]);
}

#[test]
fn a_weak_reference_to_one_not_reached_is_cleared() {
    let mut h = Heap::new();
    let (dead, live) = (h.make_pinned_bytevector(8, 0), h.make_pinned_bytevector(8, 0));
    let (w1, w2) = (h.make_weak_pair(dead, Value::NULL), h.make_weak_pair(live, Value::NULL));
    let mut roots = [w1, w2, live];
    h.collect(&mut [&mut roots]);
    assert_eq!(h.weak_car(roots[0]), None, "nothing else held it");
    assert_eq!(h.weak_car(roots[1]), Some(live), "held, and where it was");
    h.verify().expect("sound");
}

#[test]
fn copied_into_another_heap_it_is_an_ordinary_bytevector() {
    let mut h = Heap::new();
    let v = h.make_pinned_bytevector(20, 9);
    h.bytevector_set(v, 0, 1);
    let mut other = Heap::new();
    let (copy, _) = other.copy_graph_with(&h, v, |_| false, &Default::default());
    assert!(!other.is_pinned(copy), "a dump's heap holds no pinned object");
    assert_eq!(bytes(&other, copy), bytes(&h, v));
}

/// A file mapped as a frozen bytevector (`Heap::map_bytes`, `TODO.md` §337,
/// 2): its bytes read where they are, through collections; not reached,
/// its run given back as memory the heap writes again.
#[test]
fn a_mapped_file_is_read_in_place_and_its_run_given_back() {
    let path = std::env::temp_dir().join(format!("fixpt-map-bytes-{}", std::process::id()));
    let data: Vec<u8> = (0..200_003u32).map(|i| (i * 7 % 251) as u8).collect();
    std::fs::write(&path, &data).unwrap();
    let file = fixpt_memmgmt::Mapped::from_file(std::fs::File::open(&path).unwrap(), false).unwrap();
    let mut h = Heap::new();
    let fixpt_heap::MapBytes::Mapped(v) = h.map_bytes(&file) else { panic!("not mapped") };
    drop(file);
    std::fs::remove_file(&path).unwrap();
    assert!(h.is_pinned(v));
    let mut roots = [h.cons(v, Value::NULL)];
    garbage(&mut h);
    h.collect(&mut [&mut roots]);
    h.verify().expect("sound");
    assert_eq!(h.car(roots[0]), v, "not moved");
    assert_eq!(bytes(&h, v), data, "the file's bytes, removed from its directory since");
    let mut none: [Value; 0] = [];
    h.collect(&mut [&mut none]);
    assert!(!h.is_pinned(v), "given back");
    // Its run reused, written: anonymous memory again, not the file's.
    let w = h.make_pinned_bytevector(200_003, 9);
    assert_eq!(w.index() >> 13, v.index() >> 13, "the run reused");
    h.bytevector_set(w, 5, 1);
    assert_eq!(h.bytevector_ref(w, 5), 1);
    assert!(bytes(&h, w).iter().enumerate().all(|(i, &b)| b == if i == 5 { 1 } else { 9 }));
}
