//! Asynchronous I/O (`fixpt_memmgmt::aio`, `TODO.md` §337, 7), each test on
//! io_uring (where there is one) and on `poll`: a send and a receive, an
//! accept, a send larger than a socket holds while the other end reads, a
//! receive cancelled, the end, a send to a closed peer failing (not a
//! `SIGPIPE`), and an `Aio` dropped with a receive pending.

use fixpt_memmgmt::aio::{Aio, Done, Token};
use std::io::{Read as _, Write as _};
use std::os::fd::OwnedFd;
use std::os::unix::net::{UnixListener, UnixStream};

/// Each kind of `Aio` this machine has.
fn kinds() -> Vec<Aio> {
    let mut out = vec![Aio::with(false)];
    let uring = Aio::with(true);
    if uring.is_uring() {
        out.push(uring);
    } else {
        eprintln!("no io_uring here: `poll` alone");
    }
    out
}

thread_local! {
    /// Completions taken but not yet asked for.
    static KEPT: std::cell::RefCell<Vec<(Token, Done)>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// `t`'s completion, waited for (at most ten seconds); the others taken
/// meanwhile kept for their turn.
fn done(aio: &mut Aio, t: Token) -> Done {
    let start = std::time::Instant::now();
    loop {
        let kept = KEPT.with(|k| {
            let mut k = k.borrow_mut();
            k.extend(aio.take());
            k.iter().position(|(u, _)| *u == t).map(|i| k.remove(i).1)
        });
        if let Some(d) = kept {
            return d;
        }
        assert!(start.elapsed().as_secs() < 10, "no completion");
        aio.wait(100);
    }
}

/// `t`'s completion, if it is there now.
fn done_now(aio: &mut Aio, t: Token) -> Option<Done> {
    KEPT.with(|k| {
        let mut k = k.borrow_mut();
        k.extend(aio.take());
        k.iter().position(|(u, _)| *u == t).map(|i| k.remove(i).1)
    })
}

fn pair() -> (OwnedFd, OwnedFd) {
    let (a, b) = UnixStream::pair().unwrap();
    (a.into(), b.into())
}

#[test]
fn bytes_sent_and_received() {
    for mut aio in kinds() {
        let (a, b) = pair();
        let r = aio.recv(&b, 100);
        let s = aio.send(&a, b"hello");
        assert!(matches!(done(&mut aio, s), Done::Sent));
        match done(&mut aio, r) {
            Done::Received(v) => assert_eq!(v, b"hello"),
            d => panic!("{d:?}"),
        }
    }
}

#[test]
fn a_connection_accepted() {
    for (i, mut aio) in kinds().into_iter().enumerate() {
        let path = std::env::temp_dir().join(format!("fixpt-aio-{}-{i}", std::process::id()));
        let _ = std::fs::remove_file(&path);
        let l: OwnedFd = UnixListener::bind(&path).unwrap().into();
        let t = aio.accept(&l);
        let mut c = UnixStream::connect(&path).unwrap();
        let s = match done(&mut aio, t) {
            Done::Accepted(s) => s,
            d => panic!("{d:?}"),
        };
        c.write_all(b"hi").unwrap();
        let r = aio.recv(&s, 10);
        assert!(matches!(done(&mut aio, r), Done::Received(v) if v == b"hi"));
        let _ = std::fs::remove_file(&path);
    }
}

#[test]
fn a_send_larger_than_the_socket_holds_while_the_other_end_reads() {
    for mut aio in kinds() {
        let (a, b) = pair();
        let big: Vec<u8> = (0..4_000_000u32).map(|i| (i % 251) as u8).collect();
        let s = aio.send(&a, &big);
        let mut got = Vec::new();
        let mut sent = false;
        while got.len() < big.len() || !sent {
            if got.len() < big.len() {
                let r = aio.recv(&b, 65536);
                match done(&mut aio, r) {
                    Done::Received(v) => got.extend(v),
                    d => panic!("{d:?}"),
                }
            }
            if let Some(d) = done_now(&mut aio, s) {
                assert!(matches!(d, Done::Sent), "{d:?}");
                sent = true;
            }
            if got.len() == big.len() && !sent {
                assert!(matches!(done(&mut aio, s), Done::Sent));
                sent = true;
            }
        }
        assert!(got == big);
    }
}

#[test]
fn a_receive_cancelled_and_the_end() {
    for mut aio in kinds() {
        let (a, b) = pair();
        let r = aio.recv(&b, 10);
        aio.cancel(r);
        assert!(matches!(done(&mut aio, r), Done::Cancelled));
        assert_eq!(aio.pending(), 0);
        drop(a);
        let r = aio.recv(&b, 10);
        assert!(matches!(done(&mut aio, r), Done::Received(v) if v.is_empty()), "the end");
    }
}

#[test]
fn a_send_to_a_closed_peer_fails() {
    for mut aio in kinds() {
        let (a, b) = pair();
        drop(b);
        let s = aio.send(&a, b"lost");
        match done(&mut aio, s) {
            Done::Failed(e) => assert_eq!(e.raw_os_error(), Some(libc::EPIPE)),
            d => panic!("{d:?}"),
        }
    }
}

#[test]
fn dropped_with_a_receive_pending() {
    for mut aio in kinds() {
        let (mut a, b) = UnixStream::pair().unwrap();
        let b: OwnedFd = b.into();
        let _r = aio.recv(&b, 10);
        drop(aio);
        // The descriptor still the caller's, the operation gone with its
        // buffer: what is written now is there to read.
        a.write_all(b"after").unwrap();
        let mut s = UnixStream::from(b);
        let mut buf = [0u8; 5];
        s.read_exact(&mut buf).unwrap();
        assert_eq!(&buf, b"after");
    }
}
