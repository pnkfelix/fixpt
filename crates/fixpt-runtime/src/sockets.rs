//! Sockets (`TODO.md` §337, 7; kayak's item 6): Unix-domain stream sockets,
//! their reads, accepts and writes completion-shaped (`fixpt_memmgmt::aio`:
//! io_uring, or `poll`).
//!
//! A program holds a handle, a vector of two (its number and whether it is
//! a listener), mutable so that no compiler copies it (a copy would let a
//! weak reference to the one be cleared while the other lives). The table
//! here holds each open descriptor by number, with what its read or accept
//! last completed: a completion is kept in its socket's slot until taken,
//! so a `pselect` arm not chosen loses nothing (`ready` asks; the scheduler
//! waits on `wait_fds`). A read gives what has come, at most `MAX_READ`
//! bytes, more kept for the next.
//!
//! Reclaiming (the user's, 2026-12-04: "an explicit operation we still have
//! to call from time to time ... all we need then is to tell when the other
//! object was collected"): beside each handle, a weak reference to it, in
//! the heap's global `%fx26-socket-handles`, a list of `(number . weak)`;
//! `reclaim` closes each socket whose handle a collection found
//! unreachable, which nothing can use again. `listen-local`,
//! `connect-local` and `accept` reclaim too, when the table has doubled
//! since. No finalizer. An operation in flight on a socket closed is
//! cancelled; its buffer and its own copy of the descriptor are
//! `fixpt_memmgmt::aio`'s until the kernel lets them go.

use fixpt_hash::HashMap;
use fixpt_heap::{Heap, ObjType, Value};
use fixpt_memmgmt::aio::{Aio, Done, Token};
use std::io;
use std::os::fd::OwnedFd;

/// The most a read gives at once.
pub const MAX_READ: usize = 65536;
/// The global holding the handles' weak references.
const HANDLES: &str = "%fx26-socket-handles";

/// What a read or an accept completed, waiting to be taken.
enum Got {
    Data(Vec<u8>),
    End,
    Conn(OwnedFd),
    Failed(io::Error),
}

/// A socket's read or accept: none asked, asked, or completed.
enum Slot {
    Idle,
    Asked(Token),
    Got(Got),
}

struct Entry {
    fd: OwnedFd,
    listener: bool,
    slot: Slot,
}

/// What a read gives.
pub enum Read {
    Data(Vec<u8>),
    End,
    Failed(io::Error),
}

/// The table of sockets, and their completions' queue.
#[derive(Default)]
pub struct Sockets {
    /// Made at the first operation, so that a runtime with none makes no
    /// ring.
    aio: Option<Aio>,
    entries: HashMap<i64, Entry>,
    next: i64,
    /// Which socket each pending read or accept is for.
    asked: HashMap<Token, i64>,
    /// Sends completed, by token, until their waiter takes them.
    sent: HashMap<Token, Done>,
    /// The table's size after the last reclaiming.
    swept_at: usize,
}

impl Sockets {
    fn aio(&mut self) -> &mut Aio {
        self.aio.get_or_insert_with(Aio::new)
    }

    /// Whether this runtime's are io_uring's (once one is made).
    pub fn is_uring(&mut self) -> bool {
        self.aio().is_uring()
    }

    /// A handle for descriptor `fd`, its weak reference noted.
    fn add(&mut self, heap: &mut Heap, fd: OwnedFd, listener: bool) -> Value {
        if self.entries.len() >= 2 * self.swept_at.max(8) {
            self.reclaim(heap);
        }
        fixpt_memmgmt::aio::no_sigpipe(&fd);
        self.next += 1;
        let n = self.next;
        self.entries.insert(n, Entry { fd, listener, slot: Slot::Idle });
        let h = heap.vector_from(&[Value::fixnum(n), Value::boolean(listener)]);
        let weak = heap.make_weak_pair(h, Value::NULL);
        let e = heap.cons(Value::fixnum(n), weak);
        let sym = heap.intern_static(HANDLES);
        let slot = heap.symbol_ref(sym);
        let old = heap.global_at(&slot);
        let old = if old.is_pair() || old == Value::NULL { old } else { Value::NULL };
        let l = heap.cons(e, old);
        heap.set_global_at(&slot, l);
        h
    }

    /// Handle `h`'s number, if it is a handle of an open socket (a listener
    /// if `listener`).
    pub fn number(&self, heap: &Heap, h: Value, listener: bool) -> Option<i64> {
        if heap.obj_type(h) != Some(ObjType::Vector) || heap.obj_len(h) != 2 {
            return None;
        }
        let n = heap.obj_ref(h, 0);
        let n = n.is_fixnum().then(|| n.as_fixnum())?;
        self.entries.get(&n).filter(|e| e.listener == listener).map(|_| n)
    }

    /// A socket listening at `path`.
    pub fn listen(&mut self, heap: &mut Heap, path: &str) -> io::Result<Value> {
        #[cfg(unix)]
        {
            let l = std::os::unix::net::UnixListener::bind(path)?;
            Ok(self.add(heap, l.into(), true))
        }
        #[cfg(not(unix))]
        {
            let _ = (heap, path);
            Err(no_sockets())
        }
    }

    /// A socket connected to the one listening at `path` (at once: a local
    /// connection waits only while the listener's queue is full).
    pub fn connect(&mut self, heap: &mut Heap, path: &str) -> io::Result<Value> {
        #[cfg(unix)]
        {
            let s = std::os::unix::net::UnixStream::connect(path)?;
            Ok(self.add(heap, s.into(), false))
        }
        #[cfg(not(unix))]
        {
            let _ = (heap, path);
            Err(no_sockets())
        }
    }

    /// Socket `n`'s read or accept asked, if none is pending or done.
    fn ask(&mut self, n: i64) {
        let Some(e) = self.entries.get(&n) else { return };
        if !matches!(e.slot, Slot::Idle) {
            return;
        }
        let fd = e.fd.try_clone();
        let listener = e.listener;
        let t = match fd {
            Ok(fd) => {
                let aio = self.aio();
                if listener { aio.accept(&fd) } else { aio.recv(&fd, MAX_READ) }
            }
            Err(err) => {
                self.entries.get_mut(&n).expect("there").slot = Slot::Got(Got::Failed(err));
                return;
            }
        };
        self.asked.insert(t, n);
        self.entries.get_mut(&n).expect("there").slot = Slot::Asked(t);
    }

    /// The completions there are now put where they are waited for.
    pub fn settle(&mut self) {
        let Some(aio) = &mut self.aio else { return };
        for (t, d) in aio.take() {
            if let Some(n) = self.asked.remove(&t) {
                // A socket closed meanwhile has none to keep it.
                if let Some(e) = self.entries.get_mut(&n) {
                    e.slot = Slot::Got(match d {
                        Done::Accepted(fd) => Got::Conn(fd),
                        Done::Received(v) if v.is_empty() => Got::End,
                        Done::Received(v) => Got::Data(v),
                        Done::Failed(err) => Got::Failed(err),
                        Done::Sent | Done::Cancelled => Got::Failed(io::Error::other("cancelled")),
                    });
                }
            } else {
                self.sent.insert(t, d);
            }
        }
    }

    /// Whether socket `n` (a listener if `listener`) has a read or accept
    /// completed to take: asked if none is, and what has come settled.
    pub fn ready(&mut self, n: i64) -> bool {
        self.ask(n);
        self.settle();
        self.entries.get(&n).is_none_or(|e| matches!(e.slot, Slot::Got(_)))
    }

    /// What to `poll` for completions (none if nothing is pending).
    pub fn wait_fds(&self) -> Vec<(i32, i16)> {
        self.aio.as_ref().map(Aio::wait_fds).unwrap_or_default()
    }

    /// Waiting until socket `n`'s read or accept has completed, the whole
    /// runtime with it (as `read-byte` waits; a `pselect` arm waits its
    /// task alone).
    fn wait_for(&mut self, n: i64) {
        while !self.ready(n) {
            self.aio().wait(-1);
        }
    }

    /// A connection on listener `n`, waited for.
    pub fn accept(&mut self, heap: &mut Heap, n: i64) -> io::Result<Value> {
        self.wait_for(n);
        let e = self.entries.get_mut(&n).ok_or_else(closed)?;
        match std::mem::replace(&mut e.slot, Slot::Idle) {
            Slot::Got(Got::Conn(fd)) => Ok(self.add(heap, fd, false)),
            Slot::Got(Got::Failed(err)) => Err(err),
            _ => Err(io::Error::other("accept: no connection")),
        }
    }

    /// What has come on socket `n`, at most `max` bytes, waited for; more
    /// kept for the next read; its end, kept for every read after.
    pub fn read(&mut self, n: i64, max: usize) -> Read {
        self.wait_for(n);
        let Some(e) = self.entries.get_mut(&n) else { return Read::Failed(closed()) };
        match std::mem::replace(&mut e.slot, Slot::Idle) {
            Slot::Got(Got::Data(mut v)) => {
                if v.len() > max {
                    let rest = v.split_off(max);
                    e.slot = Slot::Got(Got::Data(rest));
                }
                Read::Data(v)
            }
            Slot::Got(Got::End) => {
                e.slot = Slot::Got(Got::End);
                Read::End
            }
            Slot::Got(Got::Failed(err)) => Read::Failed(err),
            other => {
                e.slot = other;
                Read::Failed(io::Error::other("read: nothing read"))
            }
        }
    }

    /// Exactly `count` bytes from socket `n`, waited for; the end if it
    /// comes before any; a failure if it comes after some.
    pub fn read_exactly(&mut self, n: i64, count: usize) -> Read {
        let mut out = Vec::with_capacity(count);
        while out.len() < count {
            match self.read(n, count - out.len()) {
                Read::Data(v) => out.extend(v),
                Read::End if out.is_empty() => return Read::End,
                Read::End => return Read::Failed(io::Error::new(io::ErrorKind::UnexpectedEof, "the stream ended within the bytes asked for")),
                Read::Failed(err) => return Read::Failed(err),
            }
        }
        Read::Data(out)
    }

    /// All of `bytes` written to socket `n`, waited for.
    pub fn write(&mut self, n: i64, bytes: &[u8]) -> io::Result<()> {
        let fd = self.entries.get(&n).ok_or_else(closed)?.fd.try_clone()?;
        let t = self.aio().send(&fd, bytes);
        loop {
            self.settle();
            if let Some(d) = self.sent.remove(&t) {
                return match d {
                    Done::Sent => Ok(()),
                    Done::Failed(err) => Err(err),
                    _ => Err(io::Error::other("write: cancelled")),
                };
            }
            self.aio().wait(-1);
        }
    }

    /// Socket `n` closed, what it has pending cancelled: its descriptor
    /// closed once the kernel lets go of its own copy.
    pub fn close(&mut self, n: i64) {
        if let Some(e) = self.entries.remove(&n)
            && let Slot::Asked(t) = e.slot
        {
            self.aio().cancel(t);
        }
    }

    /// Each socket whose handle a collection found unreachable closed; how
    /// many. The handles' list kept to those left.
    pub fn reclaim(&mut self, heap: &mut Heap) -> usize {
        let sym = heap.intern_static(HANDLES);
        let slot = heap.symbol_ref(sym);
        let mut l = heap.global_at(&slot);
        let mut kept = Vec::new();
        let mut gone = Vec::new();
        while l.is_pair() {
            let e = heap.car(l);
            let n = heap.car(e).as_fixnum();
            if heap.weak_car(heap.cdr(e)).is_some() && self.entries.contains_key(&n) {
                kept.push(e);
            } else {
                gone.push(n);
            }
            l = heap.cdr(l);
        }
        let mut closed = 0;
        for n in gone {
            if self.entries.contains_key(&n) {
                self.close(n);
                closed += 1;
            }
        }
        let rest = heap.list_from(&kept);
        heap.set_global_at(&slot, rest);
        self.swept_at = self.entries.len();
        closed
    }

    /// How many sockets are open.
    pub fn open(&self) -> usize {
        self.entries.len()
    }
}

fn closed() -> io::Error {
    io::Error::new(io::ErrorKind::NotConnected, "the socket is closed")
}

/// No local sockets on WebAssembly (`docs/web.md`).
#[cfg(not(unix))]
fn no_sockets() -> io::Error {
    io::Error::new(io::ErrorKind::Unsupported, "no sockets on WebAssembly")
}
