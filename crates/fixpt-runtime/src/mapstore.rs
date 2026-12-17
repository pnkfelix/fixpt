//! A mapping's store (the user's, 2026-12-07: for language servers' and
//! incremental compilers' caches): a directory of mapping files
//! (`mapfile.rs`), its layers, read as one mapping, newest first, a key
//! marked removed in a newer layer hidden in the older. Written only by
//! publishing a layer, never in place:
//!
//! - `MANIFEST`, which layers, newest first: `FXS`, its version (1); the
//!   fingerprint of the shape of `(7 k v)`, as each layer's; how many keys
//!   the layers have; the number the next layer takes (each a `u64`); how
//!   many layers (a `u32`); then each one's number (a `u64`). Little-endian.
//!   The next layer's number is the store's version: each publishing makes
//!   it one more.
//! - `layer-N.fxm`, layer `N`: a mapping's file, never written again.
//! - `LOCK`, empty, locked while a layer is published.
//!
//! A layer is written whole beside the store, under a name of its own; then,
//! `LOCK` locked (the system's lock, which a process's end lets go), the
//! manifest read, the version checked, the layer named `layer-N.fxm` for
//! the next number, a manifest naming it put in the old one's place by a
//! rename, and every layer it does not name removed. A reader takes no
//! lock: it sees the store before a publishing or after, never between; a
//! layer it has open stays its own (a file removed while open is the
//! reader's until it closes it); one that read the old manifest and finds a
//! layer gone reads the manifest again. No program's code runs while the
//! lock is held, and a layer's number is given under it alone, so two
//! writers never lose a layer, and a merge never removes one another writer
//! is publishing (the user's, 2026-12-07: transactions, optimistic: a
//! snapshot's commit a conflict if the store moved since).
//!
//! Every write is a layer published against a base ([`Base`]): adding, the
//! store as it is; committing, the snapshot's version; merging, the
//! snapshot's layers replaced, those published since kept above. What a
//! program gives [`publish_bytes`] is checked whole first, so that no
//! program makes a store that is not one; the evaluator written in FX-26
//! writes its layers so, and so takes the same lock.

use crate::data::{self, PlanCache, Unwritable};
use crate::world::FileBytes;
use fixpt_heap::{Heap, Value};
use std::io;
use std::sync::atomic::{AtomicU64, Ordering};

const MAGIC: &[u8; 3] = b"FXS";
const VERSION: u8 = 1;
const HEADER: usize = 32;
pub const MANIFEST: &str = "MANIFEST";
pub const LOCK: &str = "LOCK";
/// How often a reader reads the manifest again, a layer it names gone.
pub const TRIES: usize = 8;

/// A store's manifest.
#[derive(Clone, Debug, Default)]
pub struct Manifest {
    /// How many keys its layers have.
    pub count: u64,
    /// The number the next layer takes.
    pub next: u64,
    /// Its layers' numbers, newest first.
    pub layers: Vec<u64>,
}

fn u64_at(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(b[at..at + 8].try_into().expect("eight bytes"))
}

impl Manifest {
    /// Manifest bytes `b` read, of a store of the shape whose fingerprint
    /// is `fingerprint`; or the offset of the first field found wrong.
    pub fn read(b: &[u8], fingerprint: u64) -> Result<Manifest, usize> {
        if b.len() < HEADER || &b[..3] != MAGIC || b[3] != VERSION {
            return Err(0);
        }
        if u64_at(b, 4) != fingerprint {
            return Err(4);
        }
        let n = u32::from_le_bytes(b[28..32].try_into().expect("four bytes")) as usize;
        if b.len() != HEADER + 8 * n {
            return Err(28);
        }
        let (count, next) = (u64_at(b, 12), u64_at(b, 20));
        let layers: Vec<u64> = (0..n).map(|i| u64_at(b, HEADER + 8 * i)).collect();
        if let Some(i) = layers.iter().position(|&l| l == 0 || l >= next) {
            return Err(HEADER + 8 * i);
        }
        Ok(Manifest { count, next, layers })
    }

    /// Its bytes.
    pub fn bytes(&self, fingerprint: u64) -> Vec<u8> {
        let mut out = Vec::with_capacity(HEADER + 8 * self.layers.len());
        out.extend_from_slice(MAGIC);
        out.push(VERSION);
        out.extend_from_slice(&fingerprint.to_le_bytes());
        out.extend_from_slice(&self.count.to_le_bytes());
        out.extend_from_slice(&self.next.to_le_bytes());
        out.extend_from_slice(&(self.layers.len() as u32).to_le_bytes());
        for l in &self.layers {
            out.extend_from_slice(&l.to_le_bytes());
        }
        out
    }

    /// An empty store's: no layers, the first to be 1.
    pub fn empty() -> Manifest {
        Manifest { count: 0, next: 1, layers: Vec::new() }
    }
}

/// Layer `n`'s file's name.
pub fn layer_name(n: u64) -> String {
    format!("layer-{n}.fxm")
}

/// Path `name` in directory `dir`.
pub fn path(dir: &str, name: &str) -> String {
    std::path::Path::new(dir).join(name).to_string_lossy().into_owned()
}

/// The manifest of the store in directory `dir`: an empty store's if it
/// has none; or the offset of the field found wrong. A failure if `dir` is
/// no directory.
pub fn manifest(dir: &str, fingerprint: u64) -> io::Result<Result<Manifest, usize>> {
    if !std::fs::metadata(dir)?.is_dir() {
        return Err(io::Error::new(io::ErrorKind::NotADirectory, "a mapping's store is a directory"));
    }
    match crate::world::read_regular_file(&path(dir, MANIFEST)) {
        Ok(b) => Ok(Manifest::read(&b, fingerprint)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(Ok(Manifest::empty())),
        Err(e) => Err(e),
    }
}

/// What a store's operation came to.
pub enum Outcome {
    Done,
    /// The store moved since the snapshot a commit was made against.
    Conflict,
    /// A key or value of `changes` that no file can hold.
    Unwritable(Unwritable),
    /// The offset of the field found wrong, in the manifest, in a layer's
    /// header, or in the bytes a program gave.
    Bad(usize),
    /// A commit's snapshot is no store's.
    Unstored,
    Failed(io::Error),
}

/// The store in directory `dir`, its layers read (mapped, outside the
/// heap): its manifest and their bytes, newest first, each's header
/// checked. A layer found gone, the manifest read again.
fn read(dir: &str, fingerprint: u64) -> Result<(Manifest, Vec<FileBytes>), Outcome> {
    'tries: for _ in 0..TRIES {
        let m = match manifest(dir, fingerprint) {
            Ok(Ok(m)) => m,
            Ok(Err(at)) => return Err(Outcome::Bad(at)),
            Err(e) => return Err(Outcome::Failed(e)),
        };
        let mut files = Vec::new();
        for &l in &m.layers {
            match crate::world::map_regular_file(&path(dir, &layer_name(l))) {
                Ok(f) => {
                    if let Err(at) = crate::mapfile::check_head(&f, fingerprint) {
                        return Err(Outcome::Bad(at));
                    }
                    files.push(f);
                }
                Err(e) if e.kind() == io::ErrorKind::NotFound => continue 'tries,
                Err(e) => return Err(Outcome::Failed(e)),
            }
        }
        return Ok((m, files));
    }
    Err(Outcome::Failed(gone()))
}

/// Why a store could not be read: its layers kept going.
pub fn gone() -> io::Error {
    io::Error::new(io::ErrorKind::NotFound, "the store's layers were removed as often as its manifest was read")
}

/// What a layer is published against.
#[derive(Clone, Copy)]
enum Base {
    /// The store as it is then (adding).
    Current,
    /// Version `v` (committing): a conflict if the store is at another.
    At(u64),
    /// Version `v`'s layers made one (merging): those numbered below `v`
    /// replaced by it, at the bottom, each published since kept above it;
    /// nothing done if none is left (a merge since took them).
    Merging(u64),
}

/// The keys and values of `changes` (a mapping), then the keys of
/// `removed` (a list) that `changes` does not have, each marked removed, as
/// `desc` describes them: entries a layer holds, in that order. Or why a
/// key or value of `changes` cannot be written. `Err` for what the checkers
/// rule out.
fn encoded(plans: &mut PlanCache, heap: &mut Heap, desc: Value, changes: Value, removed: Value) -> Result<Result<(u64, Vec<(Vec<u8>, Vec<u8>)>), Unwritable>, String> {
    let (plan, kn, vn) = crate::mapfile::plan_of(plans, heap, desc)?;
    let mut entries: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
    let mut keys = fixpt_hash::HashSet::default();
    for (k, v) in crate::mapfile::entries_of(heap, changes)? {
        let kb = match data::encode_part(heap, &plan, kn, k, false)? {
            Ok(b) => b,
            Err(why) => return Ok(Err(why)),
        };
        let vb = match data::encode_part(heap, &plan, vn, v, false)? {
            Ok(b) => b,
            Err(why) => return Ok(Err(why)),
        };
        keys.insert(kb.clone());
        entries.push((kb, vb));
    }
    let mut l = removed;
    while l.is_pair() {
        // A key no file can hold is in no layer: nothing to remove.
        if let Ok(kb) = data::encode_part(heap, &plan, kn, heap.car(l), false)?
            && keys.insert(kb.clone())
        {
            entries.push((kb, Vec::new()));
        }
        l = heap.cdr(l);
    }
    Ok(Ok((plan.fingerprint(), entries)))
}

/// A layer added to the store in directory `dir`, of `changes` (a mapping)
/// and `removed` (a list of keys, marked removed, unless `changes` has
/// them), keys and values as `desc` describes them, published on the store
/// as it is then. Nothing written if both are empty. `Err` for what the
/// checkers rule out.
pub fn add(plans: &mut PlanCache, heap: &mut Heap, desc: Value, dir: &str, changes: Value, removed: Value) -> Result<Outcome, String> {
    let (fingerprint, entries) = match encoded(plans, heap, desc, changes, removed)? {
        Ok(e) => e,
        Err(why) => return Ok(Outcome::Unwritable(why)),
    };
    if entries.is_empty() {
        return Ok(Outcome::Done);
    }
    // The store checked before anything is written beside it.
    if let Err(o) = read(dir, fingerprint) {
        return Ok(o);
    }
    layer_of(dir, fingerprint, &entries, Base::Current)
}

/// A layer of `changes` and `removed`, as [`add`]'s, committed to the store
/// mapped table `snapshot` is a snapshot of, if the store is still at the
/// snapshot's version: else a conflict, nothing written. A conflict too if
/// both are empty and the store moved; done if it did not.
pub fn commit(plans: &mut PlanCache, heap: &mut Heap, desc: Value, snapshot: Value, changes: Value, removed: Value) -> Result<Outcome, String> {
    let Some((dir, version)) = crate::mapfile::store_of(heap, snapshot) else {
        return Ok(Outcome::Unstored);
    };
    let (fingerprint, entries) = match encoded(plans, heap, desc, changes, removed)? {
        Ok(e) => e,
        Err(why) => return Ok(Outcome::Unwritable(why)),
    };
    let m = match read(&dir, fingerprint) {
        Ok((m, _)) => m,
        Err(o) => return Ok(o),
    };
    if m.next != version {
        return Ok(Outcome::Conflict);
    }
    if entries.is_empty() {
        return Ok(Outcome::Done);
    }
    layer_of(&dir, fingerprint, &entries, Base::At(version))
}

/// A layer of `entries` published on the store in `dir` against `base`.
fn layer_of(dir: &str, fingerprint: u64, entries: &[(Vec<u8>, Vec<u8>)], base: Base) -> Result<Outcome, String> {
    let slices: Vec<(&[u8], &[u8])> = entries.iter().map(|(k, v)| (&k[..], &v[..])).collect();
    let head = crate::mapfile::head(fingerprint, &slices)?;
    let pending = Pending::write(dir, |w| {
        w.write_all(&head)?;
        crate::mapfile::write_entries(w, &slices)
    });
    Ok(match pending {
        Ok(p) => publish(dir, fingerprint, p, base),
        Err(e) => Outcome::Failed(e),
    })
}

/// The store in directory `dir`'s layers merged into one: each key it has,
/// once, as a walk of it gives them, written from the layers as they are
/// mapped, never held whole; published in their place, each layer
/// published since kept above it. Nothing done if it has none.
pub fn merge(plans: &mut PlanCache, heap: &Heap, desc: Value, dir: &str) -> Result<Outcome, String> {
    let (plan, _, _) = crate::mapfile::plan_of(plans, heap, desc)?;
    let fingerprint = plan.fingerprint();
    let (m, files) = match read(dir, fingerprint) {
        Ok(r) => r,
        Err(o) => return Ok(o),
    };
    if m.layers.is_empty() {
        return Ok(Outcome::Done);
    }
    let ls: Vec<&[u8]> = files.iter().map(|f| &f[..]).collect();
    let mut entries = Vec::new();
    for (i, b) in ls.iter().enumerate() {
        for at in crate::mapfile::entry_offsets(b)? {
            if crate::mapfile::live_in(&ls, i, at)? {
                let (kl, vl) = crate::mapfile::entry_lengths(b, at).expect("checked");
                entries.push((&b[at + 8..at + 8 + kl], &b[at + 8 + kl..at + 8 + kl + vl]));
            }
        }
    }
    let head = crate::mapfile::head(fingerprint, &entries)?;
    let pending = Pending::write(dir, |w| {
        w.write_all(&head)?;
        crate::mapfile::write_entries(w, &entries)
    });
    drop(entries);
    drop(files);
    Ok(match pending {
        Ok(p) => publish(dir, fingerprint, p, Base::Merging(m.next)),
        Err(e) => Outcome::Failed(e),
    })
}

/// A mapping's file's bytes `b`, a program's (`%mapping-store-publish!`:
/// the evaluator written in FX-26 writes its layers so), published on the
/// store in `dir` as made against `version`: as a merge of its layers if
/// `merging`, else as a layer added (a conflict if the store moved). The
/// bytes checked whole first, then the store, as [`commit`] checks it.
pub fn publish_bytes(dir: &str, b: &[u8], version: u64, merging: bool) -> Outcome {
    let fingerprint = match crate::mapfile::check_whole(b) {
        Ok(f) => f,
        Err(at) => return Outcome::Bad(at),
    };
    let m = match read(dir, fingerprint) {
        Ok((m, _)) => m,
        Err(o) => return o,
    };
    let base = if merging {
        if !m.layers.iter().any(|&l| l < version) {
            return Outcome::Done;
        }
        Base::Merging(version)
    } else {
        if m.next != version {
            return Outcome::Conflict;
        }
        Base::At(version)
    };
    match Pending::write(dir, |w| w.write_all(b)) {
        Ok(p) => publish(dir, fingerprint, p, base),
        Err(e) => Outcome::Failed(e),
    }
}

/// A layer's file written beside a store, flushed to the disk, under a
/// name no other's has and no layer's (`.pending-P-N.fxm`, `P` this
/// process's number), not yet a layer; removed if it never becomes one.
struct Pending {
    path: String,
}

static PENDING: AtomicU64 = AtomicU64::new(0);

impl Pending {
    fn write(dir: &str, write: impl FnOnce(&mut dyn io::Write) -> io::Result<()>) -> io::Result<Pending> {
        let n = PENDING.fetch_add(1, Ordering::Relaxed);
        let p = Pending { path: path(dir, &format!(".pending-{}-{n}.fxm", fixpt_memmgmt::pid())) };
        crate::world::replace_file_with(&p.path, crate::world::Flush::Durable, write)?;
        Ok(p)
    }
}

impl Drop for Pending {
    fn drop(&mut self) {
        // Gone already if it was made a layer.
        let _ = std::fs::remove_file(&self.path);
    }
}

/// Layer `pending` published on the store in `dir` against `base`, `LOCK`
/// held throughout: the manifest read, `base` checked, the layer named for
/// the next number, the count found from the layers, the manifest replaced,
/// every layer it does not name removed.
fn publish(dir: &str, fingerprint: u64, pending: Pending, base: Base) -> Outcome {
    let lock = match std::fs::File::options().create(true).truncate(false).write(true).open(path(dir, LOCK)) {
        Ok(f) => f,
        Err(e) => return Outcome::Failed(e),
    };
    if let Err(e) = lock.lock() {
        return Outcome::Failed(e);
    }
    let m = match manifest(dir, fingerprint) {
        Ok(Ok(m)) => m,
        Ok(Err(at)) => return Outcome::Bad(at),
        Err(e) => return Outcome::Failed(e),
    };
    let kept: Vec<u64> = match base {
        Base::Current => m.layers.clone(),
        Base::At(v) if m.next != v => return Outcome::Conflict,
        Base::At(_) => m.layers.clone(),
        Base::Merging(v) if !m.layers.iter().any(|&l| l < v) => return Outcome::Done,
        Base::Merging(v) => m.layers.iter().copied().filter(|&l| l >= v).collect(),
    };
    let n = m.next;
    let name = layer_name(n);
    if let Err(e) = std::fs::rename(&pending.path, path(dir, &name)) {
        return Outcome::Failed(e);
    }
    let count = match count_after(dir, fingerprint, &m, &kept, n, base) {
        Ok(Ok(c)) => c,
        Ok(Err(o)) => return o,
        Err(why) => return Outcome::Failed(io::Error::new(io::ErrorKind::InvalidData, why)),
    };
    let mut layers = kept;
    match base {
        Base::Merging(_) => layers.push(n),
        _ => layers.insert(0, n),
    }
    let published = Manifest { count, next: n + 1, layers };
    if let Err(e) = crate::world::replace_file(&path(dir, MANIFEST), &published.bytes(fingerprint), crate::world::Flush::Durable) {
        return Outcome::Failed(e);
    }
    // Every layer the manifest does not name, and any a writer stopped
    // before naming: removed where it can be; one left only takes room.
    if let Ok(names) = std::fs::read_dir(dir) {
        for e in names.flatten() {
            let f = e.file_name().to_string_lossy().into_owned();
            let named = published.layers.iter().any(|&l| layer_name(l) == f);
            if f.starts_with("layer-") && f.ends_with(".fxm") && !named {
                let _ = std::fs::remove_file(e.path());
            }
        }
    }
    drop(lock);
    Outcome::Done
}

/// How many keys the store has once layer `n` is published against `base`
/// with layers `kept` (of manifest `m`): added, `m`'s count, each of its
/// keys counted if it is no removal, less if the layers had it; merged,
/// each key a walk of them all gives. `Err` if a layer is malformed.
fn count_after(dir: &str, fingerprint: u64, m: &Manifest, kept: &[u64], n: u64, base: Base) -> Result<Result<u64, Outcome>, String> {
    let mut files = Vec::new();
    for &l in kept.iter().chain([&n]) {
        match crate::world::map_regular_file(&path(dir, &layer_name(l))) {
            Ok(f) => {
                if let Err(at) = crate::mapfile::check_head(&f, fingerprint) {
                    return Ok(Err(Outcome::Bad(at)));
                }
                files.push(f);
            }
            Err(e) => return Ok(Err(Outcome::Failed(e))),
        }
    }
    let new = files.pop().expect("the layer published");
    let ls: Vec<&[u8]> = files.iter().map(|f| &f[..]).collect();
    if let Base::Merging(_) = base {
        let all: Vec<&[u8]> = ls.iter().copied().chain([&new[..]]).collect();
        let mut count = 0;
        for (i, b) in all.iter().enumerate() {
            for at in crate::mapfile::entry_offsets(b)? {
                count += u64::from(crate::mapfile::live_in(&all, i, at)?);
            }
        }
        return Ok(Ok(count));
    }
    let mut count = m.count as i64;
    for at in crate::mapfile::entry_offsets(&new)? {
        let (kl, vl) = crate::mapfile::entry_lengths(&new, at).expect("checked");
        let was = crate::mapfile::find_among(ls.iter().copied(), &new[at + 8..at + 8 + kl])?.is_some();
        count += i64::from(vl > 0) - i64::from(was);
    }
    Ok(Ok(count.max(0) as u64))
}
