//! A mapping's store (the user's, 2026-12-07: for language servers' and
//! incremental compilers' caches): a directory of mapping files
//! (`mapfile.rs`), its layers, read as one mapping, newest first, a key
//! marked removed in a newer layer hidden in the older. Written only by
//! adding a layer, or merging all into one, and never in place:
//!
//! - `MANIFEST`, which layers, newest first: `FXS`, its version (1); the
//!   fingerprint of the shape of `(7 k v)`, as each layer's; how many keys
//!   the layers have; the number the next layer takes (each a `u64`); how
//!   many layers (a `u32`); then each one's number (a `u64`). Little-endian.
//! - `layer-N.fxm`, layer `N`: a mapping's file, never written again.
//!
//! A layer is written whole, then a manifest naming it replaces the old one
//! by a rename: a reader sees the store before or after, never between. A
//! merge writes one layer of every key the store has, then its manifest,
//! then removes every other layer: a reader that has a layer open keeps it
//! (a file removed while open is the reader's until it closes it); one that
//! read the old manifest and finds a layer gone reads the manifest again.
//! One writer at a time: two at once may lose a layer, never make a store
//! that is not one.

use crate::data::{self, PlanCache, Unwritable};
use crate::world::FileBytes;
use fixpt_heap::{Heap, Value};
use std::io;

const MAGIC: &[u8; 3] = b"FXS";
const VERSION: u8 = 1;
const HEADER: usize = 32;
pub const MANIFEST: &str = "MANIFEST";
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
    /// A key or value of `changes` that no file can hold.
    Unwritable(Unwritable),
    /// The offset of the field found wrong, in the manifest or in a layer's
    /// header.
    Bad(usize),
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

/// A layer added to the store in directory `dir`, of `changes` (a mapping)
/// and `removed` (a list of keys, marked removed, unless `changes` has
/// them), keys and values as `desc` describes them. Nothing written if
/// both are empty. `Err` for what the checkers rule out.
pub fn add(plans: &mut PlanCache, heap: &mut Heap, desc: Value, dir: &str, changes: Value, removed: Value) -> Result<Outcome, String> {
    let (plan, kn, vn) = crate::mapfile::plan_of(plans, heap, desc)?;
    let fingerprint = plan.fingerprint();
    let mut entries: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
    let mut keys = fixpt_hash::HashSet::default();
    for (k, v) in crate::mapfile::entries_of(heap, changes)? {
        let kb = match data::encode_part(heap, &plan, kn, k, false)? {
            Ok(b) => b,
            Err(why) => return Ok(Outcome::Unwritable(why)),
        };
        let vb = match data::encode_part(heap, &plan, vn, v, false)? {
            Ok(b) => b,
            Err(why) => return Ok(Outcome::Unwritable(why)),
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
    if entries.is_empty() {
        return Ok(Outcome::Done);
    }
    let (m, files) = match read(dir, fingerprint) {
        Ok(r) => r,
        Err(o) => return Ok(o),
    };
    let mut count = m.count as i64;
    for (kb, vb) in &entries {
        let was = crate::mapfile::find_among(files.iter().map(|f| &f[..]), kb)?.is_some();
        count += i64::from(!vb.is_empty()) - i64::from(was);
    }
    let slices: Vec<(&[u8], &[u8])> = entries.iter().map(|(k, v)| (&k[..], &v[..])).collect();
    let head = crate::mapfile::head(fingerprint, &slices)?;
    let n = m.next;
    let written = crate::world::replace_file_with(&path(dir, &layer_name(n)), crate::world::Flush::Durable, |w| {
        w.write_all(&head)?;
        crate::mapfile::write_entries(w, &slices)
    });
    if let Err(e) = written {
        return Ok(Outcome::Failed(e));
    }
    let mut layers = vec![n];
    layers.extend(&m.layers);
    let m = Manifest { count: count.max(0) as u64, next: n + 1, layers };
    Ok(publish(dir, &m, fingerprint))
}

/// Manifest `m` made the store's.
fn publish(dir: &str, m: &Manifest, fingerprint: u64) -> Outcome {
    match crate::world::replace_file(&path(dir, MANIFEST), &m.bytes(fingerprint), crate::world::Flush::Durable) {
        Ok(()) => Outcome::Done,
        Err(e) => Outcome::Failed(e),
    }
}

/// The store in directory `dir`'s layers merged into one: each key it has,
/// once, as a walk of it gives them; every other layer then removed.
/// Nothing done if it has none.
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
    let n = m.next;
    let name = layer_name(n);
    let written = crate::world::replace_file_with(&path(dir, &name), crate::world::Flush::Durable, |w| {
        w.write_all(&head)?;
        crate::mapfile::write_entries(w, &entries)
    });
    if let Err(e) = written {
        return Ok(Outcome::Failed(e));
    }
    let merged = Manifest { count: entries.len() as u64, next: n + 1, layers: vec![n] };
    drop(entries);
    let out = publish(dir, &merged, fingerprint);
    if matches!(out, Outcome::Done) {
        // Every other layer, and any a writer stopped before naming:
        // removed where it can be; one left only takes room.
        if let Ok(names) = std::fs::read_dir(dir) {
            for e in names.flatten() {
                let f = e.file_name().to_string_lossy().into_owned();
                if f.starts_with("layer-") && f.ends_with(".fxm") && f != name {
                    let _ = std::fs::remove_file(e.path());
                }
            }
        }
    }
    Ok(out)
}
