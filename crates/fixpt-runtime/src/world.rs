//! The world outside an FX-26 program, as its I/O primitives see it
//! (`TODO.md` §84): the standard streams, the command-line arguments, and
//! the status the program asked to exit with.
//!
//! A `World` is either the process's own (`fixpt run`, `fixpt eval`), whose
//! writes go straight to the standard output and error, or captured, whose
//! writes are kept for a test to read. The program cannot tell which: both
//! answer every primitive alike.

use std::io::Write as _;

/// The program's world: real, or captured for a test.
#[derive(Default)]
pub struct World {
    /// Whether writes are kept here rather than written to the process's
    /// streams.
    pub captured: bool,
    /// What a captured world's program wrote to its standard output.
    pub stdout: Vec<u8>,
    /// And to its standard error.
    pub stderr: Vec<u8>,
    /// A captured world's standard input, and how much of it is read; for
    /// the process's own, what has been read from it and not yet taken,
    /// so that reads by lines and by bytes take from one stream.
    pub stdin: Vec<u8>,
    pub stdin_at: usize,
    /// The program's command-line arguments, its own (not `fixpt`'s).
    pub args: Vec<String>,
    /// The status `exit` asked for, once it has: the run then stops, and
    /// whoever ran the program ends with it.
    pub exit: Option<i32>,
    /// The programs it started (`process-start`), by number.
    pub processes: Vec<Process>,
    /// What the processes' threads write a byte to when one has output or
    /// has ended (Heist's F6), so that a scheduler waiting for one can
    /// `poll` it with the standard input: made with the first process.
    wake: Option<(std::io::PipeReader, std::io::PipeWriter)>,
    /// Its sockets (`TODO.md` §337, 7).
    pub sockets: crate::sockets::Sockets,
}

/// Whether what a program last wrote to the standard output, by
/// `World::write` or `Runtime::emit`, left a line unended: so that a driver
/// starts a line of its own on a line of its own (`take_stdout_mid_line`).
/// Not what a program writes to its descriptor 1 itself (a syscall's
/// `write`), which nothing here sees.
static STDOUT_MID_LINE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// `bytes`, about to be written to the standard output, noted.
pub fn note_stdout(bytes: &[u8]) {
    if let Some(last) = bytes.last() {
        STDOUT_MID_LINE.store(*last != b'\n', std::sync::atomic::Ordering::Relaxed);
    }
}

/// Whether a program left the standard output in the middle of a line since
/// this was last asked; no longer, after.
pub fn take_stdout_mid_line() -> bool {
    STDOUT_MID_LINE.swap(false, std::sync::atomic::Ordering::Relaxed)
}

/// One of the standard streams a program writes.
#[derive(Clone, Copy)]
pub enum Stream {
    Stdout,
    Stderr,
}

impl World {
    /// A world whose writes are kept, for a test.
    pub fn captured() -> World {
        World { captured: true, ..World::default() }
    }

    /// `bytes` written whole to `stream`, and flushed, so that what the
    /// program writes to its two streams interleaves as it wrote them.
    pub fn write(&mut self, stream: Stream, bytes: &[u8]) -> std::io::Result<()> {
        match (self.captured, stream) {
            (true, Stream::Stdout) => {
                self.stdout.extend_from_slice(bytes);
                Ok(())
            }
            (true, Stream::Stderr) => {
                self.stderr.extend_from_slice(bytes);
                Ok(())
            }
            (false, Stream::Stdout) => {
                let mut out = std::io::stdout().lock();
                note_stdout(bytes);
                out.write_all(bytes)?;
                out.flush()
            }
            (false, Stream::Stderr) => {
                let mut err = std::io::stderr().lock();
                err.write_all(bytes)?;
                err.flush()
            }
        }
    }
}

/// What `read_line` found.
pub enum Line {
    Text(String),
    Eof,
}

impl World {
    /// The standard input's bytes not yet taken, read from it if there are
    /// none (waiting for one): none only at its end.
    fn buffered(&mut self) -> std::io::Result<&[u8]> {
        if self.stdin_at == self.stdin.len() && !self.captured {
            let mut buf = [0u8; 4096];
            let n = crate::tty::read(&mut buf)?;
            self.stdin.clear();
            self.stdin_at = 0;
            self.stdin.extend_from_slice(&buf[..n]);
        }
        Ok(&self.stdin[self.stdin_at..])
    }

    /// The next line of the standard input, its ending (`\n` or `\r\n`)
    /// left off; the last may have none. A line that is not UTF-8 is an
    /// error of kind `invalid-data`, and is read all the same.
    pub fn read_line(&mut self) -> std::io::Result<Line> {
        let mut bytes = Vec::new();
        loop {
            let rest = self.buffered()?;
            if rest.is_empty() {
                break;
            }
            let (n, done) = rest.iter().position(|b| *b == b'\n').map_or((rest.len(), false), |i| (i + 1, true));
            bytes.extend_from_slice(&rest[..n]);
            self.stdin_at += n;
            if done {
                break;
            }
        }
        if bytes.is_empty() {
            return Ok(Line::Eof);
        }
        if bytes.last() == Some(&b'\n') {
            bytes.pop();
            if bytes.last() == Some(&b'\r') {
                bytes.pop();
            }
        }
        String::from_utf8(bytes)
            .map(Line::Text)
            .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, format!("a line that is not UTF-8, from byte {}", e.utf8_error().valid_up_to())))
    }

    /// The next byte of the standard input, waiting for one; none at its
    /// end.
    pub fn read_byte(&mut self) -> std::io::Result<Option<u8>> {
        let b = self.buffered()?.first().copied();
        self.stdin_at += b.is_some() as usize;
        Ok(b)
    }

    /// At most `n` bytes of the standard input, at least one, waiting for
    /// one, then as many as have come; none at its end.
    pub fn read_bytes(&mut self, n: usize) -> std::io::Result<Vec<u8>> {
        let rest = self.buffered()?;
        let k = rest.len().min(n);
        let out = rest[..k].to_vec();
        self.stdin_at += k;
        Ok(out)
    }

    /// Whether a read of the standard input would not wait: a byte has
    /// come, or it is at its end. A captured one never waits.
    pub fn stdin_ready(&mut self) -> bool {
        self.captured || self.stdin_at < self.stdin.len() || crate::tty::ready(0)
    }

    /// Wait until a read of the standard input would not, or until the
    /// clock reaches `until` (`clock_ns`), if given; whether it would not.
    pub fn wait_stdin(&mut self, until: Option<i64>) -> bool {
        if self.stdin_ready() {
            return true;
        }
        let ms = until.map_or(-1, |t| ((t - clock_ns()).max(0) as u64).div_ceil(1_000_000).min(i32::MAX as u64) as i32);
        crate::tty::ready(ms)
    }

    /// The terminal the standard input is, put in raw mode (`tty::raw`):
    /// none if it is no terminal.
    pub fn terminal_raw(&mut self) -> Option<std::io::Result<()>> {
        (!self.captured && crate::tty::is_terminal()).then(crate::tty::raw)
    }

    /// The terminal's modes as before raw mode: none if it is no terminal.
    pub fn terminal_restore(&mut self) -> Option<std::io::Result<()>> {
        (!self.captured && crate::tty::is_terminal()).then(|| crate::tty::restore().map(|_| ()))
    }

    /// The terminal's rows and columns: none if it is no terminal.
    pub fn terminal_size(&mut self) -> Option<std::io::Result<(u16, u16)>> {
        (!self.captured && crate::tty::is_terminal()).then(crate::tty::size)
    }
}

/// An I/O error's kind, as FX-26's `io-error` names it (`check::IO_ERROR`):
/// the label of its `kind`, a sum of units.
pub fn error_kind(e: &std::io::Error) -> &'static str {
    use std::io::ErrorKind as K;
    match e.kind() {
        K::NotFound => "not-found",
        K::PermissionDenied => "permission-denied",
        K::AlreadyExists => "already-exists",
        K::NotADirectory => "not-a-directory",
        K::IsADirectory => "is-a-directory",
        K::BrokenPipe => "broken-pipe",
        K::InvalidData => "invalid-data",
        _ => "other",
    }
}

/// `path` opened to read, without waiting (`O_NONBLOCK`) where the system
/// has the flag; on WebAssembly (`docs/web.md`), whose files are the
/// host's, plainly.
fn open_without_waiting(path: &str) -> std::io::Result<std::fs::File> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        std::fs::OpenOptions::new().read(true).custom_flags(libc::O_NONBLOCK).open(path)
    }
    #[cfg(not(unix))]
    std::fs::File::open(path)
}

/// The file at `path`, read whole, if it is a regular file: anything else
/// (a FIFO, a device, a socket) could wait on another party for as long as
/// it likes, and `read-file`'s effect, `(io fs-read)`, does not wait
/// (`TODO.md` §225). Opened without waiting (`O_NONBLOCK`), and only then
/// asked what it is, so that nothing put in its place in between can make
/// the open wait.
pub fn read_regular_file(path: &str) -> std::io::Result<Vec<u8>> {
    use std::io::Read;
    let mut f = open_without_waiting(path)?;
    let meta = f.metadata()?;
    if meta.is_dir() {
        return Err(std::io::Error::new(std::io::ErrorKind::IsADirectory, "is a directory"));
    }
    if !meta.is_file() {
        return Err(std::io::Error::other("not a regular file, which could wait on another program"));
    }
    let mut bytes = Vec::with_capacity(meta.len() as usize);
    f.read_to_end(&mut bytes)?;
    Ok(bytes)
}

/// A regular file's bytes: mapped, or read where the system would not map
/// it.
pub enum FileBytes {
    Mapped(fixpt_memmgmt::Mapped),
    Read(Vec<u8>),
}

impl std::ops::Deref for FileBytes {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        match self {
            FileBytes::Mapped(m) => m,
            FileBytes::Read(v) => v,
        }
    }
}

/// The file at `path`, mapped, if it is a regular file, as
/// [`read_regular_file`] reads one (`mmap-file`, `TODO.md` §337, 2):
/// nothing read until touched. Read whole instead where the system will
/// not map it (a file system that cannot, `ENODEV`; no address space or
/// mappings left, `ENOMEM`): the same bytes, so a failure is only the
/// read's.
pub fn map_regular_file(path: &str) -> std::io::Result<FileBytes> {
    let f = open_without_waiting(path)?;
    let meta = f.metadata()?;
    if meta.is_dir() {
        return Err(std::io::Error::new(std::io::ErrorKind::IsADirectory, "is a directory"));
    }
    if !meta.is_file() {
        return Err(std::io::Error::other("not a regular file, which could wait on another program"));
    }
    let mut kept = f.try_clone()?;
    match fixpt_memmgmt::Mapped::from_file(f, false) {
        Ok(m) => Ok(FileBytes::Mapped(m)),
        Err(_) => {
            use std::io::Read;
            let mut bytes = Vec::with_capacity(meta.len() as usize);
            kept.read_to_end(&mut bytes)?;
            Ok(FileBytes::Read(bytes))
        }
    }
}

/// `bytes` written at the end of the file at `path`, made if there is none
/// (`append-file`, `TODO.md` §337, 6): one write, `O_APPEND`, so that
/// another appender's write is never interleaved inside it on a local
/// file system; not flushed to the disk (as `write-file-unflushed`).
pub fn append_file(path: &str, bytes: &[u8]) -> std::io::Result<()> {
    use std::io::Write as _;
    std::fs::OpenOptions::new().append(true).create(true).open(path)?.write_all(bytes)
}

/// The file at `from` renamed `to`, replacing what is there, atomically as
/// POSIX's `rename` is: a reader of `to` sees the old file or the new.
pub fn rename_file(from: &str, to: &str) -> std::io::Result<()> {
    std::fs::rename(from, to)
}

/// The file at `path` deleted: whether it was there (`gone` if not).
pub fn delete_file(path: &str) -> std::io::Result<bool> {
    match std::fs::remove_file(path) {
        Ok(()) => Ok(true),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(e),
    }
}

/// A directory made at `path`: whether it was made (`exists` if a
/// directory is there already; anything else there, a failure).
pub fn make_directory(path: &str) -> std::io::Result<bool> {
    match std::fs::create_dir(path) {
        Ok(()) => Ok(true),
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists && std::fs::metadata(path).is_ok_and(|m| m.is_dir()) => Ok(false),
        Err(e) => Err(e),
    }
}

/// The names in directory `path`, sorted by their bytes; one that is not
/// UTF-8 is an error of kind `invalid-data`, since FX-26's strings are.
pub fn list_dir(path: &str) -> std::io::Result<Vec<String>> {
    let mut names = Vec::new();
    for entry in std::fs::read_dir(path)? {
        let name = entry?.file_name();
        match name.into_string() {
            Ok(n) => names.push(n),
            Err(n) => {
                return Err(std::io::Error::new(std::io::ErrorKind::InvalidData, format!("a name that is not UTF-8: {n:?}")));
            }
        }
    }
    names.sort_by(|a, b| a.as_bytes().cmp(b.as_bytes()));
    Ok(names)
}

/// What `file-info` says of `path` (Heist's `FIXPT-CHANGES.md` F5): of the
/// path itself, a symbolic link not followed. Its kind (`file`,
/// `directory`, `symlink`, `other`), its size in bytes, when it was last
/// modified (seconds since the epoch), and its mode's permission bits.
pub struct FileInfo {
    pub kind: &'static str,
    pub size: i64,
    pub modified: i64,
    pub mode: i64,
}

pub fn file_info(path: &str) -> std::io::Result<FileInfo> {
    let m = std::fs::symlink_metadata(path)?;
    let t = m.file_type();
    let kind = if t.is_symlink() {
        "symlink"
    } else if t.is_dir() {
        "directory"
    } else if t.is_file() {
        "file"
    } else {
        "other"
    };
    #[cfg(unix)]
    let (modified, mode) = {
        use std::os::unix::fs::MetadataExt;
        (m.mtime(), (m.mode() & 0o7777) as i64)
    };
    // No modes on WebAssembly's files (`docs/web.md`); the time, if the
    // host says it.
    #[cfg(not(unix))]
    let (modified, mode) = (
        m.modified().ok().and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok()).map_or(0, |d| d.as_secs() as i64),
        if m.permissions().readonly() { 0o444 } else { 0o644 },
    );
    Ok(FileInfo { kind, size: m.len() as i64, modified, mode })
}

/// The target symbolic link `path` names, as it is written; one that is not
/// UTF-8 is an error of kind `invalid-data`.
pub fn read_symlink(path: &str) -> std::io::Result<String> {
    let target = std::fs::read_link(path)?;
    target
        .into_os_string()
        .into_string()
        .map_err(|t| std::io::Error::new(std::io::ErrorKind::InvalidData, format!("a target that is not UTF-8: {t:?}")))
}

/// Whether a file's new contents reach the disk before it is replaced
/// ([`replace_file`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Flush {
    /// Flushed first: after a crash the file holds the old contents or the
    /// new (`write-file`).
    Durable,
    /// Not: after a crash it may hold the old, the new, nothing, or be
    /// missing, as the system wrote back or did not (`write-file-unflushed`,
    /// Kayak's, 2026-11-18: caches each checked as it is read).
    Unflushed,
}

/// File `path` replaced by `bytes` whole, atomically: written to a file
/// beside it, flushed to the disk if `flush` says so, and renamed over it,
/// so that a reader sees the old contents or the new, never part of either.
pub fn replace_file(path: &str, bytes: &[u8], flush: Flush) -> std::io::Result<()> {
    replace_file_with(path, flush, |w| w.write_all(bytes))
}

/// The file at `path` replaced as [`replace_file`] replaces it, by what
/// `write` writes, buffered: so that a file larger than memory is written
/// without being held whole.
pub fn replace_file_with(path: &str, flush: Flush, write: impl FnOnce(&mut dyn std::io::Write) -> std::io::Result<()>) -> std::io::Result<()> {
    let target = std::path::Path::new(path);
    let name = target.file_name().ok_or_else(|| std::io::Error::new(std::io::ErrorKind::InvalidInput, format!("no file name in {path:?}")))?;
    let mut temp_name = std::ffi::OsString::from(".");
    temp_name.push(name);
    temp_name.push(format!(".fixpt-{}.tmp", fixpt_memmgmt::pid()));
    let temp = target.with_file_name(temp_name);
    let written = (|| {
        let mut w = std::io::BufWriter::new(std::fs::File::create(&temp)?);
        write(&mut w)?;
        let f = w.into_inner().map_err(|e| e.into_error())?;
        match flush {
            Flush::Durable => f.sync_all(),
            Flush::Unflushed => Ok(()),
        }
    })();
    match written.and_then(|()| std::fs::rename(&temp, target)) {
        Ok(()) => Ok(()),
        Err(e) => {
            let _ = std::fs::remove_file(&temp);
            Err(e)
        }
    }
}

/// Nanoseconds since the first time this was asked, by the monotonic
/// clock: what FX-26's `clock` gives, so its zero is near the run's start.
pub fn clock_ns() -> i64 {
    static START: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new();
    let start = *START.get_or_init(std::time::Instant::now);
    i64::try_from(start.elapsed().as_nanos()).unwrap_or(i64::MAX)
}

/// Sleep until `clock_ns` reaches `t`; at once if it has.
pub fn sleep_until(t: i64) {
    let now = clock_ns();
    if t > now {
        std::thread::sleep(std::time::Duration::from_nanos((t - now) as u64));
    }
}

/// A program started beside this one (Heist's, `FIXPT-CHANGES.md` F4): its
/// standard output and error, one pipe, read by a thread of its own into
/// `output`, so that asking never waits; and its input.
pub struct Process {
    child: std::process::Child,
    input: Option<std::process::ChildStdin>,
    output: std::sync::Arc<std::sync::Mutex<Output>>,
    status: Option<std::process::ExitStatus>,
    /// Whether the program has seen it end (`process-status` said so, or
    /// `process-exit` returned): its end is then no news (F6).
    seen_end: bool,
}

/// What a process's reader has read and not yet been taken, and whether
/// the pipe has ended.
#[derive(Default)]
struct Output {
    bytes: Vec<u8>,
    ended: bool,
}

/// How a process is.
pub enum ProcessStatus {
    Running,
    Exited(i32),
    Signalled(i32),
    Unknown,
}

impl World {
    /// Program `argv[0]` started with arguments `argv[1..]`, in directory
    /// `dir` (the working directory if empty), in a session of its own
    /// (`tty::new_session`): no terminal of its own, so that it never takes
    /// this program's, and a group a signal reaches what it starts through.
    /// Its number.
    pub fn process_start(&mut self, argv: &[String], dir: &str) -> std::io::Result<i64> {
        let Some((program, args)) = argv.split_first() else {
            return Err(std::io::Error::new(std::io::ErrorKind::InvalidInput, "no program named"));
        };
        if self.wake.is_none() {
            use std::os::fd::AsRawFd as _;
            let (r, w) = std::io::pipe()?;
            // Neither end waits: a full pipe already says there is news.
            crate::tty::set_nonblocking(r.as_raw_fd());
            crate::tty::set_nonblocking(w.as_raw_fd());
            self.wake = Some((r, w));
        }
        let wake = self.wake.as_ref().expect("made").1.try_clone()?;
        let (reader, writer) = std::io::pipe()?;
        let mut command = std::process::Command::new(program);
        command.args(args).stdin(std::process::Stdio::piped()).stdout(writer.try_clone()?).stderr(writer);
        crate::tty::new_session(&mut command);
        if !dir.is_empty() {
            command.current_dir(dir);
        }
        let mut child = command.spawn()?;
        // The writer's copies went with `command`: the pipe ends when the
        // program's (and its children's) do.
        drop(command);
        let input = child.stdin.take();
        let output = std::sync::Arc::new(std::sync::Mutex::new(Output::default()));
        let out = output.clone();
        let poke = |w: &std::io::PipeWriter| {
            use std::io::Write as _;
            let _ = (&*w).write(&[1]);
        };
        let wake_out = wake.try_clone()?;
        std::thread::spawn(move || {
            use std::io::Read as _;
            let mut reader = reader;
            let mut buf = [0u8; 8192];
            loop {
                match reader.read(&mut buf) {
                    Ok(0) | Err(_) => break,
                    Ok(n) => out.lock().unwrap().bytes.extend_from_slice(&buf[..n]),
                }
                poke(&wake_out);
            }
            out.lock().unwrap().ended = true;
            poke(&wake_out);
        });
        // Its end, said too: it may end after its output does, or before
        // (a child of its own holding the pipe).
        let pid = child.id();
        std::thread::spawn(move || {
            crate::tty::wait_ended(pid);
            poke(&wake);
        });
        self.processes.push(Process { child, input, output, status: None, seen_end: false });
        Ok(self.processes.len() as i64 - 1)
    }

    fn process(&mut self, p: i64) -> Option<&mut Process> {
        usize::try_from(p).ok().and_then(|p| self.processes.get_mut(p))
    }

    /// What process `p` has written since last asked, as text: a character
    /// cut by the read waits for the rest, and bytes not UTF-8 are U+FFFD.
    pub fn process_output(&mut self, p: i64) -> String {
        let Some(proc) = self.process(p) else { return String::new() };
        let mut out = proc.output.lock().unwrap();
        let bytes = std::mem::take(&mut out.bytes);
        let keep = if out.ended { 0 } else { incomplete_tail(&bytes) };
        let (text, rest) = bytes.split_at(bytes.len() - keep);
        out.bytes = rest.to_vec();
        String::from_utf8_lossy(text).into_owned()
    }

    /// Whether process `p` runs: it has ended once it has exited and its
    /// output has all been read, so that a last `process_output` after
    /// gives the rest.
    pub fn process_status(&mut self, p: i64) -> ProcessStatus {
        let Some(proc) = self.process(p) else { return ProcessStatus::Unknown };
        if proc.status.is_none() {
            proc.status = proc.child.try_wait().ok().flatten();
        }
        match proc.status {
            Some(s) if proc.output.lock().unwrap().ended => {
                proc.seen_end = true;
                match (s.code(), exit_signal(&s)) {
                    (Some(c), _) => ProcessStatus::Exited(c),
                    (None, Some(sig)) => ProcessStatus::Signalled(sig),
                    (None, None) => ProcessStatus::Unknown,
                }
            }
            _ => ProcessStatus::Running,
        }
    }

    /// Whether process `p` has output to take, text `process_output` gives
    /// (not only part of a character); or is no process.
    pub fn process_output_ready(&mut self, p: i64) -> bool {
        let Some(proc) = self.process(p) else { return true };
        let out = proc.output.lock().unwrap();
        let n = out.bytes.len();
        n > 0 && (out.ended || n > incomplete_tail(&out.bytes))
    }

    /// Whether process `p` has ended, its output all read, as
    /// `process_status` says; or is no process.
    pub fn process_ended(&mut self, p: i64) -> bool {
        !matches!(self.process_status(p), ProcessStatus::Running)
    }

    /// The first process with news (F6): output to take, or an end the
    /// program has not seen (its output all taken); -1 if none has.
    pub fn process_news(&mut self) -> i64 {
        for p in 0..self.processes.len() as i64 {
            if self.process_output_ready(p) {
                return p;
            }
            let proc = &mut self.processes[p as usize];
            if !proc.seen_end {
                if proc.status.is_none() {
                    proc.status = proc.child.try_wait().ok().flatten();
                }
                if proc.status.is_some() && proc.output.lock().unwrap().ended {
                    return p;
                }
            }
        }
        -1
    }

    /// How process `p` ended, waiting until it has, no task running
    /// meanwhile (as `read-byte` waits), and until its reader has read all
    /// it wrote: so that what is left of its output is there to take,
    /// though it need not have been taken. Not at its exit alone: its
    /// reader may still be behind, and a `process-output` just after would
    /// miss the rest (found under load).
    pub fn process_exit(&mut self, p: i64) -> ProcessStatus {
        loop {
            let Some(proc) = self.process(p) else { return ProcessStatus::Unknown };
            if proc.status.is_none() {
                proc.status = proc.child.try_wait().ok().flatten();
            }
            match proc.status {
                Some(s) if proc.output.lock().unwrap().ended => {
                    proc.seen_end = true;
                    return match (s.code(), exit_signal(&s)) {
                        (Some(c), _) => ProcessStatus::Exited(c),
                        (None, Some(sig)) => ProcessStatus::Signalled(sig),
                        (None, None) => ProcessStatus::Unknown,
                    };
                }
                _ => self.wait_processes(None, false),
            }
        }
    }

    /// Waits until a process's thread says there is news (output, or an
    /// end), or the standard input is ready if `stdin`, or the clock
    /// reaches `until`; the news taken from the wake pipe.
    pub fn wait_processes(&mut self, until: Option<i64>, stdin: bool) {
        use std::os::fd::AsRawFd as _;
        if self.wake.is_none() {
            if stdin {
                self.wait_stdin(until);
            } else if let Some(t) = until {
                sleep_until(t);
            }
            return;
        }
        if stdin && self.stdin_ready() {
            return;
        }
        let r = &self.wake.as_ref().expect("made").0;
        let mut fds = vec![r.as_raw_fd()];
        if stdin {
            fds.push(0);
        }
        let ms = until.map_or(-1, |t| ((t - clock_ns()).max(0) as u64).div_ceil(1_000_000).min(i32::MAX as u64) as i32);
        crate::tty::ready_any(&fds, ms);
        // The news taken: the pipe emptied (it never waits).
        use std::io::Read as _;
        let mut buf = [0u8; 256];
        while matches!((&*r).read(&mut buf), Ok(n) if n > 0) {}
    }

    /// Waits until a process has news, or the standard input is ready if
    /// `stdin`, or a socket's read or accept may have completed if
    /// `sockets`, or the clock reaches `until`; the processes' news taken
    /// from the wake pipe, the sockets' completions settled.
    pub fn wait_any(&mut self, until: Option<i64>, stdin: bool, sockets: bool) {
        use std::os::fd::AsRawFd as _;
        if stdin && self.stdin_ready() {
            return;
        }
        let mut fds = Vec::new();
        if let Some((r, _)) = &self.wake {
            fds.push(r.as_raw_fd());
        }
        if stdin {
            fds.push(0);
        }
        if sockets {
            fds.extend(self.sockets.wait_fds().into_iter().map(|(fd, _)| fd));
        }
        if fds.is_empty() {
            if let Some(t) = until {
                sleep_until(t);
            }
            return;
        }
        let ms = until.map_or(-1, |t| ((t - clock_ns()).max(0) as u64).div_ceil(1_000_000).min(i32::MAX as u64) as i32);
        crate::tty::ready_any(&fds, ms);
        if let Some((r, _)) = &self.wake {
            use std::io::Read as _;
            let mut buf = [0u8; 256];
            while matches!((&*r).read(&mut buf), Ok(n) if n > 0) {}
        }
        if sockets {
            self.sockets.settle();
        }
    }

    /// `bytes` written to process `p`'s input.
    pub fn process_write(&mut self, p: i64, bytes: &[u8]) -> std::io::Result<()> {
        use std::io::Write as _;
        match self.process(p).and_then(|proc| proc.input.as_mut()) {
            Some(input) => input.write_all(bytes).and_then(|()| input.flush()),
            None => Err(std::io::Error::new(std::io::ErrorKind::BrokenPipe, "the process's input is closed")),
        }
    }

    /// Process `p`'s input closed: it reads its end.
    pub fn process_close_input(&mut self, p: i64) {
        if let Some(proc) = self.process(p) {
            proc.input = None;
        }
    }

    /// Signal `sig` sent to process `p`'s group, unless it has ended.
    pub fn process_signal(&mut self, p: i64, sig: i32) {
        if let Some(proc) = self.process(p)
            && proc.status.is_none()
        {
            crate::tty::signal_group(proc.child.id(), sig);
        }
    }
}

/// How many bytes at the end of `bytes` begin a UTF-8 character not yet
/// whole.
fn incomplete_tail(bytes: &[u8]) -> usize {
    for back in 1..=bytes.len().min(3) {
        let b = bytes[bytes.len() - back];
        if b & 0xC0 != 0x80 {
            let need = if b >= 0xF0 { 4 } else if b >= 0xE0 { 3 } else if b >= 0xC0 { 2 } else { 1 };
            return if need > back { back } else { 0 };
        }
    }
    0
}

/// The signal that ended a process, if one did; none on WebAssembly
/// (`docs/web.md`), which starts no process.
fn exit_signal(s: &std::process::ExitStatus) -> Option<i32> {
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt as _;
        s.signal()
    }
    #[cfg(not(unix))]
    {
        let _ = s;
        None
    }
}
