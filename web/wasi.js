// WASI preview 1, as much as the fixpt toolchain asks of it, for a page or
// a worker (`docs/web.md`): the standard output and error handed to
// callbacks, the clock, random bytes, arguments and environment, and a file
// system in memory (`MemFS`) that the page fills before the module runs
// (the FX-26 front end's cached image) and reads after (one the module
// made). No sockets, no other process, and no waiting: `poll_oneoff`
// answers at once.
//
// The same module runs under Node (`web/build.mjs`), which is how a build
// makes the image a page then downloads.

const E = { SUCCESS: 0, ACCES: 2, BADF: 8, EXIST: 20, INVAL: 28, ISDIR: 31, NOENT: 44, NOSYS: 52, NOTDIR: 54, NOTEMPTY: 55, NOTSUP: 58, SPIPE: 70 };
const FT = { UNKNOWN: 0, CHAR: 2, DIR: 3, FILE: 4 };
const OFLAGS = { CREAT: 1, DIRECTORY: 2, EXCL: 4, TRUNC: 8 };
const FDFLAGS_APPEND = 1;

export class ExitError extends Error {
  constructor(code) { super(`exit ${code}`); this.code = code; }
}

let nextIno = 1n;

/** A directory or a file, in memory. */
class Node {
  constructor(kind) {
    this.kind = kind;
    this.ino = nextIno++;
    this.mtime = BigInt(Date.now()) * 1000000n;
    if (kind === FT.DIR) this.entries = new Map();
    else { this.data = new Uint8Array(0); this.size = 0; }
  }
  bytes() { return this.data.subarray(0, this.size); }
  setBytes(b) { this.data = b; this.size = b.length; this.mtime = BigInt(Date.now()) * 1000000n; }
  ensure(n) {
    if (n <= this.data.length) return;
    const d = new Uint8Array(Math.max(n, this.data.length * 2, 4096));
    d.set(this.data.subarray(0, this.size));
    this.data = d;
  }
}

/** A file system in memory: paths are absolute, `/`-separated. */
export class MemFS {
  /** `missing(path, fs)`, if given, is asked for an absolute path not
   * found, and says (true) that it has since written it: files fetched
   * only when they are wanted. */
  constructor(missing = null) { this.root = new Node(FT.DIR); this.missing = missing; }

  /** The node at `path` from `dir` (the root if `path` is absolute). */
  lookup(path, dir = this.root) {
    const r = this.walk(path, dir);
    if (r.err === E.NOENT && this.missing && (dir === this.root || path.startsWith('/'))) {
      const abs = `/${path.split('/').filter((p) => p !== '' && p !== '.').join('/')}`;
      if (this.missing(abs, this)) return this.walk(path, dir);
    }
    return r;
  }

  walk(path, dir) {
    let node = path.startsWith('/') ? this.root : dir;
    const stack = [];
    for (const part of path.split('/')) {
      if (part === '' || part === '.') continue;
      if (part === '..') { node = stack.pop() ?? this.root; continue; }
      if (node.kind !== FT.DIR) return { err: E.NOTDIR };
      const next = node.entries.get(part);
      if (!next) return { err: E.NOENT };
      stack.push(node);
      node = next;
    }
    return { node };
  }

  /** The directory `path` is in, and its last name. */
  parent(path, dir = this.root) {
    const parts = path.split('/').filter((p) => p !== '' && p !== '.');
    const name = parts.pop();
    if (name === undefined || name === '..') return { err: E.INVAL };
    const { node, err } = this.lookup((path.startsWith('/') ? '/' : '') + parts.join('/'), dir);
    if (err) return { err };
    if (node.kind !== FT.DIR) return { err: E.NOTDIR };
    return { node, name };
  }

  mkdirp(path) {
    let node = this.root;
    for (const part of path.split('/').filter(Boolean)) {
      let next = node.entries.get(part);
      if (!next) { next = new Node(FT.DIR); node.entries.set(part, next); }
      node = next;
    }
    return node;
  }

  /** A file at `path`, its contents `bytes` (a Uint8Array); directories made as needed. */
  writeFile(path, bytes) {
    const parts = path.split('/').filter(Boolean);
    const name = parts.pop();
    const dir = this.mkdirp(parts.join('/'));
    const f = new Node(FT.FILE);
    f.setBytes(bytes instanceof Uint8Array ? bytes : new TextEncoder().encode(String(bytes)));
    dir.entries.set(name, f);
  }

  readFile(path) {
    const { node } = this.lookup(path);
    return node && node.kind === FT.FILE ? node.bytes() : null;
  }

  /** Every file under `path`, as [path, bytes] pairs. */
  files(path = '/') {
    const out = [];
    const walk = (node, at) => {
      if (node.kind === FT.FILE) { out.push([at, node.bytes()]); return; }
      for (const [n, c] of node.entries) walk(c, `${at.replace(/\/$/, '')}/${n}`);
    };
    const { node } = this.lookup(path);
    if (node) walk(node, path);
    return out;
  }
}

/**
 * The imports for `wasi_snapshot_preview1`. `opts`: `args` (strings),
 * `env` (an object), `fs` (a MemFS, preopened as `/`), `stdout(bytes)` and
 * `stderr(bytes)` (Uint8Arrays, copies).
 */
export class WASI {
  constructor({ args = ['fixpt'], env = {}, fs = new MemFS(), stdout = () => {}, stderr = () => {} } = {}) {
    this.args = args;
    this.env = Object.entries(env).map(([k, v]) => `${k}=${v}`);
    this.fs = fs;
    this.out = { 1: stdout, 2: stderr };
    // 0-2 the standard streams; 3 the preopened root.
    this.fds = new Map([[0, { std: true }], [1, { std: true }], [2, { std: true }], [3, { node: fs.root, pos: 0, preopen: '/' }]]);
    this.nextFd = 4;
    this.memory = null;
    this.imports = this.makeImports();
  }

  /** The module's memory, once it is instantiated. */
  setMemory(memory) { this.memory = memory; }

  view() { return new DataView(this.memory.buffer); }
  u8() { return new Uint8Array(this.memory.buffer); }
  str(ptr, len) { return new TextDecoder().decode(this.u8().subarray(ptr, ptr + len)); }

  /** Each iovec's bytes, as subarrays of the memory. */
  iovs(ptr, n) {
    const v = this.view();
    const out = [];
    for (let i = 0; i < n; i++) out.push(this.u8().subarray(v.getUint32(ptr + 8 * i, true), v.getUint32(ptr + 8 * i, true) + v.getUint32(ptr + 8 * i + 4, true)));
    return out;
  }

  writeStrings(list, ptrs, buf) {
    const v = this.view();
    const enc = new TextEncoder();
    for (const s of list) {
      v.setUint32(ptrs, buf, true);
      ptrs += 4;
      const b = enc.encode(s + '\0');
      this.u8().set(b, buf);
      buf += b.length;
    }
    return E.SUCCESS;
  }

  sizes(list, countPtr, sizePtr) {
    const v = this.view();
    v.setUint32(countPtr, list.length, true);
    v.setUint32(sizePtr, list.reduce((n, s) => n + new TextEncoder().encode(s).length + 1, 0), true);
    return E.SUCCESS;
  }

  filestat(ptr, node) {
    const v = this.view();
    v.setBigUint64(ptr, 0n, true);
    v.setBigUint64(ptr + 8, node.ino, true);
    v.setUint8(ptr + 16, node.kind);
    v.setBigUint64(ptr + 24, 1n, true);
    v.setBigUint64(ptr + 32, BigInt(node.kind === FT.FILE ? node.size : 4096), true);
    v.setBigUint64(ptr + 40, node.mtime, true);
    v.setBigUint64(ptr + 48, node.mtime, true);
    v.setBigUint64(ptr + 56, node.mtime, true);
    return E.SUCCESS;
  }

  dirOf(fd) {
    const f = this.fds.get(fd);
    if (!f || !f.node) return { err: E.BADF };
    if (f.node.kind !== FT.DIR) return { err: E.NOTDIR };
    return { node: f.node };
  }

  makeImports() {
    const w = this;
    const all = {
      args_sizes_get: (c, s) => w.sizes(w.args, c, s),
      args_get: (p, b) => w.writeStrings(w.args, p, b),
      environ_sizes_get: (c, s) => w.sizes(w.env, c, s),
      environ_get: (p, b) => w.writeStrings(w.env, p, b),
      clock_res_get: (id, ptr) => { w.view().setBigUint64(ptr, 1000n, true); return E.SUCCESS; },
      clock_time_get: (id, _precision, ptr) => {
        const ns = id === 0 ? BigInt(Date.now()) * 1000000n : BigInt(Math.round(performance.now() * 1e6));
        w.view().setBigUint64(ptr, ns, true);
        return E.SUCCESS;
      },
      random_get: (ptr, len) => {
        for (let i = 0; i < len; i += 65536) crypto.getRandomValues(w.u8().subarray(ptr + i, ptr + Math.min(len, i + 65536)));
        return E.SUCCESS;
      },
      proc_exit: (code) => { throw new ExitError(code); },
      sched_yield: () => E.SUCCESS,
      poll_oneoff: (inPtr, outPtr, n, countPtr) => {
        // Every subscription answered at once: nothing here waits.
        const v = w.view();
        for (let i = 0; i < n; i++) {
          const s = inPtr + 48 * i, e = outPtr + 32 * i;
          v.setBigUint64(e, v.getBigUint64(s, true), true);
          v.setUint16(e + 8, 0, true);
          v.setUint8(e + 10, v.getUint8(s + 8));
          for (let k = 11; k < 32; k++) v.setUint8(e + k, 0);
        }
        v.setUint32(countPtr, n, true);
        return E.SUCCESS;
      },
      fd_write: (fd, iovs, n, nwritten) => {
        const f = w.fds.get(fd);
        if (!f) return E.BADF;
        let total = 0;
        for (const b of w.iovs(iovs, n)) {
          if (f.std) { if (w.out[fd]) w.out[fd](b.slice()); }
          else {
            if (f.node.kind !== FT.FILE) return E.ISDIR;
            if (f.append) f.pos = f.node.size;
            f.node.ensure(f.pos + b.length);
            f.node.data.set(b, f.pos);
            f.pos += b.length;
            f.node.size = Math.max(f.node.size, f.pos);
            f.node.mtime = BigInt(Date.now()) * 1000000n;
          }
          total += b.length;
        }
        w.view().setUint32(nwritten, total, true);
        return E.SUCCESS;
      },
      fd_read: (fd, iovs, n, nread) => {
        const f = w.fds.get(fd);
        if (!f) return E.BADF;
        let total = 0;
        if (!f.std) {
          if (f.node.kind !== FT.FILE) return E.ISDIR;
          for (const b of w.iovs(iovs, n)) {
            const k = Math.max(0, Math.min(b.length, f.node.size - f.pos));
            b.set(f.node.data.subarray(f.pos, f.pos + k));
            f.pos += k;
            total += k;
            if (k < b.length) break;
          }
        }
        w.view().setUint32(nread, total, true);
        return E.SUCCESS;
      },
      fd_pread: (fd, iovs, n, offset, nread) => {
        const f = w.fds.get(fd);
        if (!f || f.std) return E.BADF;
        const pos = f.pos;
        f.pos = Number(offset);
        const r = all.fd_read(fd, iovs, n, nread);
        f.pos = pos;
        return r;
      },
      fd_seek: (fd, offset, whence, newPtr) => {
        const f = w.fds.get(fd);
        if (!f) return E.BADF;
        if (f.std) return E.SPIPE;
        const base = whence === 0 ? 0 : whence === 1 ? f.pos : f.node.size ?? 0;
        const pos = base + Number(offset);
        if (pos < 0) return E.INVAL;
        f.pos = pos;
        w.view().setBigUint64(newPtr, BigInt(pos), true);
        return E.SUCCESS;
      },
      fd_tell: (fd, ptr) => {
        const f = w.fds.get(fd);
        if (!f || f.std) return E.BADF;
        w.view().setBigUint64(ptr, BigInt(f.pos), true);
        return E.SUCCESS;
      },
      fd_close: (fd) => (w.fds.delete(fd) ? E.SUCCESS : E.BADF),
      fd_sync: () => E.SUCCESS,
      fd_datasync: () => E.SUCCESS,
      fd_advise: () => E.SUCCESS,
      fd_allocate: () => E.SUCCESS,
      fd_fdstat_get: (fd, ptr) => {
        const f = w.fds.get(fd);
        if (!f) return E.BADF;
        const v = w.view();
        v.setUint8(ptr, f.std ? FT.CHAR : f.node.kind);
        v.setUint16(ptr + 2, f.append ? FDFLAGS_APPEND : 0, true);
        v.setBigUint64(ptr + 8, 0xffffffffffffffffn, true);
        v.setBigUint64(ptr + 16, 0xffffffffffffffffn, true);
        return E.SUCCESS;
      },
      fd_fdstat_set_flags: () => E.SUCCESS,
      fd_filestat_get: (fd, ptr) => {
        const f = w.fds.get(fd);
        if (!f) return E.BADF;
        if (f.std) { const v = w.view(); for (let i = 0; i < 64; i += 8) v.setBigUint64(ptr + i, 0n, true); v.setUint8(ptr + 16, FT.CHAR); return E.SUCCESS; }
        return w.filestat(ptr, f.node);
      },
      fd_filestat_set_size: (fd, size) => {
        const f = w.fds.get(fd);
        if (!f || f.std || f.node.kind !== FT.FILE) return E.BADF;
        f.node.ensure(Number(size));
        if (Number(size) < f.node.size) f.node.data.fill(0, Number(size), f.node.size);
        f.node.size = Number(size);
        return E.SUCCESS;
      },
      fd_filestat_set_times: () => E.SUCCESS,
      fd_prestat_get: (fd, ptr) => {
        const f = w.fds.get(fd);
        if (!f || !f.preopen) return E.BADF;
        const v = w.view();
        v.setUint8(ptr, 0);
        v.setUint32(ptr + 4, new TextEncoder().encode(f.preopen).length, true);
        return E.SUCCESS;
      },
      fd_prestat_dir_name: (fd, ptr, len) => {
        const f = w.fds.get(fd);
        if (!f || !f.preopen) return E.BADF;
        w.u8().set(new TextEncoder().encode(f.preopen).subarray(0, len), ptr);
        return E.SUCCESS;
      },
      fd_readdir: (fd, buf, len, cookie, usedPtr) => {
        const { node, err } = w.dirOf(fd);
        if (err) return err;
        const names = ['.', '..', ...node.entries.keys()];
        const v = w.view();
        let used = 0;
        for (let i = Number(cookie); i < names.length && used < len; i++) {
          const name = new TextEncoder().encode(names[i]);
          const child = i < 2 ? node : node.entries.get(names[i]);
          const head = new Uint8Array(24);
          const hv = new DataView(head.buffer);
          hv.setBigUint64(0, BigInt(i + 1), true);
          hv.setBigUint64(8, child.ino, true);
          hv.setUint32(16, name.length, true);
          hv.setUint8(20, child.kind);
          const entry = new Uint8Array(24 + name.length);
          entry.set(head);
          entry.set(name, 24);
          const k = Math.min(entry.length, len - used);
          w.u8().set(entry.subarray(0, k), buf + used);
          used += k;
        }
        v.setUint32(usedPtr, used, true);
        return E.SUCCESS;
      },
      fd_renumber: () => E.NOTSUP,
      path_open: (dirfd, _lookup, pathPtr, pathLen, oflags, _rb, _ri, fdflags, fdPtr) => {
        const { node: dir, err } = w.dirOf(dirfd);
        if (err) return err;
        const path = w.str(pathPtr, pathLen);
        let { node, err: e2 } = w.fs.lookup(path, dir);
        if (node && (oflags & OFLAGS.EXCL) && (oflags & OFLAGS.CREAT)) return E.EXIST;
        if (!node) {
          if (e2 !== E.NOENT || !(oflags & OFLAGS.CREAT)) return e2;
          const p = w.fs.parent(path, dir);
          if (p.err) return p.err;
          node = new Node(FT.FILE);
          p.node.entries.set(p.name, node);
        }
        if ((oflags & OFLAGS.DIRECTORY) && node.kind !== FT.DIR) return E.NOTDIR;
        if (oflags & OFLAGS.TRUNC) { if (node.kind === FT.DIR) return E.ISDIR; node.size = 0; }
        const fd = w.nextFd++;
        w.fds.set(fd, { node, pos: 0, append: (fdflags & FDFLAGS_APPEND) !== 0 });
        w.view().setUint32(fdPtr, fd, true);
        return E.SUCCESS;
      },
      path_filestat_get: (dirfd, _flags, pathPtr, pathLen, ptr) => {
        const { node: dir, err } = w.dirOf(dirfd);
        if (err) return err;
        const { node, err: e2 } = w.fs.lookup(w.str(pathPtr, pathLen), dir);
        return node ? w.filestat(ptr, node) : e2;
      },
      path_filestat_set_times: () => E.SUCCESS,
      path_create_directory: (dirfd, pathPtr, pathLen) => {
        const { node: dir, err } = w.dirOf(dirfd);
        if (err) return err;
        const path = w.str(pathPtr, pathLen);
        if (w.fs.lookup(path, dir).node) return E.EXIST;
        const p = w.fs.parent(path, dir);
        if (p.err) return p.err;
        p.node.entries.set(p.name, new Node(FT.DIR));
        return E.SUCCESS;
      },
      path_remove_directory: (dirfd, pathPtr, pathLen) => {
        const { node: dir, err } = w.dirOf(dirfd);
        if (err) return err;
        const path = w.str(pathPtr, pathLen);
        const p = w.fs.parent(path, dir);
        if (p.err) return p.err;
        const n = p.node.entries.get(p.name);
        if (!n) return E.NOENT;
        if (n.kind !== FT.DIR) return E.NOTDIR;
        if (n.entries.size) return E.NOTEMPTY;
        p.node.entries.delete(p.name);
        return E.SUCCESS;
      },
      path_unlink_file: (dirfd, pathPtr, pathLen) => {
        const { node: dir, err } = w.dirOf(dirfd);
        if (err) return err;
        const p = w.fs.parent(w.str(pathPtr, pathLen), dir);
        if (p.err) return p.err;
        const n = p.node.entries.get(p.name);
        if (!n) return E.NOENT;
        if (n.kind === FT.DIR) return E.ISDIR;
        p.node.entries.delete(p.name);
        return E.SUCCESS;
      },
      path_rename: (fromFd, fromPtr, fromLen, toFd, toPtr, toLen) => {
        const a = w.dirOf(fromFd), b = w.dirOf(toFd);
        if (a.err || b.err) return a.err || b.err;
        const from = w.fs.parent(w.str(fromPtr, fromLen), a.node);
        const to = w.fs.parent(w.str(toPtr, toLen), b.node);
        if (from.err || to.err) return from.err || to.err;
        const n = from.node.entries.get(from.name);
        if (!n) return E.NOENT;
        from.node.entries.delete(from.name);
        to.node.entries.set(to.name, n);
        return E.SUCCESS;
      },
      path_readlink: () => E.INVAL,
      path_symlink: () => E.NOTSUP,
      path_link: () => E.NOTSUP,
      sock_accept: () => E.NOTSUP,
      sock_recv: () => E.NOTSUP,
      sock_send: () => E.NOTSUP,
      sock_shutdown: () => E.NOTSUP,
    };
    // Every 32-bit argument unsigned: WebAssembly passes an i32, and the
    // module's memory passes 2 GiB, so a pointer may read as negative.
    for (const [name, f] of Object.entries(all)) {
      all[name] = (...args) => f(...args.map((a) => (typeof a === 'number' ? a >>> 0 : a)));
    }
    // `FIXPT_WASI_TRACE` in the environment given: each call but the
    // streams' told on the standard error, with what it answered.
    if (this.env.some((e) => e.startsWith('FIXPT_WASI_TRACE='))) {
      for (const [name, f] of Object.entries(all)) {
        if (/^(fd_write|fd_read|clock_time_get|random_get)$/.test(name)) continue;
        all[name] = (...args) => {
          const r = f(...args);
          const shown = name.startsWith('path_') ? `${args.join(', ')} [${w.str(args[2] ?? 0, args[3] ?? 0)}]` : args.join(', ');
          w.out[2]?.(new TextEncoder().encode(`wasi: ${name}(${shown}) = ${r}\n`));
          return r;
        };
      }
    }
    return { wasi_snapshot_preview1: all };
  }
}
