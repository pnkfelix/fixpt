// The fixpt module in a worker (`docs/web.md`), so that a long check or
// run never stops the page; `fixpt.js` talks to it. One session a worker.
//
// From the page: {type: 'start', base, machine} once, then {type: 'eval',
// id, text} for each entry. To the page: {type: 'progress', text},
// {type: 'ready', machine, ms} or {type: 'failed', text}; then, for each
// entry, {type: 'event', id, event} as it happens and {type: 'done', id,
// status}. {type: 'notes', id, text} likewise, its one event `notes`.

import { instantiate, MemFS, unbundle } from './fixpt-core.js';

let session = null;
let current = null;
const post = (m) => self.postMessage(m);

/**
 * Bytes from `url`, telling progress as they come. Where the server sends
 * `url` uncompressed (or does not say), from `gz`, its gzip copy, instead:
 * a server that compresses nothing sends 8 MB rather than 60. A copy the
 * browser has already decompressed (a server that marks `.gz` files
 * `Content-Encoding: gzip`) is used as it comes.
 */
async function fetchBytes(url, what, gz = null, head = null) {
  if (gz && typeof DecompressionStream === 'function') {
    head ??= await fetch(url, { method: 'HEAD' }).catch(() => null);
    if (!head?.headers.get('content-encoding')) {
      const z = await fetch(gz).catch(() => null);
      if (z?.ok) {
        const bytes = await readAll(z, what);
        return bytes[0] === 0x1f && bytes[1] === 0x8b ? new Uint8Array(await new Response(new Blob([bytes]).stream().pipeThrough(new DecompressionStream('gzip'))).arrayBuffer()) : bytes;
      }
    }
  }
  const r = await fetch(url);
  if (!r.ok) throw new Error(`${what}: ${r.status} ${r.statusText} (${url})`);
  return readAll(r, what);
}

async function readAll(r, what) {
  const total = Number(r.headers.get('content-length')) || 0;
  if (!r.body || !total) return new Uint8Array(await r.arrayBuffer());
  const chunks = [];
  let got = 0, told = 0;
  for (const reader = r.body.getReader(); ;) {
    const { done, value } = await reader.read();
    if (done) break;
    chunks.push(value);
    got += value.length;
    if (got - told > total / 10) { told = got; post({ type: 'progress', text: `${what}: ${Math.round((100 * got) / total)}%` }); }
  }
  const all = new Uint8Array(got);
  let at = 0;
  for (const c of chunks) { all.set(c, at); at += c.length; }
  return all;
}

/** The front end's image kept by an earlier visit. */
const db = () => new Promise((ok, no) => {
  const r = indexedDB.open('fixpt', 1);
  r.onupgradeneeded = () => r.result.createObjectStore('files');
  r.onsuccess = () => ok(r.result);
  r.onerror = () => no(r.error);
});
async function kept(path) {
  try {
    const d = await db();
    return await new Promise((ok) => { const r = d.transaction('files').objectStore('files').get(path); r.onsuccess = () => ok(r.result ?? null); r.onerror = () => ok(null); });
  } catch { return null; }
}
async function keep(path, bytes) {
  try {
    const d = await db();
    // The store holds images only: one of other sources is out of date.
    const store = d.transaction('files', 'readwrite').objectStore('files');
    store.clear();
    store.put(bytes, path);
  } catch { /* no storage: made again next time */ }
}

/**
 * Whether this browser runs WebAssembly's tail calls, which the code
 * `fx-cells-wasmjit` makes needs: a module of one `return_call`.
 */
function tailCalls() {
  return WebAssembly.validate(new Uint8Array([
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
    0x01, 0x04, 0x01, 0x60, 0x00, 0x00, // type: () -> ()
    0x03, 0x02, 0x01, 0x00, // one function, of it
    0x0a, 0x06, 0x01, 0x04, 0x00, 0x12, 0x00, 0x0b, // return_call 0
  ]));
}

// The page's Stop (`docs/web.md`, "Stopping a form"): an Int32Array over a
// SharedArrayBuffer the page shares, its first element set to ask that the
// program running stop. None where the page is not cross-origin isolated.
let stop = null;

async function start({ base, machine, steps, stopFlag }) {
  stop = stopFlag ?? null;
  const t0 = performance.now();
  // None asked for: the compiled machine where the browser can run its
  // code, else the same machine interpreted.
  machine ||= tailCalls() ? 'fx-cells-wasmjit' : 'fx-cells-rsinterp';
  const manifest = await (await fetch(new URL('manifest.json', base))).json();
  post({ type: 'progress', text: 'loading the toolchain' });
  // Compiled as it comes where the server compresses it (a HEAD says);
  // else from its gzip copy, whole.
  const wasmUrl = new URL(manifest.wasm, base);
  const gz = manifest.wasmGz && typeof DecompressionStream === 'function' ? new URL(manifest.wasmGz, base) : null;
  const head = gz && await fetch(wasmUrl, { method: 'HEAD' }).catch(() => null);
  const wasm = WebAssembly.compileStreaming && (!gz || head?.headers.get('content-encoding'))
    ? await WebAssembly.compileStreaming(fetch(wasmUrl)).catch(async () => WebAssembly.compile(await fetchBytes(wasmUrl, 'the toolchain')))
    : await WebAssembly.compile(await fetchBytes(wasmUrl, 'the toolchain', gz, head));
  // The front end's sources, which the module does not carry, fetched
  // where it wants one: to make the image (below), or where a program
  // loads a module of the front end's (`load-module "fx26:…"`). Then a
  // synchronous request, as the module cannot wait: a worker may make one.
  let sources = false;
  const loadSources = (fs) => {
    if (sources || !manifest.sources) return false;
    sources = true;
    const r = new XMLHttpRequest();
    r.open('GET', new URL(manifest.sources.url, base), false);
    r.responseType = 'arraybuffer';
    try { r.send(); } catch { return false; }
    if (r.status !== 200) return false;
    unbundle(new Uint8Array(r.response), fs);
    return true;
  };
  const fs = new MemFS((path, fs) => path.startsWith('/fixpt/sources/') && loadSources(fs));
  const lowered = machine === 'rs-scheme-vm';
  // The FX-26 front end's image, which every machine but the lowered one
  // runs: from the distribution, else from an earlier visit, else made
  // here (half a minute and more), and kept for the next.
  const missing = [];
  if (!lowered) {
    for (const img of manifest.images ?? []) {
      // An image's path names its sources' hash: one kept is current.
      let bytes = await kept(img.path);
      if (!bytes) {
        bytes = await fetchBytes(new URL(img.url, base), 'the front end', img.gz && new URL(img.gz, base)).catch(() => null);
        if (bytes) await keep(img.path, bytes);
      }
      if (bytes) fs.writeFile(img.path, bytes);
      else missing.push(img.path);
    }
    if (missing.length) {
      // Its sources, which the module does not carry, to make it from.
      if (manifest.sources && !sources) {
        sources = true;
        unbundle(await fetchBytes(new URL(manifest.sources.url, base), "the front end's sources", manifest.sources.gz && new URL(manifest.sources.gz, base)), fs);
      }
      post({ type: 'progress', text: 'checking and compiling the front end written in FX-26 (once: half a minute or more)' });
    }
  }
  session = await instantiate(wasm, {
    fs,
    env: steps ? { FIXPT_STEP_LIMIT: steps } : {},
    interrupted: () => (stop ? Atomics.load(stop, 0) : 0),
    onEvent: (event) => (current !== null ? post({ type: 'event', id: current, event }) : event.kind === 'note' || post({ type: 'progress', text: event.text })),
  });
  if (session.start(machine) !== 0) throw new Error('the session did not start');
  for (const p of missing) {
    const made = fs.readFile(p);
    if (made) await keep(p, made.slice());
  }
  post({ type: 'ready', machine, ms: performance.now() - t0 });
}

self.onmessage = async ({ data }) => {
  if (data.type === 'start') {
    try { await start(data); } catch (e) { post({ type: 'failed', text: String(e.message ?? e) }); }
  } else if (data.type === 'notes') {
    current = data.id;
    const status = session ? session.notes(data.text) : -1;
    current = null;
    post({ type: 'done', id: data.id, status });
  } else if (data.type === 'eval') {
    current = data.id;
    if (stop) Atomics.store(stop, 0, 0);
    const status = session ? session.eval(data.text) : -1;
    current = null;
    post({ type: 'done', id: data.id, status });
  }
};
