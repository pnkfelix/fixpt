#!/usr/bin/env node
// The web distribution (`docs/web.md`), from a build of `fixpt-web` for
// wasm32-wasip1:
//
//     node --stack-size=7000 web/build.mjs FIXPT_WEB.wasm OUT_DIR
//
// Runs the module here, under Node, to make the FX-26 front end's cached
// image (the check and compile a page would otherwise make at its first
// start, half a minute and more), and tests that a second instance reads
// it back. Then writes OUT_DIR: the module, the image, a manifest naming
// where the module looks for the image, and the page's scripts and demo.

import { readFile, writeFile, mkdir, copyFile } from 'node:fs/promises';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { gzipSync } from 'node:zlib';
import { instantiate, MemFS, CACHE_HOME } from './fixpt-core.js';

const here = dirname(fileURLToPath(import.meta.url));
const [wasmPath, outDir] = process.argv.slice(2);
if (!wasmPath || !outDir) {
  console.error('usage: node --stack-size=7000 web/build.mjs FIXPT_WEB.wasm OUT_DIR');
  process.exit(2);
}

const say = (m) => console.log(`web/build: ${m}`);
const bytes = await readFile(wasmPath);
const module = await WebAssembly.compile(bytes);

function collector() {
  const events = [];
  return { events, onEvent: (e) => events.push(e) };
}

// 1. The front end checked and compiled, and its image kept in the MemFS.
let t = performance.now();
const fs = new MemFS();
const first = collector();
const a = await instantiate(module, { fs, onEvent: first.onEvent });
if (a.start('fx-cells-rsinterp') !== 0) {
  console.error(first.events);
  throw new Error('the first start failed');
}
say(`front end checked and compiled in ${((performance.now() - t) / 1000).toFixed(1)} s, ${(a.memoryBytes() / 2 ** 20).toFixed(0)} MB of memory`);
const images = fs.files(CACHE_HOME).filter(([p]) => p.endsWith('-cellular.img'));
if (images.length !== 1) throw new Error(`expected one front-end image, found ${images.map(([p]) => p)}`);
const [imagePath, image] = images[0];

// 2. A second instance, given only the image, starts from it and runs.
t = performance.now();
const fs2 = new MemFS();
fs2.writeFile(imagePath, image);
const second = collector();
const b = await instantiate(module, { fs: fs2, onEvent: second.onEvent });
if (b.start('fx-cells-rsinterp') !== 0) throw new Error('the second start failed');
const started = performance.now() - t;
if (b.eval('(define sq (subr pure (int) int) (lambda (x) (* x x)))\n(sq 7)') !== 0) throw new Error('the smoke test failed');
const got = second.events.filter((e) => e.kind !== 'note').map((e) => `${e.kind}: ${e.text}`);
const want = ['checked: sq : (subr pure (int) int) ! pure', 'checked: : int ! (read (globals sq))', 'value: 49'];
if (JSON.stringify(got) !== JSON.stringify(want)) throw new Error(`smoke test: got ${JSON.stringify(got)}`);
if (fs2.files(CACHE_HOME).length !== 1) throw new Error('the second start made a cache of its own: the image was not read');
say(`second start from the image in ${(started / 1000).toFixed(2)} s; smoke test passed`);

// 3. The distribution.
await mkdir(outDir, { recursive: true });
await writeFile(join(outDir, 'fixpt.wasm'), bytes);
await writeFile(join(outDir, 'front-end.img'), image);
const manifest = {
  wasm: 'fixpt.wasm',
  wasmBytes: bytes.length,
  images: [{ url: 'front-end.img', path: imagePath, bytes: image.length }],
  machines: ['fx-cells-wasmjit', 'fx-cells-rsinterp', 'rs-scheme-vm', 'fx-ast-eval'],
  made: new Date().toISOString(),
};
await writeFile(join(outDir, 'manifest.json'), JSON.stringify(manifest, null, 2) + '\n');
for (const f of ['wasi.js', 'fixpt-core.js', 'fixpt-worker.js', 'fixpt.js', 'fx-repl.js', 'index.html']) {
  await copyFile(join(here, f), join(outDir, f)).catch((e) => say(`not copied: ${f} (${e.code})`));
}
say(`wrote ${outDir}: fixpt.wasm ${(bytes.length / 2 ** 20).toFixed(1)} MB (${(gzipSync(bytes).length / 2 ** 20).toFixed(1)} MB gzipped), front-end.img ${(image.length / 2 ** 20).toFixed(1)} MB (${(gzipSync(image).length / 2 ** 20).toFixed(1)} MB gzipped)`);
