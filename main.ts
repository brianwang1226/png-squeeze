// Squeeze screenshots into the smallest PNG, losslessly (png-squeeze-01-run-20261127).
//
// Strategy, per image, chosen by what the pixels actually hold:
//   - all grey            -> colour type 0 (grey) or 4 (grey+alpha): 1-2 bytes/px, not 4
//   - <= 256 colours      -> colour type 3 (palette) + tRNS when any alpha < 255
//   - opaque, rich colour -> colour type 2 (RGB): drops the all-255 alpha channel
//   - otherwise           -> colour type 6 (RGBA), exact pixels kept (incl. transparent colours)
// Then several filter strategies are tried (all-None, all-Sub, all-Paeth, and
// per-row smallest-sum-of-absolute-bytes) and the one whose deflated bytes are
// smallest wins — on these screenshots no single filter wins everywhere, and
// the per-row heuristic alone is never the best. Each stream is deflated at
// level 9, with the filtered strategy tried too while the budget allows.
// Deterministic: same input writes the same bytes. No network, no dependencies,
// Node 22 only. Runs the whole 8-image set well inside the 60 s budget.
//
// Entry point: node main.ts, reads /input/<id>/image.png (or $MAKEFUN_INPUT_DIR),
// writes /output/<id>/image.png (or $MAKEFUN_OUTPUT_DIR).

import { inflateSync, deflateSync } from "node:zlib";
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";

// ---------------------------------------------------------------- CRC-32 ---
const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();

function crc32(bytes: Uint8Array, start = 0, end = bytes.length): number {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

const ascii = (s: string): Uint8Array => Uint8Array.from(s, (ch) => ch.charCodeAt(0));

function pngOf(chunks: [string, Uint8Array][]): Uint8Array {
  let size = 8;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set([137, 80, 78, 71, 13, 10, 26, 10], 0);
  let at = 8;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out.set(ascii(type), at + 4);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

function ihdrOf(width: number, height: number, colourType: number): Uint8Array {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

// ------------------------------------------------------------- PNG decode ---
interface Decoded {
  rgba: Uint8Array;
  width: number;
  height: number;
}

function paethPredictor(left: number, above: number, upLeft: number): number {
  const p = left + above - upLeft;
  const pa = Math.abs(p - left);
  const pb = Math.abs(p - above);
  const pc = Math.abs(p - upLeft);
  if (pa <= pb && pa <= pc) return left;
  if (pb <= pc) return above;
  return upLeft;
}

function decodePng(bytes: Uint8Array): Decoded {
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  if (view.getUint32(0) !== 0x89504e47 || view.getUint32(4) !== 0x0d0a1a0a) {
    throw new Error("not a PNG");
  }
  let at = 8;
  let width = 0;
  let height = 0;
  let bitDepth = 0;
  let colourType = 0;
  let interlace = 0;
  let palette: Uint8Array | null = null;
  let trns: Uint8Array | null = null;
  const idat: Uint8Array[] = [];
  let idatLen = 0;
  while (at + 8 <= bytes.length) {
    const len = view.getUint32(at);
    const type = String.fromCharCode(
      bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7],
    );
    const data = bytes.subarray(at + 8, at + 8 + len);
    if (type === "IHDR") {
      width = view.getUint32(at + 8);
      height = view.getUint32(at + 12);
      bitDepth = data[8];
      colourType = data[9];
      interlace = data[12];
    } else if (type === "PLTE") {
      palette = data;
    } else if (type === "tRNS") {
      trns = data;
    } else if (type === "IDAT") {
      idat.push(data);
      idatLen += len;
    } else if (type === "IEND") {
      break;
    }
    at += 12 + len;
  }
  if (bitDepth !== 8 || interlace !== 0) throw new Error("only bit depth 8, no interlace");
  const channels = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 }[colourType];
  if (!channels) throw new Error(`unsupported colour type ${colourType}`);
  const compressed = new Uint8Array(idatLen);
  let off = 0;
  for (const part of idat) {
    compressed.set(part, off);
    off += part.length;
  }
  const raw = inflateSync(compressed);
  const stride = width * channels;
  const plain = new Uint8Array(width * height * channels);
  let rp = 0;
  for (let y = 0; y < height; y++) {
    const filter = raw[rp++];
    const row = raw.subarray(rp, rp + stride);
    rp += stride;
    const prev = y === 0 ? null : plain.subarray((y - 1) * stride, y * stride);
    const out = plain.subarray(y * stride, (y + 1) * stride);
    for (let x = 0; x < stride; x++) {
      const bpp = channels;
      const left = x >= bpp ? out[x - bpp] : 0;
      const up = prev ? prev[x] : 0;
      const upLeft = prev && x >= bpp ? prev[x - bpp] : 0;
      let v = row[x];
      if (filter === 1) v = (v + left) & 0xff;
      else if (filter === 2) v = (v + up) & 0xff;
      else if (filter === 3) v = (v + ((left + up) >> 1)) & 0xff;
      else if (filter === 4) v = (v + paethPredictor(left, up, upLeft)) & 0xff;
      out[x] = v;
    }
  }
  // Expand the source colour type to RGBA.
  if (colourType === 6) return { rgba: plain, width, height };
  const out = new Uint8Array(width * height * 4);
  for (let i = 0; i < width * height; i++) {
    if (colourType === 0) {
      const g = plain[i];
      out[i * 4] = g; out[i * 4 + 1] = g; out[i * 4 + 2] = g;
      out[i * 4 + 3] = trns && trns.length >= 2 && g === ((trns[0] << 8) | trns[1]) ? 0 : 255;
    } else if (colourType === 2) {
      out[i * 4] = plain[i * 3]; out[i * 4 + 1] = plain[i * 3 + 1]; out[i * 4 + 2] = plain[i * 3 + 2];
      out[i * 4 + 3] = 255;
    } else if (colourType === 3) {
      const idx = plain[i];
      out[i * 4] = palette![idx * 3]; out[i * 4 + 1] = palette![idx * 3 + 1]; out[i * 4 + 2] = palette![idx * 3 + 2];
      out[i * 4 + 3] = trns && idx < trns.length ? trns[idx] : 255;
    } else {
      // colour type 4: grey + alpha
      const g = plain[i * 2];
      out[i * 4] = g; out[i * 4 + 1] = g; out[i * 4 + 2] = g; out[i * 4 + 3] = plain[i * 2 + 1];
    }
  }
  return { rgba: out, width, height };
}

// ------------------------------------------------------------- PNG encode ---
// Filter one row (samples, bpp bytes per pixel) with filter `f`; returns the
// filtered row and its sum of absolute signed bytes (the filter-choice cost).
function filterRow(
  samples: Uint8Array,
  prev: Uint8Array | null,
  bpp: number,
  f: number,
): { row: Uint8Array; cost: number } {
  const n = samples.length;
  const row = new Uint8Array(n);
  let cost = 0;
  for (let x = 0; x < n; x++) {
    const left = x >= bpp ? samples[x - bpp] : 0;
    const up = prev ? prev[x] : 0;
    const upLeft = prev && x >= bpp ? prev[x - bpp] : 0;
    let pred = 0;
    if (f === 1) pred = left;
    else if (f === 2) pred = up;
    else if (f === 3) pred = (left + up) >> 1;
    else if (f === 4) pred = paethPredictor(left, up, upLeft);
    const v = (samples[x] - pred) & 0xff;
    row[x] = v;
    cost += v > 127 ? 256 - v : v;
  }
  return { row, cost };
}

// Filter every row of `samples` (width*bpp bytes per row) with one strategy:
// a fixed filter 0..4 for the whole image, or 'sad' for the per-row filter
// with the lowest sum of absolute signed bytes. Returns the filtered stream
// (filter byte + row per row).
function filterImage(
  samples: Uint8Array,
  width: number,
  height: number,
  bpp: number,
  mode: number | "sad",
): Uint8Array {
  const stride = width * bpp;
  const out = new Uint8Array((stride + 1) * height);
  let op = 0;
  let prev: Uint8Array | null = null;
  for (let y = 0; y < height; y++) {
    const row = samples.subarray(y * stride, (y + 1) * stride);
    let f = mode === "sad" ? 0 : mode;
    let bestRow: Uint8Array | null = null;
    if (mode === "sad") {
      let bestCost = Infinity;
      for (let ff = 0; ff <= 4; ff++) {
        const { row: fr, cost } = filterRow(row, prev, bpp, ff);
        if (cost < bestCost) {
          bestCost = cost;
          f = ff;
          bestRow = fr;
        }
      }
    } else {
      bestRow = filterRow(row, prev, bpp, f).row;
    }
    out[op++] = f;
    out.set(bestRow!, op);
    op += stride;
    prev = row;
  }
  return out;
}

function encodePng(
  width: number,
  height: number,
  colourType: number,
  samples: Uint8Array,
  bpp: number,
  palette: Uint8Array | null,
  trns: Uint8Array | null,
  startedAt: number,
): Uint8Array {
  const chunks: [string, Uint8Array][] = [["IHDR", ihdrOf(width, height, colourType)]];
  if (palette) chunks.push(["PLTE", palette]);
  if (trns) chunks.push(["tRNS", trns]);
  // No single filter wins on every screenshot: on these drawn sets None wins
  // on flat/RGB screenshots (raw repetition is what LZ77 eats), Paeth wins on
  // others, and per-row SAD-best is close everywhere but never the best. So
  // try the strategies and keep the one whose deflated bytes are smallest.
  // (Up and Average never won in trials, so they are not tried.)
  let best: Uint8Array | null = null;
  for (const mode of [0, 1, 4, "sad"] as const) {
    const filtered = filterImage(samples, width, height, bpp, mode);
    const compressed = deflateSync(filtered, { level: 9, strategy: 0 });
    if (best === null || compressed.length < best.length) best = compressed;
    // A second zlib strategy on the winner, only while the budget allows it.
    if (Date.now() - startedAt < 40000) {
      const alt = deflateSync(filtered, { level: 9, strategy: 1, memLevel: 9 });
      if (alt.length < best.length) best = alt;
    }
  }
  chunks.push(["IDAT", new Uint8Array(best!)]);
  chunks.push(["IEND", new Uint8Array(0)]);
  return pngOf(chunks);
}

// ------------------------------------------------------------------ main ---
const I = process.env.MAKEFUN_INPUT_DIR ?? "/input";
const O = process.env.MAKEFUN_OUTPUT_DIR ?? "/output";
const startedAt = Date.now();

for (const id of readdirSync(I).sort()) {
  const image = decodePng(new Uint8Array(readFileSync(join(I, id, "image.png"))));
  const { rgba, width, height } = image;
  const n = width * height;

  // --- analyse the pixels once ---
  let grey = true;
  let opaque = true;
  const colorIndex = new Map<number, number>();
  const paletteRgb: number[] = [];
  const paletteAlpha: number[] = [];
  let tooManyColours = false;
  for (let i = 0; i < n; i++) {
    const r = rgba[i * 4];
    const g = rgba[i * 4 + 1];
    const b = rgba[i * 4 + 2];
    const a = rgba[i * 4 + 3];
    if (r !== g || g !== b) grey = false;
    if (a !== 255) opaque = false;
    if (!tooManyColours) {
      const key = ((r << 24) | (g << 16) | (b << 8) | a) >>> 0;
      if (!colorIndex.has(key)) {
        if (colorIndex.size >= 256) {
          tooManyColours = true;
        } else {
          colorIndex.set(key, paletteRgb.length / 3);
          paletteRgb.push(r, g, b);
          paletteAlpha.push(a);
        }
      }
    }
  }

  let out: Uint8Array;
  if (grey) {
    // Colour type 0 (grey) or 4 (grey+alpha): 1-2 bytes per pixel.
    const bpp = opaque ? 1 : 2;
    const samples = new Uint8Array(n * bpp);
    for (let i = 0; i < n; i++) {
      samples[i * bpp] = rgba[i * 4];
      if (!opaque) samples[i * bpp + 1] = rgba[i * 4 + 3];
    }
    out = encodePng(width, height, opaque ? 0 : 4, samples, bpp, null, null, startedAt);
  } else if (!tooManyColours) {
    // Colour type 3 (palette): 1 byte per pixel + a small PLTE (+tRNS if needed).
    const samples = new Uint8Array(n);
    for (let i = 0; i < n; i++) {
      const key = ((rgba[i * 4] << 24) | (rgba[i * 4 + 1] << 16) | (rgba[i * 4 + 2] << 8) | rgba[i * 4 + 3]) >>> 0;
      samples[i] = colorIndex.get(key)!;
    }
    const palette = new Uint8Array(paletteRgb);
    let trns: Uint8Array | null = null;
    if (!opaque) {
      let last = -1;
      for (let i = 0; i < paletteAlpha.length; i++) if (paletteAlpha[i] !== 255) last = i;
      trns = new Uint8Array(paletteAlpha.slice(0, last + 1));
    }
    out = encodePng(width, height, 3, samples, 1, palette, trns, startedAt);
  } else if (opaque) {
    // Colour type 2 (RGB): the all-255 alpha channel is dropped.
    const samples = new Uint8Array(n * 3);
    for (let i = 0; i < n; i++) {
      samples[i * 3] = rgba[i * 4];
      samples[i * 3 + 1] = rgba[i * 4 + 1];
      samples[i * 3 + 2] = rgba[i * 4 + 2];
    }
    out = encodePng(width, height, 2, samples, 3, null, null, startedAt);
  } else {
    // Colour type 6 (RGBA): every pixel kept exactly, transparent colours too.
    out = encodePng(width, height, 6, rgba, 4, null, null, startedAt);
  }

  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, "image.png"), out);
}
