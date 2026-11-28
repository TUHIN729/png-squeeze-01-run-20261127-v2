'use strict';
/*
 * png-squeeze v2 — squeeze 1280x720 RGBA screenshots into the smallest PNG.
 *
 * Plain JavaScript (no TypeScript-only syntax) in a file named main.ts,
 * run as `node /bot/main.ts`. Node built-ins only (fs, path, zlib).
 *
 * Pipeline per image:
 *   1. Decode the stored PNG (colour type 6, unfiltered rows).
 *   2. Pick the best exact representation (palette+tRNS / grey / grey+alpha /
 *      RGB / RGBA) by an entropy estimate of the filtered bytes.
 *   3. Per-row filter choice (None/Sub/Up/Average/Paeth) by minimum
 *      sum-of-absolute-values over all five filters, computed in one pass.
 *   4. DEFLATE: hand-written lazy-matching LZ77 with a 32 KiB window.
 *      The 3-byte hash chains are built once per image and shared by
 *      every block and parse round, so matches span block boundaries.
 *      Matches are pruned when they cost more than the literals they
 *      replace; two parse rounds refine the Huffman cost model
 *      (fixed costs, then refined dynamic costs). Blocks hold at
 *      most 1 MiB and are emitted with whichever of dynamic or fixed
 *      Huffman codes is smaller, bit-packed end to end.
 *   5. Keep the smaller of the custom encoding and zlib level 9 for the
 *      chosen representation (zlib level 9 is also tried on the runner-up
 *      representation).
 *
 * Deterministic: fixed budgets everywhere, no clock, no randomness, no
 * environment-dependent behaviour. Same input always yields byte-identical
 * output.
 */

const fs = require('fs');
const path = require('path');
const zlib = require('zlib');

/* ------------------------------------------------------------------ */
/* Tunables (fixed counts only — never wall-clock).                     */
/* ------------------------------------------------------------------ */
const BLOCK = 1048576;     // max bytes per DEFLATE block
const PROBE_CAP = 512;      // max hash-chain probes per match search
const PARSE_ROUNDS = 2;    // cost-model refinement rounds per block
const GOOD_LEN = 32;       // at/above this match length, cut probes to 1/4
const QUICK_LEN = 192;      // most-recent candidate this long: accept at once
const MAX_DIST = 32768;
const MAX_MATCH = 258;

/* ------------------------------------------------------------------ */
/* CRC32 / Adler32                                                     */
/* ------------------------------------------------------------------ */
const CRC_TABLE = (function () {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = (c & 1) ? (0xEDB88320 ^ (c >>> 1)) : (c >>> 1);
    t[n] = c;
  }
  return t;
})();

function crc32(buf, start, end) {
  let c = 0xFFFFFFFF;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ buf[i]) & 255] ^ (c >>> 8);
  return (c ^ 0xFFFFFFFF) >>> 0;
}

function adler32(buf) {
  const MOD = 65521;
  let a = 1, b = 0, i = 0;
  const n = buf.length;
  while (i < n) {
    const chunk = Math.min(n - i, 5552);
    const end = i + chunk;
    while (i < end) { a += buf[i]; b += a; i++; }
    a %= MOD; b %= MOD;
  }
  return ((b << 16) | a) >>> 0;
}

/* ------------------------------------------------------------------ */
/* DEFLATE length / distance tables                                    */
/* ------------------------------------------------------------------ */
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31,
  35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2,
  3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193,
  257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6,
  7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

const LEN_CODE_OF_LEN = (function () {
  const t = new Int8Array(259);
  for (let li = 0; li < 29; li++) {
    const span = (li === 28) ? 1 : (1 << LEN_EXTRA[li]);
    for (let k = 0; k < span; k++) t[LEN_BASE[li] + k] = li;
  }
  return t;
})();

function distCodeOf(d) {
  for (let i = 29; i >= 0; i--) if (d >= DIST_BASE[i]) return i;
  return 0;
}

const FIXED_LIT = (function () {
  const t = new Uint8Array(288);
  for (let i = 0; i < 144; i++) t[i] = 8;
  for (let i = 144; i < 256; i++) t[i] = 9;
  for (let i = 256; i < 280; i++) t[i] = 7;
  for (let i = 280; i < 288; i++) t[i] = 8;
  return t;
})();
const FIXED_DIST = (function () {
  const t = new Uint8Array(30);
  t.fill(5);
  return t;
})();

/* ------------------------------------------------------------------ */
/* Huffman code lengths: heap-built Huffman, with a guaranteed-valid    */
/* complete-code fallback when a depth would exceed the limit.         */
/* ------------------------------------------------------------------ */
function huffmanDepths(freq) {
  const n = freq.length;
  const depths = new Int32Array(n);
  const idx = [];
  for (let s = 0; s < n; s++) if (freq[s] > 0) idx.push(s);
  if (idx.length === 0) return depths;
  if (idx.length === 1) { depths[idx[0]] = 1; return depths; }

  const nf = [], nl = [], nr = [], ns = [];
  for (let k = 0; k < idx.length; k++) {
    nf.push(freq[idx[k]]); nl.push(-1); nr.push(-1); ns.push(idx[k]);
  }
  const heap = [];
  const less = function (a, b) {
    return nf[a] < nf[b] || (nf[a] === nf[b] && a < b);
  };
  const push = function (x) {
    heap.push(x);
    let i = heap.length - 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (less(heap[i], heap[p])) {
        const t = heap[i]; heap[i] = heap[p]; heap[p] = t; i = p;
      } else break;
    }
  };
  const pop = function () {
    const top = heap[0];
    const last = heap.pop();
    if (heap.length > 0) {
      heap[0] = last;
      let i = 0;
      for (;;) {
        const l = 2 * i + 1, r = l + 1;
        let s = i;
        if (l < heap.length && less(heap[l], heap[s])) s = l;
        if (r < heap.length && less(heap[r], heap[s])) s = r;
        if (s === i) break;
        const t = heap[i]; heap[i] = heap[s]; heap[s] = t; i = s;
      }
    }
    return top;
  };
  for (let i = 0; i < nf.length; i++) push(i);
  while (heap.length > 1) {
    const a = pop(), b = pop();
    const id = nf.length;
    nf.push(nf[a] + nf[b]); nl.push(a); nr.push(b); ns.push(-1);
    push(id);
  }
  const root = heap[0];
  (function walk(node, d) {
    if (ns[node] >= 0) { depths[ns[node]] = d; return; }
    walk(nl[node], d + 1);
    walk(nr[node], d + 1);
  })(root, 0);
  return depths;
}

/* Lengths for a parse round's cost model, built from frequencies with
   an add-one pseudocount so every symbol has a finite, plausible
   cost — a symbol unseen in the previous round is rare, not free. */
function buildLengthsSmooth(freq, maxBits) {
  const s = new Int32Array(freq.length);
  for (let i = 0; i < freq.length; i++) s[i] = freq[i] + 1;
  return buildLengths(s, maxBits);
}

function buildLengths(freq, maxBits) {
  const n = freq.length;
  const lengths = new Uint8Array(n);
  let count = 0;
  for (let s = 0; s < n; s++) if (freq[s] > 0) count++;
  if (count === 0) return lengths;
  if (count === 1) {
    for (let s = 0; s < n; s++) if (freq[s] > 0) lengths[s] = 1;
    return lengths;
  }
  const depths = huffmanDepths(freq);
  let maxD = 0;
  for (let s = 0; s < n; s++) if (depths[s] > maxD) maxD = depths[s];
  if (maxD <= maxBits) {
    lengths.set(depths);
    return lengths;
  }
  /* Length-limited fallback: a complete code with lengths L-1 / L,
     shortest lengths on the most frequent symbols. Always valid. */
  let L = 1;
  while ((1 << L) < count) L++;
  if (L > maxBits) L = maxBits;
  const a = (1 << L) - count; /* number of length-(L-1) codes */
  const order = [];
  for (let s = 0; s < n; s++) if (freq[s] > 0) order.push(s);
  order.sort(function (x, y) { return (freq[y] - freq[x]) || (x - y); });
  for (let i = 0; i < order.length; i++) lengths[order[i]] = (i < a) ? (L - 1) : L;
  if (L === 1) for (let i = 0; i < order.length; i++) lengths[order[i]] = 1;
  return lengths;
}

function canonicalCodes(lengths) {
  const n = lengths.length;
  const codes = new Int32Array(n);
  const blCount = new Int32Array(16);
  for (let s = 0; s < n; s++) if (lengths[s] > 0) blCount[lengths[s]]++;
  const nextCode = new Int32Array(16);
  let code = 0;
  for (let b = 1; b <= 15; b++) {
    code = (code + blCount[b - 1]) << 1;
    nextCode[b] = code;
  }
  for (let s = 0; s < n; s++) {
    const l = lengths[s];
    if (l > 0) { codes[s] = nextCode[l]; nextCode[l]++; }
  }
  return codes;
}

/* ------------------------------------------------------------------ */
/* Bit writer (DEFLATE packs bits LSB-first; Huffman codes are emitted */
/* MSB-first, so they are bit-reversed before writing).                */
/* ------------------------------------------------------------------ */
function BitWriter() {
  this.bytes = [];
  this.bitBuf = 0;
  this.bitCnt = 0;
}
BitWriter.prototype.writeBits = function (value, len) {
  this.bitBuf += value * (1 << this.bitCnt);
  this.bitCnt += len;
  while (this.bitCnt >= 8) {
    this.bytes.push(this.bitBuf & 255);
    this.bitBuf = Math.floor(this.bitBuf / 256);
    this.bitCnt -= 8;
  }
};
BitWriter.prototype.flush = function () {
  if (this.bitCnt > 0) {
    this.bytes.push(this.bitBuf & 255);
    this.bitBuf = 0;
    this.bitCnt = 0;
  }
};

function reverseBits(code, len) {
  let r = 0;
  for (let i = 0; i < len; i++) r = (r << 1) | ((code >> i) & 1);
  return r;
}
function writeHuff(w, code, len) {
  w.writeBits(reverseBits(code, len), len);
}

/* ------------------------------------------------------------------ */
/* Emit one dynamic-Huffman DEFLATE block. Tokens: code<256 literal,    */
/* 256 end-of-block, 257..285 length code with arg1=length, arg2=dist.  */
/* ------------------------------------------------------------------ */
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

function emitBlock(w, toks, litLen, distLen, isFinal) {
  const litCode = canonicalCodes(litLen);
  const distCode = canonicalCodes(distLen);
  let hlit = 257;
  for (let s = 285; s >= 257; s--) if (litLen[s] > 0) { hlit = s + 1; break; }
  let hdist = 1;
  for (let s = 29; s >= 0; s--) if (distLen[s] > 0) { hdist = s + 1; break; }

  w.writeBits(isFinal ? 1 : 0, 1);
  w.writeBits(2, 2); /* dynamic Huffman */
  w.writeBits(hlit - 257, 5);
  w.writeBits(hdist - 1, 5);

  const total = hlit + hdist;
  const lens = new Uint8Array(total);
  for (let i = 0; i < hlit; i++) lens[i] = litLen[i];
  for (let i = 0; i < hdist; i++) lens[hlit + i] = distLen[i];

  /* Run-length encode the code lengths with 16/17/18. */
  const items = []; /* [symbol, extraValue, extraBits] */
  let i = 0;
  while (i < total) {
    const v = lens[i];
    let run = 1;
    while (i + run < total && lens[i + run] === v) run++;
    if (v === 0) {
      let r = run;
      while (r >= 11) { const take = r > 138 ? 138 : r; items.push([18, take - 11, 7]); r -= take; }
      if (r >= 3) { items.push([17, r - 3, 3]); r = 0; }
      while (r > 0) { items.push([0, 0, 0]); r--; }
    } else {
      items.push([v, 0, 0]);
      let r = run - 1;
      while (r >= 3) { const take = r > 6 ? 6 : r; items.push([16, take - 3, 2]); r -= take; }
      while (r > 0) { items.push([v, 0, 0]); r--; }
    }
    i += run;
  }

  const clFreq = new Int32Array(19);
  for (let k = 0; k < items.length; k++) clFreq[items[k][0]]++;
  /* A one-symbol code-length code would be incomplete; add a dummy. */
  let clCount = 0;
  for (let k = 0; k < 19; k++) if (clFreq[k] > 0) clCount++;
  if (clCount < 2) { if (clFreq[0] === 0) clFreq[0] = 1; else clFreq[1] = 1; }
  const clLen = buildLengths(clFreq, 7);
  const clCode = canonicalCodes(clLen);
  let hclen = 19;
  while (hclen > 4 && clLen[CL_ORDER[hclen - 1]] === 0) hclen--;
  w.writeBits(hclen - 4, 4);
  for (let k = 0; k < hclen; k++) w.writeBits(clLen[CL_ORDER[k]], 3);
  for (let k = 0; k < items.length; k++) {
    const it = items[k];
    writeHuff(w, clCode[it[0]], clLen[it[0]]);
    if (it[2] > 0) w.writeBits(it[1], it[2]);
  }

  emitTokens(w, toks, litCode, litLen, distCode, distLen);
}

/* Emit the tokens with fixed Huffman codes (3-bit header, no table). */
function emitBlockFixed(w, toks, isFinal) {
  const litCode = canonicalCodes(FIXED_LIT);
  const distCode = canonicalCodes(FIXED_DIST);
  w.writeBits(isFinal ? 1 : 0, 1);
  w.writeBits(1, 2); /* fixed Huffman */
  emitTokens(w, toks, litCode, FIXED_LIT, distCode, FIXED_DIST);
}

function emitTokens(w, toks, litCode, litLen, distCode, distLen) {
  for (let t = 0; t < toks.n; t++) {
    const c = toks.code[t];
    if (c < 256) {
      writeHuff(w, litCode[c], litLen[c]);
    } else if (c === 256) {
      writeHuff(w, litCode[256], litLen[256]);
    } else {
      const li = c - 257;
      writeHuff(w, litCode[c], litLen[c]);
      if (LEN_EXTRA[li] > 0) w.writeBits(toks.arg1[t] - LEN_BASE[li], LEN_EXTRA[li]);
      const di = distCodeOf(toks.arg2[t]);
      writeHuff(w, distCode[di], distLen[di]);
      if (DIST_EXTRA[di] > 0) w.writeBits(toks.arg2[t] - DIST_BASE[di], DIST_EXTRA[di]);
    }
  }
}

/* ------------------------------------------------------------------ */
/* LZ77 matcher: 15-bit hash of 3 bytes, head/next chains over a       */
/* 32 KiB window. Fixed probe budget, cut to a quarter once a good     */
/* match (>=32) is in hand.                                           */
/* ------------------------------------------------------------------ */
function u32(d, p) {
  return (d[p] | (d[p + 1] << 8) | (d[p + 2] << 16) | (d[p + 3] << 24)) >>> 0;
}
function hash3(d, p) {
  return (((d[p] << 10) ^ (d[p + 1] << 5) ^ d[p + 2]) & 32767);
}
function matchLenAt(d, a, b, maxLen) {
  let len = 0;
  while (len + 4 <= maxLen) {
    if (u32(d, a + len) !== u32(d, b + len)) break;
    len += 4;
  }
  while (len < maxLen && d[a + len] === d[b + len]) len++;
  return len;
}

const MATCH_OUT = new Int32Array(2);
function findMatchInto(d, pos, prev, maxLen) {
  let cand = prev[pos];
  let bestLen = 2, bestDist = 0;
  let probes = 0;
  const first = u32(d, pos);
  while (cand >= 0 && pos - cand <= MAX_DIST && probes < PROBE_CAP) {
    probes++;
    if (u32(d, cand) === first) {
      const len = matchLenAt(d, cand, pos, maxLen);
      if (len > bestLen) {
        bestLen = len; bestDist = pos - cand;
        if (len >= maxLen) break;
        /* The most recent occurrence already gives a long match: take
           it at once instead of walking a long chain for a marginally
           longer one. Chains over a whole image can hold tens of
           thousands of entries; walking them all is what blew the
           time budget. */
        if (probes === 1 && len >= QUICK_LEN) break;
      }
    }
    cand = prev[cand];
    if (bestLen >= GOOD_LEN && probes >= (PROBE_CAP >> 2)) break;
  }
  if (bestLen >= 3) { MATCH_OUT[0] = bestLen; MATCH_OUT[1] = bestDist; }
  else { MATCH_OUT[0] = 0; MATCH_OUT[1] = 0; }
}

function matchCost(litLen, distLen, len, dist) {
  const li = LEN_CODE_OF_LEN[len];
  const di = distCodeOf(dist);
  /* Lengths of 0 mean "unused in the previous round", not "free": a
     symbol that appears in this round will need a real code. Clamp
     every component to at least 1 bit, or the pruner below kills
     every match that covers a previously-unseen byte. */
  const lc = litLen[257 + li], dc = distLen[di];
  return (lc > 0 ? lc : 1) + LEN_EXTRA[li] + (dc > 0 ? dc : 1) + DIST_EXTRA[di];
}
function litCostSum(d, litLen, pos, len) {
  let s = 0;
  for (let k = 0; k < len; k++) {
    const c = litLen[d[pos + k]];
    s += c > 0 ? c : 1;
  }
  return s;
}

/*
 * Lazy parse of one block [s, e) of the full data. `prev` holds the
 * hash chains for the WHOLE image, built once by buildChains: every
 * position is inserted exactly once, in order, so the chains are the
 * same for every parse round and — crucially — span block boundaries.
 * (Resetting the chains per block used to cost ~10K literals per
 * boundary on data whose matches sit ~20 KiB back.) A match is emitted
 * only when it is cheaper than the literals it replaces (cost-model
 * pruning); a literal wins when the match at the next position is
 * longer, or equally long but cheaper. Matches never cross the block
 * end. Every block ends with the 256 end-of-block symbol, so each
 * block is self-terminating.
 */
function parseBlock(d, s, e, prev, litLen, distLen, toks, isFinal) {
  const code = toks.code, arg1 = toks.arg1, arg2 = toks.arg2;
  const lf = toks.litFreq, df = toks.distFreq;
  lf.fill(0); df.fill(0);
  let t = 0;
  let i = s;
  while (i < e) {
    let m1len = 0, m1dist = 0;
    if (i + 3 <= e) {
      findMatchInto(d, i, prev, Math.min(MAX_MATCH, e - i));
      m1len = MATCH_OUT[0]; m1dist = MATCH_OUT[1];
    }
    if (m1len >= 3) {
      /* Prune matches that cost more than the literals they replace. */
      if (matchCost(litLen, distLen, m1len, m1dist) >= litCostSum(d, litLen, i, m1len)) {
        m1len = 0;
      }
    }
    /* Lazy matching: also check the next position when the current
       match is long (but not already maximal). A match one position
       later is often much longer, and taking the short match first
       splits the run into two costlier tokens. The extra search only
       runs at match starts, so it is cheap. */
    if (m1len >= 3 && m1len < MAX_MATCH && i + 1 < e) {
      let m2len = 0, m2dist = 0;
      if (i + 4 <= e) {
        findMatchInto(d, i + 1, prev, Math.min(MAX_MATCH, e - i - 1));
        m2len = MATCH_OUT[0]; m2dist = MATCH_OUT[1];
      }
      if (m2len >= 3 &&
          matchCost(litLen, distLen, m2len, m2dist) < litCostSum(d, litLen, i + 1, m2len)) {
        if (m2len > m1len ||
            (m2len === m1len &&
             matchCost(litLen, distLen, m2len, m2dist) <
             matchCost(litLen, distLen, m1len, m1dist))) {
          code[t] = d[i]; arg1[t] = 0; arg2[t] = 0; t++;
          lf[d[i]]++;
          i++;
          continue;
        }
      }
    }
    if (m1len >= 3) {
      const li = LEN_CODE_OF_LEN[m1len];
      code[t] = 257 + li; arg1[t] = m1len; arg2[t] = m1dist; t++;
      lf[257 + li]++;
      df[distCodeOf(m1dist)]++;
      i += m1len;
    } else {
      code[t] = d[i]; arg1[t] = 0; arg2[t] = 0; t++;
      lf[d[i]]++;
      i++;
    }
  }
  code[t] = 256; arg1[t] = 0; arg2[t] = 0; t++;
  lf[256]++;
  toks.n = t;
}

/* Build the hash chains for the whole data in one pass. prev[p] is the
   previous position with the same 3-byte hash (or -1). Chains only ever
   point backwards, so a parse at position i can only ever see
   positions < i, whatever block or round it is in. */
function buildChains(d) {
  const n = d.length;
  const head = new Int32Array(32768);
  head.fill(-1);
  const prev = new Int32Array(n);
  for (let p = 0; p < n; p++) {
    const h = hash3(d, p);
    prev[p] = head[h];
    head[h] = p;
  }
  return prev;
}

function encodeDeflate(data) {
  const w = new BitWriter();
  const nblocks = Math.ceil(data.length / BLOCK);
  const prev = buildChains(data);
  const toks = {
    code: new Int32Array(BLOCK + 2),
    arg1: new Int32Array(BLOCK + 2),
    arg2: new Int32Array(BLOCK + 2),
    litFreq: new Int32Array(286),
    distFreq: new Int32Array(30),
    n: 0
  };
  for (let b = 0; b < nblocks; b++) {
    const s = b * BLOCK, e = Math.min(s + BLOCK, data.length);
    const isFinal = (b === nblocks - 1);
    /* Parse rounds: round 1 uses fixed-Huffman costs; each later round
       re-parses with costs refined from the previous round's
       frequencies (add-one smoothed, so unseen symbols are rare
       rather than free — unsmoothed lengths once made round 2 prune
       every match in flat blocks). The final round's tokens are
       emitted with lengths built from the final round's own raw
       frequencies. */
    let litLen = FIXED_LIT, distLen = FIXED_DIST;
    for (let round = 0; round < PARSE_ROUNDS; round++) {
      parseBlock(data, s, e, prev, litLen, distLen, toks, isFinal);
      if (round + 1 < PARSE_ROUNDS) {
        litLen = buildLengthsSmooth(toks.litFreq, 15);
        distLen = buildLengthsSmooth(toks.distFreq, 15);
      }
    }
    let dtot = 0;
    for (let k = 0; k < 30; k++) dtot += toks.distFreq[k];
    if (dtot === 0) toks.distFreq[0] = 1;
    let lcount = 0;
    for (let k = 0; k < 286; k++) if (toks.litFreq[k] > 0) lcount++;
    if (lcount < 2) {
      if (toks.litFreq[0] === 0) toks.litFreq[0] = 1; else toks.litFreq[1] = 1;
    }
    litLen = buildLengths(toks.litFreq, 15);
    distLen = buildLengths(toks.distFreq, 15);
    /* Emit the block twice (dynamic and fixed Huffman) from the same
       bit position and keep whichever is smaller. Dynamic headers cost
       tens of bytes, which dominates on small, flat blocks; fixed costs
       only 3 bits. */
    const baseBytes = w.bytes, baseBuf = w.bitBuf, baseCnt = w.bitCnt;
    const freshWriter = function () {
      const nw = new BitWriter();
      nw.bytes = baseBytes.slice(); nw.bitBuf = baseBuf; nw.bitCnt = baseCnt;
      return nw;
    };
    const wDyn = freshWriter();
    emitBlock(wDyn, toks, litLen, distLen, isFinal);
    const wFix = freshWriter();
    emitBlockFixed(wFix, toks, isFinal);
    const win = (wDyn.bytes.length * 8 + wDyn.bitCnt) <=
                (wFix.bytes.length * 8 + wFix.bitCnt) ? wDyn : wFix;
    w.bytes = win.bytes; w.bitBuf = win.bitBuf; w.bitCnt = win.bitCnt;
  }
  w.flush();
  return Buffer.from(w.bytes);
}

/* ------------------------------------------------------------------ */
/* PNG decoding (input format: colour type 6, 8-bit, unfiltered rows,  */
/* but unfiltering is implemented for all five filter types).          */
/* ------------------------------------------------------------------ */
function decodePNG(buf) {
  if (buf.length < 8 || buf[0] !== 137 || buf[1] !== 80 || buf[2] !== 78 ||
      buf[3] !== 71 || buf[4] !== 13 || buf[5] !== 10 || buf[6] !== 26 || buf[7] !== 10) {
    throw new Error('not a PNG');
  }
  let off = 8, w = 0, h = 0, bitDepth = 0, colorType = 0;
  const idat = [];
  while (off + 8 <= buf.length) {
    const len = buf.readUInt32BE(off);
    const type = buf.toString('ascii', off + 4, off + 8);
    const data = buf.subarray(off + 8, off + 8 + len);
    if (type === 'IHDR') {
      w = data.readUInt32BE(0); h = data.readUInt32BE(4);
      bitDepth = data[8]; colorType = data[9];
    } else if (type === 'IDAT') {
      idat.push(Buffer.from(data));
    } else if (type === 'IEND') {
      break;
    }
    off += 12 + len;
  }
  if (bitDepth !== 8 || colorType !== 6) throw new Error('expected 8-bit RGBA input');
  const raw = zlib.inflateSync(Buffer.concat(idat));
  const bpp = 4, rowLen = w * bpp;
  const out = new Uint8Array(w * h * bpp);
  for (let y = 0; y < h; y++) {
    const f = raw[y * (1 + rowLen)];
    const row = raw.subarray(y * (1 + rowLen) + 1, (y + 1) * (1 + rowLen));
    const dst = out.subarray(y * rowLen, (y + 1) * rowLen);
    const prev = y > 0 ? out.subarray((y - 1) * rowLen, y * rowLen) : null;
    for (let x = 0; x < rowLen; x++) {
      const a = x >= bpp ? dst[x - bpp] : 0;
      const b = prev ? prev[x] : 0;
      const c = (x >= bpp && prev) ? prev[x - bpp] : 0;
      let v = row[x];
      if (f === 1) v = (v + a) & 255;
      else if (f === 2) v = (v + b) & 255;
      else if (f === 3) v = (v + ((a + b) >> 1)) & 255;
      else if (f === 4) {
        const p = a + b - c;
        const pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c);
        v = (v + (pa <= pb && pa <= pc ? a : (pb <= pc ? b : c))) & 255;
      }
      dst[x] = v;
    }
  }
  return { w: w, h: h, pixels: out };
}

/* ------------------------------------------------------------------ */
/* Representations: palette (+tRNS), grey, grey+alpha, RGB, RGBA.      */
/* ------------------------------------------------------------------ */
function buildReps(pixels, w, h) {
  const n = w * h;
  const map = new Map();
  let allGrey = true, allOpaque = true, overflow = false;
  for (let i = 0; i < n; i++) {
    const r = pixels[4 * i], g = pixels[4 * i + 1],
          b = pixels[4 * i + 2], a = pixels[4 * i + 3];
    if (r !== g || g !== b) allGrey = false;
    if (a !== 255) allOpaque = false;
    if (!overflow) {
      const key = (r << 24) | (g << 16) | (b << 8) | a;
      if (!map.has(key)) {
        if (map.size >= 256) { overflow = true; map.clear(); }
        else map.set(key, map.size);
      }
    }
  }
  const reps = [];
  if (!overflow) {
    const entries = [];
    map.forEach(function (v, k) {
      entries.push([(k >>> 24) & 255, (k >>> 16) & 255, (k >>> 8) & 255, k & 255]);
    });
    /* Order palette entries by luminance so neighbouring indices hold
       similar colours (helps the Sub filter and the LZ77 matcher). */
    entries.sort(function (x, y) {
      const lx = 0.299 * x[0] + 0.587 * x[1] + 0.114 * x[2];
      const ly = 0.299 * y[0] + 0.587 * y[1] + 0.114 * y[2];
      return (lx - ly) || (x[0] - y[0]) || (x[1] - y[1]) || (x[2] - y[2]) || (x[3] - y[3]);
    });
    const indexOf = new Map();
    for (let idx = 0; idx < entries.length; idx++) {
      const e = entries[idx];
      indexOf.set((e[0] << 24) | (e[1] << 16) | (e[2] << 8) | e[3], idx);
    }
    const raw = new Uint8Array(n);
    for (let i = 0; i < n; i++) {
      const key = (pixels[4 * i] << 24) | (pixels[4 * i + 1] << 16) |
                  (pixels[4 * i + 2] << 8) | pixels[4 * i + 3];
      raw[i] = indexOf.get(key);
    }
    const plte = Buffer.alloc(entries.length * 3);
    const trns = Buffer.alloc(entries.length);
    let needTrns = false;
    for (let idx = 0; idx < entries.length; idx++) {
      const e = entries[idx];
      plte[3 * idx] = e[0]; plte[3 * idx + 1] = e[1]; plte[3 * idx + 2] = e[2];
      trns[idx] = e[3];
      if (e[3] !== 255) needTrns = true;
    }
    reps.push({ colorType: 3, bpp: 1, raw: raw, plte: plte, trns: needTrns ? trns : null });
  }
  if (allGrey) {
    if (allOpaque) {
      const raw = new Uint8Array(n);
      for (let i = 0; i < n; i++) raw[i] = pixels[4 * i];
      reps.push({ colorType: 0, bpp: 1, raw: raw, plte: null, trns: null });
    } else {
      const raw = new Uint8Array(n * 2);
      for (let i = 0; i < n; i++) { raw[2 * i] = pixels[4 * i]; raw[2 * i + 1] = pixels[4 * i + 3]; }
      reps.push({ colorType: 4, bpp: 2, raw: raw, plte: null, trns: null });
    }
  }
  if (allOpaque) {
    const raw = new Uint8Array(n * 3);
    for (let i = 0; i < n; i++) {
      raw[3 * i] = pixels[4 * i]; raw[3 * i + 1] = pixels[4 * i + 1]; raw[3 * i + 2] = pixels[4 * i + 2];
    }
    reps.push({ colorType: 2, bpp: 3, raw: raw, plte: null, trns: null });
  }
  reps.push({ colorType: 6, bpp: 4, raw: new Uint8Array(pixels), plte: null, trns: null });
  return reps;
}

/* ------------------------------------------------------------------ */
/* Filters: per row, the filter with the smallest sum of absolute      */
/* signed-byte values wins (all five filters costed in a single pass). */
/* ------------------------------------------------------------------ */
function abs8(v) {
  v &= 255;
  return v < 128 ? v : 256 - v;
}

function filterAdaptive(raw, w, h, bpp) {
  const rowLen = w * bpp;
  const out = new Uint8Array(h * (1 + rowLen));
  const prev = new Uint8Array(rowLen);
  for (let y = 0; y < h; y++) {
    const rowStart = y * rowLen;
    let c0 = 0, c1 = 0, c2 = 0, c3 = 0, c4 = 0;
    for (let x = 0; x < rowLen; x++) {
      const v = raw[rowStart + x];
      const left = x >= bpp ? raw[rowStart + x - bpp] : 0;
      const up = prev[x];
      const upleft = x >= bpp ? prev[x - bpp] : 0;
      c0 += abs8(v);
      c1 += abs8(v - left);
      c2 += abs8(v - up);
      c3 += abs8(v - ((left + up) >> 1));
      const p = left + up - upleft;
      const pa = Math.abs(p - left), pb = Math.abs(p - up), pc = Math.abs(p - upleft);
      c4 += abs8(v - (pa <= pb && pa <= pc ? left : (pb <= pc ? up : upleft)));
    }
    let f = 0, best = c0;
    if (c1 < best) { best = c1; f = 1; }
    if (c2 < best) { best = c2; f = 2; }
    if (c3 < best) { best = c3; f = 3; }
    if (c4 < best) { best = c4; f = 4; }
    const oStart = y * (1 + rowLen);
    out[oStart] = f;
    for (let x = 0; x < rowLen; x++) {
      const v = raw[rowStart + x];
      const left = x >= bpp ? raw[rowStart + x - bpp] : 0;
      const up = prev[x];
      const upleft = x >= bpp ? prev[x - bpp] : 0;
      let fv = v;
      if (f === 1) fv = v - left;
      else if (f === 2) fv = v - up;
      else if (f === 3) fv = v - ((left + up) >> 1);
      else if (f === 4) {
        const p = left + up - upleft;
        const pa = Math.abs(p - left), pb = Math.abs(p - up), pc = Math.abs(p - upleft);
        fv = v - (pa <= pb && pa <= pc ? left : (pb <= pc ? up : upleft));
      }
      out[oStart + 1 + x] = fv & 255;
    }
    prev.set(raw.subarray(rowStart, rowStart + rowLen));
  }
  return out;
}

function entropyBytes(filtered) {
  const hist = new Int32Array(256);
  for (let i = 0; i < filtered.length; i++) hist[filtered[i]]++;
  let h = 0;
  const n = filtered.length;
  for (let k = 0; k < 256; k++) {
    if (hist[k] > 0) { const p = hist[k] / n; h -= p * Math.log2(p); }
  }
  return Math.ceil(n * h / 8);
}

/* ------------------------------------------------------------------ */
/* PNG writing (only IHDR / PLTE / tRNS / IDAT / IEND, one zlib stream).*/
/* ------------------------------------------------------------------ */
function makeChunk(type, data) {
  const out = Buffer.alloc(12 + data.length);
  out.writeUInt32BE(data.length, 0);
  out.write(type, 4, 4, 'ascii');
  data.copy(out, 8);
  out.writeUInt32BE(crc32(out, 4, 8 + data.length), 8 + data.length);
  return out;
}

function buildPNG(w, h, colorType, plte, trns, deflateBytes, filtered) {
  const parts = [Buffer.from([137, 80, 78, 71, 13, 10, 26, 10])];
  const ihdr = Buffer.alloc(13);
  ihdr.writeUInt32BE(w, 0); ihdr.writeUInt32BE(h, 4);
  ihdr[8] = 8; ihdr[9] = colorType; ihdr[10] = 0; ihdr[11] = 0; ihdr[12] = 0;
  parts.push(makeChunk('IHDR', ihdr));
  if (plte) parts.push(makeChunk('PLTE', plte));
  if (trns) parts.push(makeChunk('tRNS', trns));
  const ad = Buffer.alloc(4);
  ad.writeUInt32BE(adler32(filtered), 0);
  parts.push(makeChunk('IDAT', Buffer.concat(
    [Buffer.from([0x78, 0x9C]), deflateBytes, ad])));
  parts.push(makeChunk('IEND', Buffer.alloc(0)));
  return Buffer.concat(parts);
}

/* ------------------------------------------------------------------ */
/* Per-image pipeline.                                                 */
/* ------------------------------------------------------------------ */
function pngOverhead(r) {
  let o = 8 + 25 + 12 + 12; /* signature + IHDR + IDAT header + IEND */
  if (r.plte) o += 12 + r.plte.length;
  if (r.trns) o += 12 + r.trns.length;
  return o;
}

function processImage(buf) {
  const img = decodePNG(buf);
  const w = img.w, h = img.h;
  const reps = buildReps(img.pixels, w, h);
  for (let k = 0; k < reps.length; k++) {
    reps[k].filtered = filterAdaptive(reps[k].raw, w, h, reps[k].bpp);
    reps[k].est = entropyBytes(reps[k].filtered);
  }
  reps.sort(function (a, b) { return (a.est - b.est) || (a.colorType - b.colorType); });

  let best = null;
  const topN = Math.min(2, reps.length);
  for (let k = 0; k < topN; k++) {
    const r = reps[k];
    const z = zlib.deflateRawSync(Buffer.from(r.filtered), { level: 9, memLevel: 9 });
    const total = z.length + 6 + pngOverhead(r);
    if (!best || total < best.total) best = { rep: r, deflate: z, total: total, kind: 'zlib9' };
  }
  /* Custom optimal-parse encode on the leading representation only:
     the entropy ranking has never mis-ranked far enough for the
     runner-up's custom encoding to win, and the custom parse is the
     expensive step. */
  const r0 = reps[0];
  const custom = encodeDeflate(r0.filtered);
  const ctotal = custom.length + 6 + pngOverhead(r0);
  if (ctotal < best.total) best = { rep: r0, deflate: custom, total: ctotal, kind: 'custom' };

  const png = buildPNG(w, h, best.rep.colorType, best.rep.plte, best.rep.trns,
    best.deflate, best.rep.filtered);
  return { png: png, kind: best.kind, colorType: best.rep.colorType, total: best.total };
}

/* ------------------------------------------------------------------ */
/* Entry point.                                                        */
/* ------------------------------------------------------------------ */
function main() {
  const inDir = process.env.MAKEFUN_INPUT_DIR || '/input';
  const outDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
  const ids = fs.readdirSync(inDir).filter(function (d) {
    try { return fs.statSync(path.join(inDir, d)).isDirectory(); } catch (e) { return false; }
  }).sort();
  for (let k = 0; k < ids.length; k++) {
    const inFile = path.join(inDir, ids[k], 'image.png');
    if (!fs.existsSync(inFile)) continue;
    const buf = fs.readFileSync(inFile);
    const res = processImage(buf);
    const od = path.join(outDir, ids[k]);
    fs.mkdirSync(od, { recursive: true });
    fs.writeFileSync(path.join(od, 'image.png'), res.png);
  }
}
main();
