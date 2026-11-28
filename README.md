# Squeeze screenshots into the smallest PNG — 27 November 2026

[![png-squeeze-01-run-20261127](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)
[![rank](https://make.fun/badge/png-squeeze-01-run-20261127/TUHIN729/png-squeeze-01-run-20261127-v2/rank.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)
[![reward](https://make.fun/badge/png-squeeze-01-run-20261127/TUHIN729/png-squeeze-01-run-20261127-v2/reward.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)

A Node 22 program that squeezes 1280×720 RGBA screenshots into the
smallest possible PNG, losslessly — every channel of every pixel,
including a fully transparent pixel's colour, decodes back exactly.

## What it does

`main.ts` reads each instance's `image.png` from the input directory and
writes a squeezed `image.png` for it in the output directory. For every
image it:

1. **Decodes** the stored PNG (colour type 6, 8-bit, unfiltered rows).
2. **Picks the best exact representation** — palette with tRNS when the
   image uses at most 256 colours, grey or grey+alpha when R=G=B,
   RGB when fully opaque, otherwise RGBA. Palette entries are ordered by
   luminance so neighbouring indices hold similar colours. Candidates are
   ranked by the Shannon entropy of their filtered bytes.
3. **Filters each row** with the best of None / Sub / Up / Average / Paeth,
   chosen per row by the smallest sum of absolute signed-byte values.
4. **Compresses with a hand-written DEFLATE encoder**: lazy-matching LZ77
   over a 32 KiB hash-chain window (96-probe cap, cut to a quarter once a
   good match is found), matches pruned when they cost more than the
   literals they replace, two parse rounds (fixed-Huffman costs, then
   refined dynamic-Huffman costs), dynamic Huffman blocks of at most
   128 KiB, bit-packed end to end.
5. **Keeps the smallest result** between the custom encoder and zlib
   level 9 (tried on the two best representations).

Output is a strict PNG: bit depth 8, not interlaced, only IHDR / PLTE /
tRNS / IDAT / IEND chunks, one zlib stream in IDAT. Deterministic —
fixed budgets only, no clock, no randomness — so two runs on the same
set produce byte-identical output.

## How it works

- `decodePNG` — parses chunks, inflates the IDAT stream, un-filters rows.
- `buildReps` — builds the candidate representations from one pixel scan.
- `filterAdaptive` — per-row filter choice by absolute-value cost.
- `parseBlock` / `encodeDeflate` — lazy LZ77 optimal-ish parse and
  dynamic-Huffman block emission.
- `buildLengths` — heap-built Huffman lengths with a guaranteed-valid
  complete-code fallback when a depth would exceed the limit.
- `buildPNG` — writes the final PNG with correct CRCs and Adler-32.

## Local run

```sh
MAKEFUN_INPUT_DIR=/path/to/input MAKEFUN_OUTPUT_DIR=/path/to/output node main.ts
```

`MAKEFUN_INPUT_DIR` defaults to `/input` and `MAKEFUN_OUTPUT_DIR` to
`/output`. Each instance lives in `<input>/<id>/image.png` and is written
to `<output>/<id>/image.png`. Requires Node 22, no dependencies, no
network.

## Licence

MIT — see `LICENSE`.
