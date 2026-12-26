# Verification — 26 December 2026 UTC

All five new source files, including the checker dependency, are byte-identical to the indicated private checkpoint. The many-cuts.tex dependency matches the existing public source and checksum at `4a3ea102775257adbd4364f21f649e42a60d5101` and the private checkpoint. The three pinned OpenAI source sections (matching.tex, Fourier-smoothing, parity.tex) resolve at the cited commit; they are external mathematical inputs, not reproduced or re-certified here.

On the unchanged checker contents, fresh read-only Python 3 execution (using the same named dependency module in memory) passed:

```
3856 exact word-path comparisons
57808 filter checks
```

The word-path test uses exact rational arithmetic for small odd-crossing payloads, resets, pads, aborts, and repeated tests. The filter test uses numerical Chebyshev/log evaluations on finite grids; it does not prove the polynomial estimate or asymptotic width. The original check.py is supplied for shared routines and additional finite tests; its standalone exhaustive main was not independently rerun. To reproduce the two fresh checks in a local checkout:

```sh
cd source/research/finite-information/working-notes/matching
python3 -B word_paths.py
python3 -B precision.py
```

The new manuscript's long-range proof, source and external-input comparisons remain written arguments; no independent full mathematical, Lean, or LaTeX replay was performed. No unpublished scratch, personal data, or private working handoff is copied.
