# Quantum word experiments — research drafts, 26 December 2026 UTC

This dated collection is a continuation of the earlier finite-memory and word-width papers. It preserves the original manuscript PDF and TeX, accompanying Python checks, and the successive-cuts notes as written. Source provenance and original Git blob identities are in [SOURCE-BLOBS.tsv](SOURCE-BLOBS.tsv); byte checksums are in [SHA256SUMS](SHA256SUMS).

## Reading order and scope

1. [Bounds](complexity/bounds.pdf) ([TeX](complexity/bounds.tex)): noncomputability of CP-width bounds for fixed rational positive instruments, even when each fixed word assignment has bounded width. For three or more runs, the draft gives arithmetical-hierarchy results for finiteness and for simultaneous boundedness; the exact hypotheses and quantifiers matter.
2. [Three letters](clocks/three.pdf) and [Two omitted sites](clocks/two.pdf): one-dependent ternary laws with full support and uniform marginal, and binary two-dependent near-fair laws preserving response-width profiles; these are not the open binary one-dependent near-fair nonquantum theorem.
3. [Readers](clocks/readers.pdf), [Profiles](clocks/profiles.pdf), [Distortion](clocks/distortion.pdf): separation and classification of multi-reader response experiments.
4. [Exponential](clocks/exponential.pdf): quantitative approximate PSD-width separation and applications to semidefinite lifts.
5. The [hierarchy](dependencies/hierarchy.md), [undecidability](dependencies/undecidability.md) and [uniformity](dependencies/uniform.md) source notes give underlying successive-cut arguments. Earlier realization and adjacent-word-width results are in the repository's [main manuscript](../../paper.pdf), [binary-memory drafts](../binary-one-dependent-memory/) and [previous word-width collection](../word-width-separation-2026-12-26/). External papers and other source dependencies are cited in the original manuscripts; internal organizational handoffs are not reproduced here.

## Verification boundary

Original bytes were matched by Git blob SHA and SHA-256. The Python scripts are archived with their original mathematics; source-reported tests are not a fresh independent replay, full proof audit, LaTeX rebuild or new Lean result. No claim about finite CP generators follows from positivity of the instrument alone. Treat the collection as research drafts pending independent review.
