# Stabilizer endpoint and all-length sharp communication — 28 December 2026 UTC

**Jason Gray and Nick Etz — Eidetic Arithmetic research drafts.**

Source pin `4836a0bd8c5d3ce4abf49aa7256fa888f4ece010`; comparison against [the previous public edition](https://github.com/eidetic-arithmetic/finite-memory-realization/tree/59996d3abf24155feba0f7b66302f02d9274b139/research-drafts/vanishing-classical-capacities-2026-12-26/perfect-joint-communication/). [Exact source manifest](LATEST-SOURCE-SHA256SUMS) and [new source-transfers ledger](SOURCE-UPDATE-0649.tsv) preserve provenance. Every transferred Git blob equals its pinned source Git blob, with independently computed SHA-256 in the ledger. The source manifest's README entry was stale at this pin; the publisher manifest uses the actual source bytes. The previous public version remains available by its immutable commit. The public reading audit adjusts cross-manuscript relative links only; the exact original is separately retained as INDEPENDENT-AUDIT-CORRECTED-SOURCE.md.

## Claims and scope

* [Sharp-Communication](Sharp-Communication.pdf): all-length unrestricted joint Holevo excess O(1/log b) with O(b³ log² b) qubits per system, and individual ordinary capacities vanishing, under the specified construction. Appendix C now controls the original linear-noise affine plane, and the guide records also the unflagged extension. Strictly positive finite-parameter excess for typical original-plane choices remains compatible with asymptotically vanishing excess.
* [Stabilizer endpoint](Stabilizer-Endpoint.pdf): for each fixed dyadic alphabet, exact balanced all-length rate nm on every stabilizer input and mixture, with a strict missing-Schmidt-entropy penalty. This also extends to any state on **one** logical qubit of an arbitrary stabilizer code; two logical qubits already defeat simultaneous Pauli deficit domination in a separate five-flag channel. The exact rectangular stabilizer count holds in the specified range a ≤ floor(log s), c ≥ a. It does not solve unrestricted finite-pair equality.
* [Exact endpoint](Exact-Endpoint.pdf) and [Quantum lifts](Quantum-Lifts.pdf): exact bound for maximally entangled inputs, two-Bell-string tests and specified restricted branching families; repeated-block and pivot inequalities for arbitrary inputs, with remaining mutual-information comparison open.
* The earlier [collision correction](../CORRECTION-2026-12-28.md) still applies. New source verification maps distinguish Mathlib and standard-library finite reductions from the written channel, entropy and analytic arguments. No unrestricted exact ordinary-capacity equality, end-to-end Lean certificate or exhaustive priority claim is made.

## Verification

Independent exact enumeration of 35 binary two-dimensional subspaces, 15 isotropic stabilizer spaces and the five specified flags: total stabilizer deficits have maximum 3 bits over five equally likely branches (3/5 per use). Numerical evaluation of the claimed unrestricted optimum (8−3 log₂3)/5 is about 0.649. This checks only the finite stabilizer bound, not the analytic attaining or converse proofs.

The source reports exact checks on 2,825 subspaces and 7,298 maximizing cuts; the logical-code and 67 restriction checks and the other specialist checks are source-reported, not freshly replayed by the publisher. No fresh Lean or LaTeX build or full analytic reconstruction. Older proofs and priority notes remain in history.

## 08:49 continuation

This provenance describes the earlier pinned 06:49 edition. See the [new dated continuation and scope](CONTINUATION-2026-12-28-0849.md) and [its exact source ledger](SOURCE-UPDATE-0849.tsv) for current files.
