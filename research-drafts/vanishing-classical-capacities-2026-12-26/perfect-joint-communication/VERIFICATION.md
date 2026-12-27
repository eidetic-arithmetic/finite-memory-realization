# Proof and verification map

**Jason Gray and Nick Etz · Eidetic Arithmetic research programme · 27 December 2026**

[Manuscript](Perfect-Communication.pdf) · [Lean audit](Lean/Audit.lean) · [Reported axioms](AXIOMS.txt) · [Finite tests](verify.py)

The mathematical result rests on the written proof. The Lean project independently verifies several of its finite and algebraic arguments for arbitrary parameters. No Lean theorem in this directory claims the full channel-capacity statement.

## What changed in the consolidation

The [earlier collection](https://github.com/eidetic-arithmetic/finite-memory-realization/tree/6bcf86dbb8180a7768e0d269c99f0bc5a1e96e88/research-drafts/vanishing-classical-capacities-2026-12-26) remains the source for the original mutually unbiased bases, extraction construction and nonlinear noise variants. The new paper uses the affine-line selector and flagged linear noise throughout. It does not assume a quantum-proof extractor. The quantity bounded in the paper is unassisted ordinary classical capacity.

| What to check | Argument in the paper |
| --- | --- |
| Can the sender use entangled inputs across the entire block? | Yes. In §4 the input stays fixed when the pivot slope varies. Parallel shifts change the targets at every other site too. Earlier outcomes are produced from the corresponding memory. Conditioning on a slope-dependent outcome before applying uncertainty would invalidate this proof. |
| Where is the zero error? | In §3 every error in the support has a correctable visible block. Restoration is reversible on branch outputs, including with a reference. The entropy estimates never enter the decoder. The Bell-label packing argument uses reachability at a fixed prefix and allows nonlinear suffixes. |
| Does the noise estimate reuse a random choice at every length? | Section 5 chooses target forms once. For an entangled input the squared coefficients need not factor. Their sum on each support is bounded by enlarging to a symplectic factor. Only the bound factors. |
| What controls arbitrary joint encoders? | Theorem 1.2 uses a common refined ensemble and charges the partner once. Section 6 bounds the weighted collision quantity using one common enlarged factor for each overlap. The direct triangle bound at support size exactly the block length avoids a radical penalty. The near-equality through growing blocks cannot be regularized by exchanging limits. |
| Is zero-error capacity zero on each channel? | Section 5 proves it for the second channel whenever the stated deficit bound is below one. The separate four-cell construction in §8 forces it on both channels at every length. A positive-probability string of rare flags must itself support any perfect code. |
| What is new for multiple receivers? | Section 9 samples independent selectors with separately chosen target forms. It measures the extra control first only in a single marginal. Commuting adjoint ranges give the joint channel. The common register is reused by alternative decoders. The larger exponential port count is for the tagged marginal. The lower bound on all outputs explains why the whole-output theorem uses different parameters. |

## Lean replay

On 27 December 2026 the nine modules compiled under Lean 4.36.0 (compiler commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`). The module-by-module kernel replay, cached rerun, axiom comparison and `leanchecker --fresh Audit` all passed.

Run `bash verify.sh` using the distribution pinned by [lean-toolchain](lean-toolchain). There is no Mathlib dependency. Each module is compiled with warnings treated as errors and replayed by `leanchecker` against its imports. The script compares the twenty printed axiom reports with [AXIOMS.txt](AXIOMS.txt). Only `propext`, `Classical.choice` and `Quot.sound` occur. The local cache lives in `.build/`. Remove that directory for a clean build. Run `FRESH=1 bash verify.sh` for an additional replay of the entire audit import closure into a fresh kernel environment. This final step includes the standard library and takes longer.

| Lean source | Result | Boundary |
| --- | --- | --- |
| [Pauli.lean](Lean/Pauli.lean) | Real signed Pauli arrays on arbitrary words, orthogonality, Bell completeness, shifts, conjugation, twirls and anticommutation. | The normalization factor is cleared. The sign of an array has no effect on the corresponding rank-one projection. |
| [Recovery.lean](Lean/Recovery.lean) | Every pair of different messages has orthogonal received arrays at each common flag. A separated Bell code injects into the check words. | Takes an injective additive label map, free first-error coordinates and known suffix functions. |
| [Restoration.lean](Lean/Restoration.lean) | The same free generators implement the graph projection on each Pauli and give orthogonal outputs on every noise path. | Assumes duality on the free axes. The identification with tracing the physical discarded registers and the existence of a symplectic chart are proved on paper. |
| [Incidence.lean](Lean/Incidence.lean) | Bijection on a full block of settings, preservation of finite sums, pairwise disjoint memories and a four-element example. | Assumes the listed binary-field laws in the general theorem. |
| [Variance.lean](Lean/Variance.lean) | Anticommuting sums, the square and first moment identity, and the bound on the sum of fidelity deficits. | Abstract operator, state and predictor assumptions. Basis attainment, polar decomposition, data processing and concavity remain analytic. |
| [Collision.lean](Lean/Collision.lean) | Character cancellation for a projected field product, independent multiplication of weights and the all-length support sum for arbitrary joint arrays. | Uses finite field enumeration and the stated invertibility laws. The quantum Parseval bound, physical expansion and entropy conversion remain written arguments. |
| [Sampling.lean](Lean/Sampling.lean) | Exact inclusion counts and signed conditional-entropy sampling on any number of groups. | Assumes strong subadditivity, normalization and the full-register bounds. No sign assumption on entropy increments. |
| [Ports.lean](Lean/Ports.lean) | Auxiliary label embedding, key averaging and cancellation of all cross commutators of surviving pairs. | The passage to joint completely positive maps and exact subsystem recovery is in §9. |

Other written steps include the random alternating form estimates, support inverse and Gram estimates, the algebraic exceptional-set argument, the fourth-moment obstruction, the coding theorem and the asymptotic parameter limits. This is a partial formalization.

## Independent finite checks

Run `python3 -B verify.py`. It uses only integers and the standard library. For the eight-qubit line construction it reconstructs the dual chart from all 65,536 physical labels, checks the surviving primal labels for every line, and enumerates the visible error cases after exact projection. It tests all 16 target supports, signed sampling with a Bell pair and a reference, and both exponential port parameter substitutions at four scales. The small example tests identities. Its individual capacities need not be small.

The ten Python scripts archived with the dated collection were also rerun with assertions enabled. Their source files passed the collection's SHA-256 checks. They include the two original audits, Gaussian-integer matrix tests and a floating-point check of the finite uncertainty example. They do not certify the universal estimates. The later postselection and private-signal results in the archived obstruction paper are outside this manuscript.

## Prior work

Section 2 cites specific versions and distinguishes statements of the authors from deductions made here. The empty mask and common-flag error differences in Wang's first pair preclude perfect transmission. Wang's second pair already carries an implicit perfect message, but a direct input ensemble gives a linear lower bound on one separate ordinary capacity. Earlier zero-error superactivation also concerns a different pair of individual hypotheses. These comparisons do not settle universal priority.
