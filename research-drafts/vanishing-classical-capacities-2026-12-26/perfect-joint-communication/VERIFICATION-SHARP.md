# Verification of the all-length paper

The [article](Sharp-Communication.pdf) contains the proofs. Lean replays specific reductions. Exact finite tests check the implementation, conventions and examples. None of these tests extrapolates from small dimensions to arbitrary entangled inputs.

## Kernel replay

Use Lean 4.36.0, its bundled standard library and Python 3.10 or later. Run from this directory.

```sh
sha256sum -c SHA256SUMS
FRESH=1 bash verify-sharp.sh
python3 -B verify.py
python3 -B verify_sharp.py
python3 -B verify_minima.py
python3 -B verify_collision.py
python3 -B verify_hybrid.py
```

The new [entry point](Lean/SharpAudit.lean) imports the [prior audit](Lean/Audit.lean) unchanged. The shell driver checks the compiler version, rejects proof placeholders, replays each module with `leanchecker` and compares the output of `#print axioms` with [the report](AXIOMS-SHARP.txt) and [the earlier report](AXIOMS.txt). The larger import closure is replayed from scratch with `FRESH=1`. The persistent cache uses source and prerequisite timestamps, atomic object installation and a stamp written only after replay. Its contents are excluded from the distribution.

| Claim | Checked result | What the application still uses |
| --- | --- | --- |
| Proposition 8.1 | [Alphabet](Lean/Alphabet.lean) proves a bijection between words of length n and the first Lⁿ integers, the one-sided and rectangular upper bounds for arbitrary conditional supports, and decoding on every switch pattern. Empty blocks are included. | The two flagged branches have positive probability. Conditional quantum outputs in a common letter string overlap because the other channel has no perfect pair at that block length. A perfect joint code is given on original uses. |
| Lemma 9.1 | [Thinning](Lean/Thinning.lean) proves the composition and deletion identities for commuting idempotents, derives diminishing increments, and applies [Sampling](Lean/Sampling.lean) to arbitrary balanced finite multisets of masks. | The gain identity and data processing for each individual projection are explicit hypotheses. Arbitrary real probabilities follow by the same linear argument or continuity. |

## Matrix and analytic proofs

The additional [Mathlib entry point](Formal/PJCAudit.lean) uses the shared Mathlib 4.36.0 workspace at `tools/lean`. Set `MATH_LEAN_ROOT` to its absolute path for an external checkout. Populate the prebuilt cache in that workspace for the directly imported Mathlib modules. Run `bash verify-formal.sh` here. It replays each local module, using the pinned Mathlib objects for library imports, and checks [the report](AXIOMS-FORMAL.txt).

| Claim | Checked result | What the application still uses |
| --- | --- | --- |
| Theorem 7.1, operator bound | [PJCOverlap](Formal/PJCOverlap.lean) proves the Gram norm estimate in a complex inner-product space, the support count and the reduction to the weighted scalar sum. | The coefficient majorization, the two single-factor norm bounds combined by submultiplicativity, and the common-factor Hilbert–Schmidt estimate are hypotheses in `major_from_squares`. |
| Theorem 7.1, all lengths | [PJCGram](Formal/PJCGram.lean) proves the interpolation, a finite negative-binomial bound, summation of the rows and tensor-power removal of the prefactor. | `sharp` requires the majorization for the jth power with a and N multiplied by j. In the paper these integers are nK and nM. |
| Theorem 7.1, entropy | [PJCEntropy](Formal/PJCEntropy.lean) checks the ordinary purity comparison and the unsandwiched relative-entropy bound. [PJCSandwich](Formal/PJCSandwich.lean) proves the required sandwiched bound by two finite Jensen steps and an exact complex trace calculation. | Work in the first eigenbasis. The second basis matrix is unitary, eigenvalues are nonnegative, the state has trace one and its support lies in the reference support. The application to a channel uses the spectral theorem and the marginal support inclusion. |
| Theorem 7.1, Pauli weights and §7.1 | [PJCParseval](Formal/PJCParseval.lean) checks the common-factor intersection, exact weighted expansion, support cancellation, nonnegativity, block-diagonal flag average and the counterexample to the old equality. | The inputs are trace-orthogonal Hermitian Paulis, the Pauli expansion and the given flag scalings. Matrix coefficients need not commute. For the unsandwiched expression the entropy comparison remains valid but the old coefficient equality fails. |
| Theorem 1.3, Lemma 11.1 | [PJCGrid](Formal/PJCGrid.lean) proves sampling for real weights, independent double sampling, the reference penalty, the optimal test weights, the finite-error elimination and the exact-code parameter implication. | Strong subadditivity in increasing deficit form, the full-output entropy bounds and the conditional entropy continuity estimate enter as explicit assumptions. |
| §6, geometry | [PJCDirections](Formal/PJCDirections.lean) derives the parallelism from the cubic test over any field, proves the five-point lemma and rules out an edge after four noncollinear records, including repeated settings. | The direction set is injectively indexed and avoids the indicated relation. Existence follows by polynomial root counting in the paper. |
| §6, probabilities | [PJCDrift](Formal/PJCDrift.lean) proves the maximal excursion bound on a finite probability space using a potential for all nonempty prefixes. | It assumes the one-step exponential estimate conditional on later deletions, tested against all nonnegative functions of the exposed costs. |
| §6, deletion argument | [PJCKernel](Formal/PJCKernel.lean) constructs admissible paths, proves the path recurrence by induction and derives the bound of one terminal cost plus four path costs. | The rule is stated for any real statistic with a terminal bound. A small path is required from every subset for each of the allowed orders. |
| §6, one extension | [PJCSchur](Formal/PJCSchur.lean) proves the singular Schur reduction by identifying the image and fibre of the last coordinate. The alternating correction is independent of the new form. It proves the principal bound and the restriction to the late rows over any field. | Identify the row observation with the random coordinates and lift vectors vanishing on the neighbours by the inclusion of the complementary coordinates. The two deficiency distributions require separate counting. |

## Finite witnesses

* [verify_hybrid.py](verify_hybrid.py) checks all four flag patterns of the variable-dimension decoder, odd-prime readout and Fourier signs, composite-dimensional Weyl orbits, rectangular switches and conditional sampling on graph states via binary cut ranks. The test with correlated choices exhibits the need for independence between the samplers.
* [verify_collision.py](verify_collision.py) distinguishes the two collision moments on a pure two-qubit state. It then computes 360 physical Pauli branches in exact rational arithmetic, with a singular marginal, pure and mixed inputs, and the phase correction for the real representative of the Y label.
* [verify_sharp.py](verify_sharp.py) checks the restricted-kernel step, exact small distributions, incidence restrictions and Gram row sums.
* [verify_minima.py](verify_minima.py) checks the classical parity dimensions, all 48 matrix-unit window identities, ranks and positivity at the real specialization, the left triangular leading coefficients and the rank-16 limiting right space. It uses rational arithmetic. The two transitivity witnesses are separate. The simultaneous existence proof uses projective closedness at each fixed power and countable avoidance on a real open set.

The [earlier map](VERIFICATION.md) identifies the finite Pauli, recovery, disjoint-memory, sampling, collision and port lemmas already checked. The entropy and operator inequalities, random existence argument and operational coding theorems in the article remain mathematical proofs. The code does not assert an end-to-end formalization.
