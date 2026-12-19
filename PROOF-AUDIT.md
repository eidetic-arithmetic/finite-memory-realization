# Proof map

The [paper](paper.pdf) contains written proofs of Theorems A and B. The Lean library proves 67 declarations across ten modules, including the following components. All names are in `FiniteMemory` or the indicated subnamespace. The [declaration list](Lean/Audit.lean) and [axiom output](Lean/AXIOM-AUDIT.txt) are included. Only standard Lean axioms occur. Hypotheses of individual theorems remain visible in their types.

| Statement | Lean coverage | Written or external steps |
| --- | --- | --- |
| Theorem A, Sections 2–5 | [`Process`](Lean/FiniteMemory/Process.lean) proves consistency, positivity under cone invariance, forward and backward bounds, gap factorization for any two words under the reset identity, and exact simulation by an intertwining stationary lift. [`Clocks`](Lean/FiniteMemory/Clocks.lean) proves nonnegativity for all dyadic clocks. | Correspondence encoding, computable compactness, the ten-dimensional family, choices of weights, and the six-dimensional CP instrument. Passage from word probabilities to processes. |
| Lemma 1, Section 6 | [`Endpoints`](Lean/FiniteMemory/Endpoints.lean) proves the gap inequality and the bound of $17\delta^2/32$ for the control functional. [`Boxes`](Lean/FiniteMemory/Boxes.lean) proves the moment formulas, convex hull inclusion for all eight slots, and substitution into the target hull. | Selecting the covering boxes from the orbit, counting the generators, and the common interior condition for the residual. |
| Theorem A, Section 7 | [`Stationary`](Lean/FiniteMemory/Stationary.lean) gives a stationary law over any linearly ordered field, including the rationals. [`Generators`](Lean/FiniteMemory/Generators.lean) proves `Process.finite_classical_model`. Given the reset and normalized generators with nonnegative image decompositions, it obtains a stationary nonnegative matrix model with equality on every word. | Applying the preceding geometric construction to obtain the decompositions and selecting rational solutions of the linear systems. |
| Lemma 2, Section 7 | [`Paper`](Lean/FiniteMemory/Paper.lean) proves the two rescaling rules. [`Panels`](Lean/FiniteMemory/Panels.lean) takes closedness as a premise of `two_limits`. | The lemma on closure uses support normalization and compactness in the paper. |
| Theorem A, Section 8 | [`Panels`](Lean/FiniteMemory/Panels.lean) proves scaled amplification and the exposure limit. [`Clocks`](Lean/FiniteMemory/Clocks.lean) proves the support bound $N\le2^r$. [`Quantum`](Lean/FiniteMemory/Quantum.lean) computes the quartic zero set and proves $N\le4\cdot 7^{2r^2}$ for positive semidefinite factors assuming `QuarticCover r`. [`Paper`](Lean/FiniteMemory/Paper.lean) combines the two limits and obstructions under their stated premises. | Factoring arbitrary Hankel panels from a realization, constructing the tile sequence in equation (3), and applying [Milnor's theorem](https://doi.org/10.1090/S0002-9939-1964-0161339-9) to obtain `QuarticCover`. Real quantifier elimination, enumeration, and the computability conclusion. |
| Lemma 3 and Theorem B, Sections 9–10 | [`Binary`](Lean/FiniteMemory/Binary.lean) proves the affected-start interval and uniqueness under spacing, the two reading windows, separation inequalities, the density bound after averaging finite completions, and the error estimate for split residual letters. | Stationary interleaving, replacement invariance, the density formula, finite-register and buffer constructions, exact recovery of the panels, and uniform choice of alphabet for the second family. |

## Exact experiments

[`verify.py`](verify.py) uses Python rational arithmetic with explicit failures. Its small one-tile system has a positive gap. It exercises the constructive direction independently of the universal machine.

- It verifies 72 exact base-expansion identities.
- It compares all $82\times15$ hidden transition columns in each of the two families with their ten-dimensional images, and checks positivity and stationarity.
- For the first family it checks the projected quantum action on every matrix unit, the density, and all 15 Choi matrices. The residual Choi matrix has rank 36 and is positive definite.
- It enumerates 32,256 finite windows of fair input bits in the separate binary experiment. Direct resampling agrees with the density formula, including the boundary windows. It checks the code identity on strings of one through four symbols.

The experiments do not decide a universal machine instance or replace the infinite arguments. See the [build instructions](README.md#verification).
