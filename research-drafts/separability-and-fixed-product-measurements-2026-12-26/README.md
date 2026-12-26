# Separability and fixed product measurements — research drafts, 26 December 2026 UTC

This is a related quantum-information collection within the finite-memory repository, not a revision of the stationary-process decision theorem. It continues the semidefinite approximation work in the [earlier quantum-word collection](../quantum-word-experiments-2026-12-26/). It preserves the original dated source material, PDFs, and example checkers; some original TeX manuscripts have no author or date field, which has been left unchanged. [SOURCE-BLOBS.tsv](SOURCE-BLOBS.tsv) identifies the committed mathematical source snapshot; [SHA256SUMS](SHA256SUMS) records byte checksums.

## Product measurements and exchangeable states

* [The cost of observing all pairs](separable/pairs.pdf) ([TeX](separable/pairs.tex)) gives a single product measurement with relative entropy lower bound `c_epsilon m(m-1) log(d)/N` against every fully separable comparison for all `2 <= m <= N` simultaneously, for `d >= N^(1+epsilon)`. The two separate constructions impose pure symmetric support or invariance under every partial transpose. It matches the fully one-way relative entropy upper-bound scale for `m <= N/2`, not a claim of a new general interactive upper bound.
* [The logarithmic cost of a product measurement gap](clocks/entropy.pdf) ([TeX](clocks/entropy.tex)) sharpens the total-variation scale to `sqrt(delta/log(e/delta))` where `delta=log(d)/N`, for fixed `m` and `N <= d <= exp(N)`. The comparison state can depend on the one fixed independently chosen local product measurement. This does not establish a bound for arbitrary shared-random or interactive measurements. The manuscript also obtains an additive logarithmic lower bound on entanglement of formation.
* [One local measurement, many hard scoring rules](separable/bell.pdf) links fixed product measurements with common semidefinite formulations and symmetric extensions, including states invariant under all partial transposes and supported on the symmetric subspace.

## Semidefinite size

* [The semidefinite cost of separability at constant error](separable/constant-error.pdf), [Testing the distribution inside a collision](clocks/recursive.pdf), and [A squared logarithm for separability](clocks/depth.pdf) form a sequence of improvements to the common formulation size lower bound, culminating in `exp(Omega(log^2 d))` for any fixed threshold pair in the open unit interval (with the stated common feasible-region and objective-independent product-state hypotheses).
* [One party at a time](clocks/stages.pdf), [Three spare complex coordinates](clocks/complex.pdf), and [Approximate lifts for two qutrits](clocks/three-by-three.pdf) concern fixed-dimension approximation: power-law lower bounds in the stated dimensions, and a quantitative logarithmic bound for two qutrits and companion cases.
* [Exponential quantum width under exponential distortion](clocks/exponential.pdf) is carried forward unchanged from the earlier collection to keep the original relative citations intact.

## Sampling and concentration

* [How many qubits for certified random samples?](clocks/sampling.pdf) specifies the two error transitions and leading intermediate cost for one measurement retaining sampled positions and symbols under the stated coverage requirement.
* [A sharp matrix exponential bound for jointly measurable sums](clocks/concentration.pdf) completes the linear-cost regime under the same hypotheses. It concerns jointly measurable coefficients, not arbitrary matrix sums.

## Verification boundary

All 36 original blobs were matched to the pinned mathematical source and their SHA-256 checksums computed. All 12 original Python checkers were replayed and exited successfully on 26 December 2026 UTC; see [REPLAY-2026-12-26.txt](REPLAY-2026-12-26.txt). The concentration checker includes numerical tests explicitly described as such. These are finite checks of selected identities and examples, not a full written-proof audit, independent theorem certification, LaTeX rebuild, or new Lean result. The collection is research drafts pending independent review.
