# Undecidable finite memory for stationary stochastic processes

**28 December 10:49 UTC continuation:** [Tensor rows and columns](research-drafts/vanishing-classical-capacities-2026-12-26/perfect-joint-communication/TENSOR-SELECTORS-PROVENANCE.md) · [Finite Nash witnesses](research-drafts/binary-capacity-and-nash-spectra-2026-12-27/game-theory/FINITE-WITNESSES-2026-12-28.md).

**Current dated research drafts: Jason Gray and Nick Etz — Eidetic Arithmetic research programme.** The four December 26–27 quantum-information and game/capacity draft collections carry both names on their manuscripts; each has an attribution-only edition record preserving the original public source and priority/AI credits.

[Eleven-page paper](paper.pdf) · [LaTeX](paper.tex) · [Lean library](Lean/FiniteMemory.lean) · [Proof map](PROOF-AUDIT.md) · [Exact examples](verify.py)

Suppose a short linear formula gives the probability of **every** finite word in a stationary process. Can any finite hidden Markov model reproduce it exactly? Can any finite quantum instrument? Both decisions are recursively enumerable complete. An algorithm can recognize every yes instance. No algorithm decides all instances, even when the supplied process is guaranteed valid.

## What is fixed

| Decision | Input for the reduction | What the construction shows |
| --- | --- | --- |
| Finite classical memory | A rational linear presentation, or a rational quantum instrument of Hilbert dimension six | Even a known finite quantum model can leave the classical question undecidable. |
| Finite quantum memory | A rational linear presentation | Every yes instance already has a finite classical model. Every no instance excludes quantum models of every finite size. |

On a fixed finite alphabet, the two families have full support and Hankel rank at most **ten**. They are one-dependent. Omitting one observation erases all dependence between the past and future. Long runs of observed letters can still reveal the obstruction. There is no imposed dimension bound on a competing model.

A separate encoding gives **binary** processes with every next-bit probability arbitrarily close to one half. It increases the rank and dependence bounds. In the quantum decision the same pair of bounds works for every positive tolerance. The construction leaves open whether one can obtain the binary conclusion at one-dependence and rank ten.

## The argument

1. A fixed machine produces pairs of digit strings. Matching their infinite expansions at an input parameter is equivalent to nonhalting.
2. Away from a match, a positive minimum gap gives an explicit polytope of possible hidden states. Interpolation uses at most 81 control vectors per box, and a finite stationary chain generates exactly the required probabilities.
3. At a match, limits of finite word-probability tables give two obstructions. Zeros on the diagonal force distinct classical supports. A second table forces too many connected components for a quantum model of any fixed size.
4. Existence at a given size is a finite real-algebraic decision. Enumerating sizes gives the upper bound on complexity.

[Monràs and Winter](https://doi.org/10.1063/1.4936935) formulate completely positive realization. [Fanizza, Lumbreras, and Winter](https://arxiv.org/abs/2209.11225v2) give earlier finite-dimensional examples with no quantum model. The paper treats the algorithmic existence question.

## Verification

The Lean 4.36.0 library with Mathlib v4.36.0 covers the moment calculations, endpoint interpolation, a stationary classical construction from nonnegative decompositions, the gap identities, panel obstructions, and the binary probability bound. [The proof map](PROOF-AUDIT.md) identifies the written parts, including the coding and reduction, the quantum lift, closure, and the use of Milnor's theorem. The complete undecidability theorems have written proofs.

Use Python 3.10 or later, Bash, [elan](https://github.com/leanprover/elan), and a TeX distribution with latexmk and the packages in [paper.tex](paper.tex).

```sh
python3 -B verify.py
(cd Lean && lake exe cache get)
bash verify.sh
```

The Python calculation runs independently and uses exact fractions. It checks a one-tile example and a small binary experiment. The shell script also checks file hashes, rebuilds the paper, builds Lean, compares the [axiom audit](Lean/AXIOM-AUDIT.txt), and replays the proof modules.

## Research drafts

- [Exact finite stochastic realization with single-use comparisons](research-drafts/exact-finite-stochastic-realization/README.md): the exact 3–7–11–no-finite-model state minima in the stated field and comparison model, with the source and example checker.
- [The price of independent observations](research-drafts/exact-finite-stochastic-realization/README.md#continuation-the-price-of-independent-observations): exact identification and predictive-agreement budgets for exchangeable single-use ports with a given equality/sampling interface, no entry-field restriction; written research draft, exact finite checks.
- [Noisy-test and rare-class prediction](research-drafts/exact-finite-stochastic-realization/README.md#continuation-prediction-after-finitely-many-noisy-tests): sharp stability regimes including the fourth-root threshold, and uniform shifted-moment extrapolation without a lower class-mass bound; written research drafts with exact finite checks.
- [Hidden-observation decision boundaries](research-drafts/hidden-observation-boundaries/README.md): finite-Hankel-rank quotient algorithm, three-native-label decision manuscript, and the nine-label undecidability continuation. This is a distinct posterior-realization problem, not a revision of the stationary-process paper or its Lean proof scope.

- [Finite memory at singular prediction boundaries](research-drafts/singular-prediction-boundaries/README.md): exact finite-clock minimax values, a circle-response criterion for fixed updates, and a bounded-rank stationary family with logarithmic quantum-memory cost near a nonrealizable limit; written research drafts with finite checkers, not new Lean proofs.

- [Exact prediction for an unknown stable recurrence](research-drafts/stable-recurrence-forecast/README.md): exact minimax error from twice the order and a rational estimator for nonnegative weighted futures, with a new polynomial-bit-time algorithm for one distant date or an unweighted future sum; written drafts and finite checks. Distinct from stationary process realization.

- [Binary one-dependent memory](research-drafts/binary-one-dependent-memory/README.md): two different rank-three bit laws, one generated by a qubit yet defeating every fixed classical predictor, and another requiring unbounded exact quantum memory even with date-dependent updates; written drafts and fresh finite checks. Neither changes the undecidability theorem's binary/dependence promise.

- [When finite tables determine a quantum model](research-drafts/binary-one-dependent-memory/reversible-classification/README.md): dated reversible one-dependent bit classification, exact finite symbolic checks and older positive-dynamics comparison; arbitrarily nearly fair nonreversible nonquantum examples are still open.

## Credit and licensing

Nick Etz and Jason Gray. Assisted by OpenAI Astra and Anthropic Claude.

The [MIT license](LICENSE) covers the code. The manuscript and PDF use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## Additional dated research continuation(s) — 26 December 2026 UTC

- [Prediction and clock widths](research-drafts/binary-one-dependent-memory/prediction-and-clock-2026-12-26/README.md): sharp nearly-fair minimax prediction, finite-cut and clock separations. Research drafts with six fresh finite checks.

- [Classical phase-width classification](research-drafts/binary-one-dependent-memory/classical-phase-width-2026-12-26/README.md): exact exponents for strictly positive phase functions and finite-margin tests, with a fresh exact checker.

- [One more word: width and precision](research-drafts/word-width-separation-2026-12-26/README.md): dated stationary 14-letter separation at adjacent word counts, and the exponential-precision scale for fixed slot count. Written research drafts and freshly replayed finite checkers.

- [Quantum word experiments: width computability and reader separations](research-drafts/quantum-word-experiments-2026-12-26/README.md): Noncomputable CP-width bounds, multi-reader profiles, alphabet/dependence reductions and approximate PSD-width results. Research drafts.

- [Separability and fixed product measurements](research-drafts/separability-and-fixed-product-measurements-2026-12-26/README.md): sharp exchangeable-state measurement gaps, semidefinite lift lower bounds and certified quantum sampling. Twelve research drafts and freshly replayed finite checkers.

## Priority and attribution correction — 26 December 2026 UTC

**[Regularized entanglement: correction and prior work](research-drafts/regularized-entanglement-2026-12-26/PRIORITY-CORRECTION.md).** The December 26 audit identifies Sen–Lami–Rubboli's 15 December work as preceding the bipartite nonadditivity draft; direct external verification of the cited record is pending. The updated audit reconstructs the original argument, supplies a finite-length paired bound and obtains an alternate sharp PPT family from their work. Earlier manuscripts remain preserved at pinned prior revisions; no first-proof priority is claimed.

## Additional draft — 26 December 2026 UTC

- [Vanishing classical capacities and perfect joint communication](research-drafts/vanishing-classical-capacities-2026-12-26/README.md): a family of channels with vanishing individual capacities but asymptotically optimal one-use joint zero-error transmission relative to the first output size. Research draft.

- [Regularized entanglement, conjugate tests and quantum communication costs](research-drafts/regularized-entanglement-2026-12-26/README.md): PPT bipartite nonadditivity at nearly maximal factor-two savings, logarithmic sign-averaging amplification, triangle and qutrit separations, all-power estimates, and quantum communication tradeoffs. Dated research drafts and source audit, exact originals; fresh full-proof verification not claimed.


## Dated research updates — 27 December 2026 UTC

- [Perfect classical and quantum joint communication](research-drafts/vanishing-classical-capacities-2026-12-26/README.md): two independent source audits, affine-line polynomial size, o(1) growing-block Holevo excess, separate exact-zero-C₀, perfect-quantum, antidegradable and shared-output variants and explicit Wang/zero-error prior-work scope.
- [Paired entropy and conjugate tests continuation](research-drafts/regularized-entanglement-2026-12-26/README.md): completed source audit PDF with prior-work citation, correlation subtraction, matching functional and entropy-region estimates. [Priority correction](research-drafts/regularized-entanglement-2026-12-26/PRIORITY-CORRECTION.md) remains in force.

- [Operator-metric dimensions, Bell memory and finite entanglement](research-drafts/operator-metrics-and-quantum-memory-2026-12-27/README.md): Schatten noncomputable side lengths at every fixed distortion and separate fixed-instance accuracy, source audit, exact dephased-Bell curve and normal optimizer dichotomy, sharp proposed critical memory exponent, uniform Ising energy law, hypothesis testing, and an independent fixed binary-game construction. [Priority correction](research-drafts/operator-metrics-and-quantum-memory-2026-12-27/PRIORITY-CORRECTION.md): O'Keefe's 15 December work already proves the central individual-game headline. Dated research drafts; original verification scopes preserved.

## Game-region and network-capacity continuation — 27 December 2026 UTC

- [Full simultaneous payoff regions, fixed-game audit and classical/assisted capacities](research-drafts/game-regions-and-capacity-2026-12-27/README.md): proposes exact inverse theorem for the four classical, tensor closure, commuting and nonsignalling payoff regions, and full classical deterministic one-sided interference range and graph boundary. Independent source audit of prior fixed-game construction and explicit O'Keefe priority correction; separate sender-assistance models. New region and capacity claims remain research drafts. Exact source manuscripts and finite checks.

- [Absolute multicast regions and independent Nash selection](research-drafts/absolute-capacity-and-nash-selection-2026-12-27/README.md): absolute polyhedral inverse theorem; universal rational-price optimizing faces and finite witnesses; independent tensor/commuting Nash-selection degrees at fixed convexified public arrays. Dated research drafts, exact sources/PDFs and fresh finite replay.

- [Binary classical capacity, paired error regions and Nash spectra](research-drafts/binary-capacity-and-nash-spectra-2026-12-27/README.md): dated research drafts for binary first alphabet inverse results, sharp selector guarantees in the stated regimes, paired perfect/average-error unicast regions, fixed convexified colored Nash spectrum classification and sharp fourth-level membership hardness. Includes five exact dual-authored manuscripts and thirteen fresh finite checker passes; complete analytic and computability proofs have not been independently certified.

- [Sharp deterministic interference error gaps and absolute paired regions](research-drafts/error-gaps-and-absolute-pairs-2026-12-27/README.md): sharp factor two with a clean link, fractional-chromatic factor for every directed unicast wiring, any prescribed downward family of agreeing projections, and absolute perfect/average multicast inverse under the ceiling-edge condition. Two exact dual-authored 27 December research drafts and three fresh finite checks; no full proof or Lean audit claimed.

## Noncommutative Lp embedding continuation — 27 December 2026 UTC

- [Above-two expected copies, matrix recovery and flow embeddings](research-drafts/noncommutative-lp-embeddings-2026-12-27/README.md): three dated research drafts claiming an injective-target implication without complementability, scalar or matrix-level expected-copy theorems under their stated hypotheses, and a hyperfinite type III flow criterion across finite positive p≠2. Includes exact historical sources, separately credited PDFs/TeX, comparative references and three fresh finite diagnostics. Independent specialist proof review and priority review remain outstanding.

## Communication proof continuation — 28 December 2026 UTC

- [Independent vanishing-capacity reconstruction and exact joint alphabet](research-drafts/vanishing-classical-capacities-2026-12-26/perfect-joint-communication/INDEPENDENT-AUDIT.md): the source audit reconstructs the all-length ordinary-capacity proof and exact decoding; a switched pair achieves exactly `L^min(a,c)` perfectly distinguishable messages across arbitrary use counts with both individual zero-error capacities zero and arbitrarily small ordinary capacities. [Publication provenance](research-drafts/vanishing-classical-capacities-2026-12-26/perfect-joint-communication/AUDIT-PROVENANCE.md) separates the already-replayed partial Lean and written analytic proofs.

## Sharp communication and conditional collision correction — 28 December 2026 UTC

- [Perfect joint communication within a vanishing additive gap of classical capacity](research-drafts/vanishing-classical-capacities-2026-12-26/perfect-joint-communication/README.md): new claim of O(1/log b) regularized joint excess over an exact one-use code, prescribed exact/ordinary rates, hybrid classical–quantum alphabets, and sharp finite-dimensional activation minima under the stated distinct hypotheses. The [mandatory correction to earlier conditional collision estimates](research-drafts/vanishing-classical-capacities-2026-12-26/CORRECTION-2026-12-28.md) uses the sandwiched comparison, with 360 freshly reproduced rational branch checks. [Verification map](research-drafts/vanishing-classical-capacities-2026-12-26/perfect-joint-communication/VERIFICATION-SHARP.md) distinguishes partial Lean coverage from full written analytic proofs.

## Two-schedule all-length communication and minimal self-complementary helper — 28 December 2026 UTC

- [Updated Sharp Communication](research-drafts/vanishing-classical-capacities-2026-12-26/perfect-joint-communication/README.md): improved size O(b³ log⁴ b), exact simulation of joint channels while removing individual perfect bits, sharp four-input self-complementary helper (eight outputs within the flagged class), explicit hybrid success exponents and constrained coherence gain. New results are written research drafts; [65 source-reported Mathlib axiom checks and fresh finite sector diagnostics](research-drafts/vanishing-classical-capacities-2026-12-26/perfect-joint-communication/SHARP-PROVENANCE.md) do not constitute full theorem certification.

## 28 December 2026 UTC — sharp communication and selection updates

- [Exact all-length stabilizer endpoint and one-logical-qubit extension](research-drafts/vanishing-classical-capacities-2026-12-26/perfect-joint-communication/SHARP-PROVENANCE.md): restricted-class equality, tight Schmidt deficit penalty, sharper unrestricted vanishing-gap construction, and a separate two-logical-qubit obstruction. Unrestricted finite-pair exact equality remains open; earlier collision correction is preserved.
- [Missing Medvedev meet](research-drafts/binary-capacity-and-nash-spectra-2026-12-27/missing-meet/README.md): fixed reduced Nash selection spectrum fails ambient meet closure; precise modulo-finite criterion.
- [Full Schatten grid criterion](research-drafts/operator-metrics-and-quantum-memory-2026-12-27/arithmetic/full-grid.md): computable distortion-exponent threshold compared with linear subspaces, with the unrestricted lower problem open.

## 28 December 2026 UTC — 08:49 communication and selection continuation

- [Communication, privacy and finite helper alphabets](research-drafts/vanishing-classical-capacities-2026-12-26/perfect-joint-communication/CONTINUATION-2026-12-28-0849.md): separate zero-error and ordinary-capacity restrictions, exact private alphabet with arbitrarily small positive quantum capacity, restricted coherent spans and selected growing rectangular counts. The unrestricted exact ordinary endpoint remains open.
- [Finite Nash spectra and local selection](research-drafts/binary-capacity-and-nash-spectra-2026-12-27/finite-spectrum/README.md): finite-profile classification and Hall obstructions under their stated hypotheses. [Which player knows the parity?](research-drafts/binary-capacity-and-nash-spectra-2026-12-27/parity/README.md): loss and dimension in a specific two-basis test.

## 28 December 2026 UTC — hidden branches capacity obstruction

- [Entanglement-breaking branches and perfect joint codes](research-drafts/vanishing-classical-capacities-2026-12-26/perfect-joint-communication/HIDDEN-BRANCHES-PROVENANCE.md): sharp restricted-class ordinary capacity infimum, no receiver access to branch flags required; unrestricted finite-pair equality remains open.

## Related bounded-width parity preprint

For the different, classical binary-check question of optimal symmetric bounded-width presentations of parity, see Jason Gray's [historical preprint and its proof scope](https://github.com/eidetic-arithmetic/constant-depth-circuit-and-qbf-proof-lower-bounds/tree/main/research-drafts/staged-reading-copies-2027-01-02/symmetric-bounded-width-parity) ([Zenodo 25776309](https://doi.org/10.5281/zenodo.25776309)). It is archived once in the circuit-complexity repository rather than duplicated here; its written proofs and finite examples are separate from the quantum-memory results above.
