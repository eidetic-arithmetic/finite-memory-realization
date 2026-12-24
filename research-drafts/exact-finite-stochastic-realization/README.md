# Exact finite stochastic realization with single-use comparisons

**Research draft — 22 December 2026.** Jason Gray.

[Read the paper (PDF)](exact-finite-stochastic-realization.pdf) · [Standalone TeX](exact-finite-stochastic-realization.tex) · [Exact finite checks](check_colours.py)

The theorem gives **3, 7, 11, then no finite rival** at budgets of three through six source calls, when the real field contains the observation field but omits at least one target table entry. A call returns one object or a whole triple, and every comparison consumes both occurrences. Rivals may correlate all three outputs and randomize comparisons. The field restriction applies to every source and comparison probability. Four calls allow field-arithmetic prediction of every target test probability, but do not suffice for realization over the observation field with only three states.

This is a written manuscript theorem with exact finite examples. The separate Python/SymPy checker addresses the worked field, positivity, low-order probability, and distinguishing examples, not general lower bounds against arbitrary competing tables. No additional Lean formalization or specialist peer review is claimed. The PDF and LaTeX source are unchanged from the private standalone edition. Its proof sources are A.25 and N.11 (Fourth Morning III) and the finite checker; the source preserves literature citations and the distinction from ordinary identifiability.

Reproduce the document with two `pdflatex exact-finite-stochastic-realization.tex` passes. With SymPy available, run `python3 check_colours.py` using assertions enabled. The checker snapshot is the one cited in the paper (commit `a571507a7743c5925afbfcd26c0bdc25a3ee7447`).

Source snapshot: `5a0e2c706b2da6f1413477364ae533e7dff721fe`; the original standalone manuscript first appeared in commit `58bbc4ba20f3f34f8fdd0aa15b34fe06735d60dd`. Archival source paths appear in the paper.

## Continuation: The price of independent observations

**Research draft — 24 December 2026.** [Read the manuscript (PDF)](ports.pdf) · [LaTeX](ports.tex) · [Port-test checker](ports_check.py) · [Prediction checker](prediction_check.py)

This continuation assumes a **given** equality and sampling interface, not the field-restricted comparison model above. A call draws one class and supplies $p$ exchangeable single-use ports, each carrying success probabilities in $[0,1]^d$, $d\ge1$. A link tests equality of two source calls and uses one port at each end; sampling consumes a port and costs an additional call. Distinct source calls are independent; within-call ports of rivals may have arbitrary dependence. The observed probability is that all tests succeed. The $m$-class target has positive weights. For deterministic targets the port values are constant within each class; rivals can have arbitrary class laws on standard Borel spaces, including diffuse mass. There is no entry-field restriction.

### Exact budgets (written results)

- Theorem 1.1, identification of the weight/mean-vector multiset, including multiplicities: for $p\ge3$, $B_p(m)$ is 2, 4, 6, 8 at $m=1,2,3,4$; for $m\ge5$ it is $m+\max(3,\lceil(m-2)/(p-2)\rceil)$. For $p=1$, $B_1(1)=2$, and identification is impossible at every finite budget for $m\ge2$. For $p=2$, $B_2(1)=2$, $B_2(2)=4$, and no finite identification budget exists for $m\ge3$.
- Theorem 1.2 classifies the exact individual budgets for four *uniform* classes with strictly interior means and $p\ge3$; the parallelogram obstruction costs seven readings and certain collinear cases cost eight. Theorem 1.3 gives the exact seventh-call discrepancy for a rotated square when agreement through six is required, for sufficiently small perturbation ε.
- Theorem 6.1 distinguishes identification from prediction of every later all-success test. For $p\ge3,m\ge2$, the worst deterministic-target prediction budget is $D_p(m)=\max(B_p(m),2p+\mathbf1_{m\ge p})$, while the arbitrary exchangeable-correlated-target budget is $C_p(m)=mp+\lceil(m-2)/(p-2)\rceil$. With five ports and six positive classes the three sharp worst-case budgets are respectively **9, 11, 32**. Small-port cases and the fixed-uniform-interior-target criterion (Theorem 6.2) are in the manuscript.

The proof reduces connected equality tests to trees with exact sample and degree capacity, eliminates diffuse rival mass by positive weight coefficient comparison, recovers within-weight-group distributions by Vandermonde inversion, and uses rotations of positive within-call binary laws for lower bounds. The final section shows that rank data alone cannot distinguish all individual prediction horizons. The continuations below determine the sharp uniform rates under noisy observations, first with a mass floor and then in several regimes without one.

### Verification and provenance

Both exact standard-library Python checkers ran independently from the exact source contents (assertions enabled): 3,418 tree-capacity profiles agreed with exhaustive tree search; the two-channel and one-channel square controls respectively agree through six (84 patterns) and seven (38 patterns), with the stated first discrepancies; all 25 prediction cases passed, including 6,883 connected patterns for five ports and six classes. These finite tests do not certify the general proof. No fresh full Lean formalization or independent specialist review is claimed.

Reproduce with:

```sh
sha256sum -c SHA256SUMS
python3 -B ports_check.py
python3 -B prediction_check.py
pdflatex ports.tex
pdflatex ports.tex
```

The exact manuscript and checker blobs are from Math commit `b83a951ffed8dd4e3722f1d7950af7083058d468`, under `research/exact-finite-stochastic-realization/`. Their cited predecessor `exact-finite-stochastic-realization.tex` is retained in this folder without change and has matching original Git blob `795812e7d1cdc868c92da49ee466991afad426f3`. Neither the original stationary-process paper nor its Lean proof scope is changed.


## Continuation: Prediction after finitely many noisy tests

**Research draft — 24 December 2026.** [PDF](stability.pdf) · [LaTeX](stability.tex) · [Budget checker](stability_check.py) · [Fourth-root checker](fourth_root_check.py)

Use the same single-use equality/sampling interface as above. Let Δ_b be the largest discrepancy of all-success probabilities through budget b; Δ∞ is its supremum over all finite tests. With m ≥ 2 target classes, every target weight at least c and each unconditional channel success probability at most 1 − c, where 0 < c < 1/m, the written theorems determine the sharp exponent γ in Δ∞ ≤ K Δ_b^γ. Neither class separation nor the number of channels or rival classes enters K. For connected tests alone the channel failure bound can be omitted.

- For p ≥ 3, arbitrary exchangeable-dependent targets have linear stability at their exact prediction budget C = mp + ⌈(m−2)/(p−2)⌉. Deterministic targets have linear stability at H = max(D,m+p−1+⌈(m−2)/(p−2)⌉), where D is their exact budget in the preceding work. At D ≤ b < H the sharp rate is square-root, except for p ≥ 4, m = 2p−2 and b = D, where the rate is **fourth-root**. For example, p = 4 and m = 6 have no exact prediction at eight calls, fourth-root at nine, square-root at ten, and linear at eleven.
- For two ports and m ≥ 3, the first exact prediction budget m+1 has exponent (m−2)/m; one more call gives linear stability. Two classes need four calls and one port needs two. These estimates concern observation prediction, not recovery of the individual hidden parameters.
- The fourth-root lower example uses an orthogonal polynomial to cancel the first three variations even for fixed distinct means and equal weights; the next test detects the first variation. The manuscript uses shifted moments and simplex interpolation to keep the upper constants independent of class separation.

## Continuation: Prediction with arbitrarily rare classes

**Research draft — 24 December 2026.** [PDF](rare.pdf) · [LaTeX](rare.tex) · [Exact-rational checker](rare_check.py)

This companion removes the lower mass bound for the **arbitrary-target** predictions, using at most m target classes. Only an upper bound 1−c on the largest target mass and each unconditional channel success probability remains. For p ≥ 3 the same full budget C buys uniform linear accuracy. The one- and two-port results (including the two-port gap bound of order Δ_b/g² for positive largest consecutive target-mass gap g in the padded list) also hold for deterministic targets. The general reduced deterministic budgets for p ≥ 3 with vanishing weights remain open.

The uniform extrapolation theorem recovers higher mixed moments of bounded marks for a positive target population of at most m atoms versus arbitrary positive populations with bounded total mass, including a diffuse part. For each mark degree k ≤ m it uses m−k+1 consecutive powers starting anywhere above zero, plus the first m+1 unmarked powers. The bound is linear in input error with polynomial degree growth and geometric decay when all atom masses are bounded below one. A positive characteristic-polynomial remainder suppresses small and diffuse classes, and rescaling and shorter windows recover the large classes without dividing by tiny individual masses.

### Verification, source and scope of the noisy-test and rare-class continuations

Fresh runs of the three exact Python checkers with assertions enabled passed:
- stability: 708,571 window/packing checks, 1,008 parameter pairs, 186 forced-pair cases, 855 nonlinear threshold cases, 15 fourth-root cases;
- fourth-root: all 2,108 connected patterns through cubic order for p = 4,…,8, and a nonzero first derivative at the next budget;
- rare: 896 positive remainder cases, including diffuse mass, and 1,134 rational polynomial inversions, including zero weights and repeated roots.

```sh
sha256sum -c SHA256SUMS
python3 -B stability_check.py
python3 -B fourth_root_check.py
python3 -B rare_check.py
pdflatex stability.tex
pdflatex stability.tex
pdflatex rare.tex
pdflatex rare.tex
```

All seven new original manuscript and checker files are exact blobs from Math commit `731d6799238ce9200c9ef36699f79dbd593d4e6e3` (stability first appeared at `36f4deef20`, rare at `45fab8326a`), path `research/exact-finite-stochastic-realization/`. The cited ports manuscript and its checker are already present unchanged above. Two mathematical proof excerpts from the sources cited in the original bibliographies are provided locally for readers without access to their private-origin links:

- [Simplex interpolation formula](proof-dependencies/wholes-L249-L267.tex), source `20a36a5f8`, `research/what-a-work-makes-possible/wholes.tex`, lines 249–267.
- [Unknown population-size moment obstruction](proof-dependencies/moments-L95-L140.tex), source `36f4deef2`, `research/arithmetic-to-physics/clock-reconstruction/sections/moments.tex`, lines 95–140.

The excerpts are exactly the cited line ranges, not standalone compiled papers. The checkers test finite algebraic and packing parts; they do not prove the uniform analytic estimates or the general sharpness theorems. The supplied PDFs are unchanged, not freshly rebuilt. These are written research drafts, not new Lean certificates or independently peer-reviewed theorems. The previous papers, release tags, and core undecidability Lean verification are unchanged.
