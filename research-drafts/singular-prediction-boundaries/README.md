# Finite memory at singular prediction boundaries — research drafts

These three research manuscripts from Jason Gray's realization-limits program are preserved as written drafts alongside their exact source and executable finite checks. They address closely related, but mathematically different, prediction models. None is advertised as a completed Lean formalization or independent specialist proof audit.

## 1. The price of a singular clock

[PDF](clock.pdf) · [LaTeX](clock.tex) · [finite checker](clock_check.py)

For an irrational rotation, $s>0, r>1, 0<\lambda<1/r$, the amplified target is the ratio
$\lambda(1+r^{n+1}|\sin(k\alpha)|^s)/(1+r^n|\sin(k\alpha)|^s)$.
The manuscript gives an exact one-variable minimax expression for the absolute uniform error divided by $\lambda$, in quantum dimension $m$, using positive even polynomials of degree at most $2m-2$. The same value holds in signed real dimensions $2m-1,2m$, even allowing varying readouts. Entrywise nonnegative clocks cannot beat the constant midpoint in the stated model. Exact prediction occurs for positive even integer powers, with least Hilbert dimension $1+s/2$. For the cubic the manuscript gives the attained three-dimensional optimum for $1<r^{1/3}\le17/5$; at $r^{1/3}\ge7$ the infimum error is 1 in normalized units and is not attained at any finite dimension, with excess of order $m^{-3}$. The intermediate transition remains open.

These are **positive mass ratios**; the three CP maps need not sum to a stationary instrument. The result is not a general claim about realization of arbitrary probabilities or about multivariate singularities.

## 2. The logarithm in a finite clock

[PDF](logarithms.pdf) · [LaTeX](logarithms.tex) · [finite checker](logarithms_check.py)

For a continuous nonnegative response on the circle, a fixed finite signed linear update or a completely positive update can approximate the amplified ratio uniformly to arbitrary accuracy, according to the manuscript, exactly for the zero function or functions with finitely many zeros, each having a two-sided leading behavior
$b|t|^{2d}(\log(1/|t|))^\beta$, with $b>0$, positive integer $d$ and integer $\beta$. An irrational logarithmic exponent at a quadratic zero gives the constant-midpoint optimum for fixed finite updates, while time-dependent readouts can achieve arbitrarily small error. The manuscript builds a separate full-support stationary four-symbol process realizing the same criterion for prediction on all finite histories. No finite-rank or finite-dependence promise is imposed on that process. The general time-varying and multivariable criteria remain open.

## 3. The cost of approaching a missing quantum memory

[PDF](closure.pdf) · [LaTeX](closure.tex) · [finite checker](closure_check.py)

The proposed rational polynomial family of stationary one-dependent processes has 36 letters, linear rank at most 205, and next-symbol probabilities arbitrarily close to fair in a multiplicative sense. It approaches a limiting process with no exact finite quantum predictor while admitting uniform prediction to error $\epsilon$ with least Hilbert dimension of order $\log(1/\epsilon)$. The manuscript claims a matching lower bound against finite predictors not assumed stationary; the upper bound uses stationary instruments for members of the same bounded-rank family. A binary variant has dependence range at most 21 and a larger absolute rank bound; it does **not** give binary one-dependence. The positive classical prediction gap is a separate assertion. Distinguish linear rank from Hilbert dimension and exact generation from uniform conditional prediction. The lower bound uses the cited Baker–Wüstholz theorem and the manuscript's frequency-compression argument; the finite checks do not certify that analytic proof.

## Provenance and reproduction

All nine manuscript/checker files match the exact Math source pin `dcdab67b200d304b7bad6655fec622143898b7a4`. The [robust precursor](dependencies/robust.tex) is preserved at its cited pin, with [binary coding lemma](dependencies/binary-coding-lemma.tex.txt), [single-affected-start refinement](dependencies/single-affected-start.md) and [Pascal register](dependencies/pascal-register.tex.txt) excerpts. See [source provenance](SOURCE-BLOBS.tsv) for original paths, revisions, source blob hashes and excerpt scope. These are mathematical dependencies, not separately certified new releases.

Run:
```sh
sha256sum -c SHA256SUMS
python3 -B clock_check.py
python3 -B logarithms_check.py
python3 -B closure_check.py
```
Fresh executable checks passed for the rational cubic parameter certificates, 1,800 exact register weights and sampled normalized errors, the cube obstruction/rank/reset/code tests, and all 510 partial-word probabilities of the two-label fixture. See [fresh checker output](VERIFICATION.txt). No numerical test alone is a proof of the full minimax, closure or asymptotic prediction statements. No new Lean replay or independent full proof audit is claimed. PDF and TeX were copied rather than regenerated or changed.
