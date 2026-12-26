# Binary one-dependent memory — research drafts

Two complementary explicit stationary bit laws at linear/Hankel rank three. Both have full support, and summing over one unobserved bit separates the past and future. They are **different examples**.

## One skipped bit

[PDF](one-bit.pdf) · [LaTeX](one-bit.tex) · [finite checker](bits_check.py)

For rational $t\in[3/2,2]$, a rational qubit instrument generates the law exactly and can be chosen arbitrarily close to fair. Every fixed finite-width classical predictor, even with date-dependent nonnegative updates not required to preserve aggregate mass, has worst-case next-bit conditional error at least
$b=\sqrt{1/4-16/(2+t^2+9/t^2)^2}$; the fair coin attains that error. Improving on it by a fixed positive amount through date $N$ requires width $\Omega(N/\log N)$; at sufficiently small fixed error the width lower bound is $\Omega(N)$. The inverse word and amplification test selects one of exponentially many histories at a common date. A finite-width clock cannot be treated as stationary by assumption.

## One-dependent bits beyond finite quantum memory

[PDF](no-qubit.pdf) · [LaTeX](no-qubit.tex) · [finite checker](no_qubit_check.py)

The second law has explicit rational three-coordinate signed updates, with both next-bit probabilities above 1/500, but is **not** claimed arbitrarily near fair. Its positive word law and rank-one reset precede its quantum obstruction. Exact generation through date $18N$ requires Hilbert dimension $\Omega(\sqrt{\log N})$ at a common cut date $3N$, even with time-dependent completely positive updates. Thus no fixed finite exact quantum realization exists.

The manuscript also classifies bounded positive semidefinite rank for two-sided nonnegative three-exponential tables $F(t^{i-j})$, where $F(x)=a-bx^\alpha+cx$, $a,b,c>0$, $0<t<s<1$ and $\alpha=\log(s)/\log(t)$: bounded rank requires both rational $\alpha$ and $F(x)\ge0$ on the whole positive axis. The proof uses a controlled-degree polynomial tracking the irrational exponent up to constant factors, rather than requiring recovery of a unique invariant cone. Algebraic scales in the unbounded case give the stated square-root-logarithmic lower bound. Strict positivity gives an $O(\log N)$ cut-table factorization, not a realization of a process. At relative table tolerance $\epsilon$, the algebraic unbounded/strictly-positive instance has a worst-length lower bound $\Omega(\sqrt{\log\log(1/\epsilon)})$ and upper bound $O(\log(2+\log(1/\epsilon)))$. A separate uniform next-bit predictor lower bound follows; no all-history finite-accuracy realization upper bound is provided. That question and the near-fair binary quantum obstruction remain open.

The rank-three comparison with earlier results of Fanizza, Lumbreras and Winter is discussed in both manuscripts. The binary, one-dependent and common-date qualification matters; this is not a claim to the first rank-three separation in any model, nor to new undecidable families with these minimal parameters.

## Context, provenance and checks

- [Main paper](../../paper.pdf), and the corresponding precursor [source cited in these drafts](dependencies/realization.tex).
- [Finite memory at singular prediction boundaries](../singular-prediction-boundaries/README.md), including [robust.tex](../singular-prediction-boundaries/dependencies/robust.tex) and [closure.tex](../singular-prediction-boundaries/closure.tex) cited in One skipped bit. The earlier 36-symbol near-fair/logarithmic approximation family and its finite-dependence binary transfer are different from the present exact-generation obstruction.
- [Source blob manifest](SOURCE-BLOBS.tsv) identifies exact upstream artifacts under the 24 December research snapshot `80ad5b462cd825498230e73cc383726c03b23fb1`. The PDFs and LaTeX are unmodified. [SHA256SUMS](SHA256SUMS) covers the source artifacts.
- [Fresh verification transcript](VERIFICATION.txt): both Python scripts passed. Run `python3 -B bits_check.py` and `python3 -B no_qubit_check.py` from this directory, with standard-library Python. Their integer/rational checks and the latter's high-precision numerical diagnostics are distinct. This is release verification, not a full proof audit, peer review, or fresh Lean kernel verification. Existing published editions and Lean claims are unchanged.

## Reversible classification — December 26 continuation

[When finite tables determine a quantum model](reversible-classification/README.md) gives the complete written reversible one-dependent classification in terms of one Lorentz form, the classical rank criterion, and the small-bias quantum rigidity theorem. The nearly fair nonreversible case remains unresolved. Includes exact finite symbolic checks and the cited earlier positive-dynamics comparison.

## New continuation — 26 December 2026 UTC

[Prediction and quantum clocks](prediction-and-clock-2026-12-26/README.md): sharp nearly-fair bias minimax, finite cut widths, and clock/stationary positive-realization separation. The near-fair nonreversible rank-three example remains open.

## Further dated continuation — 26 December 2026 UTC

[The classical cost of adding phases](classical-phase-width-2026-12-26/README.md): Strict positive-direction decomposition determines exact classical phase-width exponents; this is not a resolution of the near-fair rank-three quantum obstruction.
