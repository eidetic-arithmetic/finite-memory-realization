# Exact prediction for an unknown stable recurrence — research drafts

## Two possible futures of an unknown recurrence (24 December 2026)

[PDF](two-futures.pdf) · [LaTeX](two-futures.tex) · [exact estimator](sharp_forecast.py) · [checker](sharp_check.py) · [binary-horizon estimator](fast_forecast.py) · [fast checker](fast_check.py)

For an unknown complex recurrence of order at most `m` with all characteristic roots in the closed unit disk, observe `2m` consecutive values with positive error allowances `ε_i`. The proposed written theorem gives the exact minimax absolute error of any nonzero nonnegative weighted sum of future values as the weighted sum of the absolute Lagrange interpolation coefficients for degree `2m−1`, multiplied by the allowances. For the very next value with uniform tolerance `ε`, the radius is `(2^(2m)−1)ε`. Fewer than `2m` observations have unbounded worst-case error in this model.

The key distinction is that a high-order polynomial need not be a legal order-`m` signal: it is a limit of half-differences of two legal signals with simple positive roots. A symmetric residual argument gives an actual center even for complex targets, where half the diameter alone does not suffice. The exact rational estimator needs no bound on amplitude, separation or conditioning, and, for arbitrary explicitly listed nonnegative weights, has bit complexity polynomial in the value of the horizon (including the length of the weight list). Fixed machine precision is not guaranteed to attain the bound.

The result is about deterministic scalar recurrence observations, not stationary stochastic realization, bounded positive amplitudes, or an arbitrary signed sum. For longer blocks the sharp long-range exponent remains `2m−1`, but exact constants for arbitrary phases are open.

## Binary-horizon extension (24 December 2026)

For a single future value at index `N`, or the unweighted contiguous sum from the first unobserved date through `N`, Section 6 of the revised manuscript proves a deterministic algorithm with bit time polynomial in `m`, `log(N+2)`, and the bit lengths of the rational data and allowances. It attains the same exact minimax error guarantee from `2m` readings, even after rounding the computed estimator. The algorithm also approximates the particular dense rational center to any prescribed relative accuracy, measured against the minimax allowance, in polynomial bit time. It does not require returning that center exactly or searching for a legal signal. The proof uses a quantitative strict slack in the error bound and compressed boundary responses of dyadic segments, so an exponentially long banded system need not be enumerated.

The binary-horizon complexity claim is for single dates and unweighted contiguous future sums; it does not extend to arbitrary compactly encoded weight lists. The longer-reading-block algorithm uses residue classes and has a proved upper bound, not a proof of the optimal constant when the block contains more than `2m` readings. The implementation also offers deliberately weaker interpolation parameters for diagnostics; those trials have no worst-case guarantee.

[Earlier public edition, before the binary-horizon extension](https://github.com/eidetic-arithmetic/finite-memory-realization/tree/b4d930df1b2c5c6a1a1e578b92a5d8410b58b2c2/research-drafts/stable-recurrence-forecast) is preserved.

## Mathematical predecessor (13 December 2026)

[Sharp long-range prediction from twice the recurrence order](forecast.pdf) · [LaTeX](forecast.tex)

The cited earlier paper proves a point-forecast bound with the same sharp exponent and an algorithm polynomial in the bit length of the forecast date (using an unspecified absolute-base exponential constant). Its exact source is supplied here so that the private-source bibliography link in the newer manuscript does not block the mathematical dependency. The predecessor is a separate written research draft.

## Provenance and checks

The exact PDF and TeX files and Python source are copied from the source revisions recorded in [SOURCE-BLOBS.tsv](SOURCE-BLOBS.tsv). The original sharp checker was freshly executed for the preceding public edition with python-flint 0.9.0: 117 independent Lagrange evaluations, 1,554 ordered root lists including zero roots and collisions, 600 exact complex noisy forecasts, coalescing-mode sharpness tests, and a separate unequal-allowance example all passed. The new default fast checker also completed a fresh replay using the exact pinned source with exit 0: 60 dense-solve comparisons, 16 nearly coincident root solves within the prescribed 2^-48 allowance, 350 cumulative weight checks, 60 stencils, 150 grid requests, 36 end-residue and interval-sum checks, the certified date 2^60 example, and three short interpolation diagnostics. The optional `--large` diagnostic runs were not replayed, and shortened interpolation parameters carry no universal guarantee. [Recorded output](VERIFICATION.txt). This finite evidence is not a completed external proof audit or Lean formalization.

```sh
sha256sum -c SHA256SUMS
python3 -m pip install python-flint==0.9.0
python3 -B sharp_check.py
python3 -B fast_check.py
```
