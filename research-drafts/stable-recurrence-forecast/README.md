# Exact prediction for an unknown stable recurrence — research drafts

## Two possible futures of an unknown recurrence (24 December 2026)

[PDF](two-futures.pdf) · [LaTeX](two-futures.tex) · [exact estimator](sharp_forecast.py) · [checker](sharp_check.py)

For an unknown complex recurrence of order at most `m` with all characteristic roots in the closed unit disk, observe `2m` consecutive values with positive error allowances `ε_i`. The proposed written theorem gives the exact minimax absolute error of any nonzero nonnegative weighted sum of future values as the weighted sum of the absolute Lagrange interpolation coefficients for degree `2m−1`, multiplied by the allowances. For the very next value with uniform tolerance `ε`, the radius is `(2^(2m)−1)ε`. Fewer than `2m` observations have unbounded worst-case error in this model.

The key distinction is that a high-order polynomial need not be a legal order-`m` signal: it is a limit of half-differences of two legal signals with simple positive roots. A symmetric residual argument gives an actual center even for complex targets, where half the diameter alone does not suffice. The exact rational estimator needs no bound on amplitude, separation or conditioning, and has bit complexity polynomial in the value of the horizon, not its binary length. Fixed machine precision is not guaranteed to attain the bound.

The result is about deterministic scalar recurrence observations, not stationary stochastic realization, bounded positive amplitudes, or an arbitrary signed sum. For longer blocks the sharp long-range exponent remains `2m−1`, but exact constants for arbitrary phases are open.

## Mathematical predecessor (13 December 2026)

[Sharp long-range prediction from twice the recurrence order](forecast.pdf) · [LaTeX](forecast.tex)

The cited earlier paper proves a point-forecast bound with the same sharp exponent and an algorithm polynomial in the bit length of the forecast date (using an unspecified absolute-base exponential constant). Its exact source is supplied here so that the private-source bibliography link in the newer manuscript does not block the mathematical dependency. The predecessor is a separate written research draft.

## Provenance and checks

The exact PDF and TeX files and Python source are copied from the source revisions recorded in [SOURCE-BLOBS.tsv](SOURCE-BLOBS.tsv). The new checker was freshly executed with python-flint 0.9.0: 117 independent Lagrange evaluations, 1,554 ordered root lists including zero roots and collisions, 600 exact complex noisy forecasts, coalescing-mode sharpness tests, and a separate unequal-allowance example all passed. [Recorded output](VERIFICATION.txt). This finite evidence is not a completed external proof audit or Lean formalization.

```sh
sha256sum -c SHA256SUMS
python3 -m pip install python-flint==0.9.0
python3 -B sharp_check.py
```
