# Verification receipt — 26 December 2026 UTC

Fresh checks ran from exact supplied source, loaded in memory because the execution environment is read-only. No files in the source were edited. Results below distinguish exact arithmetic assertions from numerical diagnostics in the original scripts. Additional scripts not listed here were preserved but not freshly run. No full specialist proof audit, new Lean replay, or new PDF build.

## fair_bits_check.py — exit 0

```text
Horn zeros span all 15 quadratic tests; scalar range square and sliced germ orders verified
horn: 121 spatial and 365 sliced frequencies; one-dependent rank at most 366; marker rank at most 124; global response range, 127 word states, 35 lag tests, and 5 exact slice comparisons
motzkin: 43 spatial and 131 sliced frequencies; one-dependent rank at most 132; marker rank at most 46; global response range, 127 word states, 35 lag tests, and 5 exact slice comparisons
marker R=8/7: exact stationary rank 7; 11 synchronizes; 255 word states and 24 lag comparisons
Sharp E(b) endpoint balance and cubic deficit verified at three rational rates
```

## many_cuts_check.py — exit 0

```text
Noncommuting two-dimensional trace slice: unique max determinant 7/36 and normalized trace gauge
Clock with nonorthogonal date gauges: 120 exact states, backward effects and cut rank 3
Balanced padding: 7 exact quotient actions at common length 24
Triangle: 168 exact letter/vertex/date transitions, rank 3, and 13 cosine readouts
Rotating qubit: rank-one Choi comparison 480/551<1, and strictly positive residual
Two-sided Choi gauge: trace 115, exact sum of 16 basis readings, upper bound 320
Fourier: exact normalized moment eps/2 on 4-grids at 3, 5, 7 blocks; product-mixture moment and chord checks
Polygon arithmetic: exact square support 7/5 and high-precision checks on 13 convergent pairs
```

## moving_predictions_check.py — exit 0

```text
Horn: ten distinct zero lines, quadratic evaluation rank 10, contact coefficients [Fraction(38, 9), Fraction(204, 49), Fraction(33, 8), Fraction(32, 81), Fraction(368, 25)]
Hessian: 232 root patterns with ranks {8: 165, 9: 55, 10: 12}; rank-eight cases attained
14 angles per block: 29961 frequencies; rank bounds 59924, 179766
17 angles per block: 63241 frequencies; rank bounds 126484, 379446
Sample implicit graph: three centered numeric Hessian checks
Exact dilation margins and low-branch balances at five rates; sample high-branch checks
```

## date_check.py — exit 0

```text
Both slot formulas, positive weight margins, and response Gram identity verified.
101 signed Fourier frequencies; total coefficient mass 673/16.
```

## sparse_chains.py — exit 0

```text
Exact Parseval, Choi domination, and constant-mode inequalities checked.
Direct Fourier fiber averages agree with the 16 diagonal-translation classes.
216 exact calibrated panel readings across the binary and one-dependent examples.
```

## sparse_jets.py — exit 0

```text
108 exact curved-arc jets verified; adapted Wronskian orders [0, 2, 4, 6], norm order 12.
Degree compression checked with a merge caused by a distant internal difference.
Exterior-point inconsistency checked on 25 amplitudes with a 3D contact kernel.
```
