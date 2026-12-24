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

The proof reduces connected equality tests to trees with exact sample and degree capacity, eliminates diffuse rival mass by positive weight coefficient comparison, recovers within-weight-group distributions by Vandermonde inversion, and uses rotations of positive within-call binary laws for lower bounds. The final section shows that rank data alone cannot distinguish all individual prediction horizons. Sharp stability under inexact observations remains open.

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
