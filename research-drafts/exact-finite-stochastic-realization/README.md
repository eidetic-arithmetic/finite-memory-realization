# Exact finite stochastic realization with single-use comparisons

**Research draft — 22 December 2026.** Jason Gray.

[Read the paper (PDF)](exact-finite-stochastic-realization.pdf) · [Standalone TeX](exact-finite-stochastic-realization.tex) · [Exact finite checks](check_colours.py)

The theorem gives **3, 7, 11, then no finite rival** at budgets of three through six source calls, when the real field contains the observation field but omits at least one target table entry. A call returns one object or a whole triple, and every comparison consumes both occurrences. Rivals may correlate all three outputs and randomize comparisons. The field restriction applies to every source and comparison probability. Four calls allow field-arithmetic prediction of every target test probability, but do not suffice for realization over the observation field with only three states.

This is a written manuscript theorem with exact finite examples. The separate Python/SymPy checker addresses the worked field, positivity, low-order probability, and distinguishing examples, not general lower bounds against arbitrary competing tables. No additional Lean formalization or specialist peer review is claimed. The PDF and LaTeX source are unchanged from the private standalone edition. Its proof sources are A.25 and N.11 (Fourth Morning III) and the finite checker; the source preserves literature citations and the distinction from ordinary identifiability.

Reproduce the document with two `pdflatex exact-finite-stochastic-realization.tex` passes. With SymPy available, run `python3 check_colours.py` using assertions enabled. The checker snapshot is the one cited in the paper (commit `a571507a7743c5925afbfcd26c0bdc25a3ee7447`).

Source snapshot: `5a0e2c706b2da6f1413477364ae533e7dff721fe`; the original standalone manuscript first appeared in commit `58bbc4ba20f3f34f8fdd0aa15b34fe06735d60dd`. Archival source paths appear in the paper.
