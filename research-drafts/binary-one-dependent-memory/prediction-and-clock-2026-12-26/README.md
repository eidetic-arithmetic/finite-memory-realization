# Prediction against arbitrary clocks and finite-table widths

**Research draft, Jason Gray and collaborators (assisted by OpenAI Astra, Sol and Luna where attributed in the original manuscripts).** Public archival release: **26 December 2026 UTC**. Exact source snapshot: [14d4cf83792073c86fa94f1c0b28b3d5bb182447](https://github.com/Jason1649/Math/tree/14d4cf83792073c86fa94f1c0b28b3d5bb182447). The original manuscript/source attribution and dates are preserved. The source checkpoints for the new mathematical work are:
- fair-bits.tex: 2026-12-26T00:42:08Z — [e6ec56d86a](https://github.com/Jason1649/Math/commit/e6ec56d86a79913cd88b5de718e350db80eb0be9)
- many-cuts.tex: 2026-12-26T02:30:31Z — [da752506c2](https://github.com/Jason1649/Math/commit/da752506c2ef9e250ff57cfbd4266e35251ddfc2)
- moving-predictions.tex: 2026-12-26T01:11:12Z — [e77b12609a](https://github.com/Jason1649/Math/commit/e77b12609aa40bf671f6e7c5440b57359a858c88)
- date.tex: 2026-12-26T02:30:31Z — [da752506c2](https://github.com/Jason1649/Math/commit/da752506c2ef9e250ff57cfbd4266e35251ddfc2)
- sparse-squares.tex: 2026-12-26T02:36:35Z — [43d8db9cd7](https://github.com/Jason1649/Math/commit/43d8db9cd7e040a0f083dce2d361c0a9ac31f657)

## Results and boundaries

- [The worst quantum prediction error for nearly fair bits](fair-bits.pdf): exact two-branch minimax error with bias parameter (b), fixed CP maps with trace readout and **no** trace-preservation condition on the sum. Rational stationary examples have rank at most 124; the first branch remains sharp in rational one-dependent rank at most 366. Positive-gap examples of rank at most 132 are given. This does not settle nearly fair rank-three nonreversible examples.
- [Predicting nearly fair bits with a changing clock](moving-predictions.pdf) extends the minimax statement to independently date/horizon-dependent positive predictors with one uniform width bound; stationary input rank at most 59,924, one-dependent input rank at most 179,766 in the low-bias range.
- [Many cuts](many-cuts.pdf): exact width vs word-block table criteria and examples separating stationary and clocked realizations, including the size-19 bounded-width decision family.
- [What a quantum clock can hide](date.pdf): exact bounded clocked reproduction of a stationary law that defeats every fixed finite positive model (including quantum models), with rational nearly fair binary or one-dependent variants under their stated specific hypotheses. For a fixed number of unrestricted word slots, finite widths exist but are not bounded uniformly in the number of slots.
- [Sparse squares](sparse-squares.pdf) bounds the latter widths between (c k^{1/18}) and (Ck) and supplies finite witnesses for failure of fixed width. The sharp exponent and the jointly binary one-dependent clock separation remain open.

These are not blanket statements of equality of classical/quantum/positive model classes. Read the precise normalizations and rank/clock promises in each manuscript. Earlier stationary and reversible results remain separate.

## Verification

All six supplied finite scripts freshly passed with their exact source in memory; `moving_predictions_check.py` and `many_cuts_check.py` include both exact assertions and numerical diagnostic subchecks. No fresh Lean, complete independent proof audit or typesetting is claimed. See [VERIFICATION.md](VERIFICATION.md), [SHA256SUMS](SHA256SUMS), and [SOURCE-BLOBS.tsv](SOURCE-BLOBS.tsv). All copied mathematical and computational files have exact Git blob identity with the pinned private source. Prior public versions are retained.
