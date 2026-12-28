# Entanglement-breaking branches and perfect joint codes — 28 December 2026 UTC

**Jason Gray and Nick Etz — Eidetic Arithmetic research draft.** [PDF](Hidden-Branches.pdf) · [TeX](Hidden-Branches.tex) · [Exact finite checker](verify_signed_selectors.py).

Source first committed at `63a22c09407fe47dfddae2dca4ec89f7aa13f3a3`; all three exported originals are unchanged on the subsequent checked source revision `ec1fbb78f7cd2fe48cfda4a1d49a9e0a861d85ed`. Original SHA-256 and Git blob identities were checked. Both authors' names appear on the original title source and in the PDF author metadata; prior AI acknowledgments retained. [Source-transfer ledger](HIDDEN-BRANCHES-SOURCES.tsv).

## Statement and scope

For a finite channel pair P,Q with **no individual perfect pair**, suppose a joint perfect code has L words and the channels dominate trace-preserving entanglement-breaking channels with weights p,q in completely positive order. For the uniform code average σ, the draft proves `I(A:B)_σ ≥ pq log₂ L` and thus `C(P⊗Q) ≥ (1+pq) log₂ L` for ordinary unassisted joint capacity. No output flag identifying either entanglement-breaking component is assumed. A mismatched rank-one Kraus event active on different codewords enforces a strict penalty `−log₂(1−w)` whenever the specified product marginal event mass w>0.

For **fixed** 0<p,q<1, the claimed lower bound is the **sharp infimum** even with rectangular perfect counts `L^min(a,c)` prescribed; separate ordinary capacities approach `p log₂ L` and `q log₂ L` respectively. The upper construction uses independent switches and approximating core channels; it does not assert a finite optimizer at that infimum, or an unrestricted obstruction when neither channel has a positive entanglement-breaking component. Block-code versions require the hypotheses on the restricted block channels, not merely absence of perfect pairs at one use. In particular, unrestricted exact ordinary joint equality at `log₂ L` with arbitrarily small individual capacities is still open.

The proof inputs [Exact Endpoint](Exact-Endpoint.tex), especially Lemma 1.1, and [Sharp Communication](Sharp-Communication.tex), especially Theorem 1.2 and Proposition 8.2, exactly match both their cited pinned source blobs and the [previous public snapshot](https://github.com/eidetic-arithmetic/finite-memory-realization/tree/a33f7f2cb199e7567ef2bb33f94d2ad82d6a7e08/research-drafts/vanishing-classical-capacities-2026-12-26/perfect-joint-communication). The [prior conditional-collision correction](../CORRECTION-2026-12-28.md) remains in force for the older converse argument.

## Verification

All three exact transfer hashes match the author's manifest. Fresh independent integer arithmetic replay of all **875** admissible quarter-grid hidden-click laws confirmed the inequalities `joint ≥ p·click_y ≥ p·q`, including correlated background clicks. This checks the finite classical comparison, not the full quantum channel or ordinary capacity proof. The source checker also reports 2,680 projected cuts and finite cycle and rounding checks; only the hidden-click comparison was freshly repeated by this publisher. No fresh Lean build, PDF rebuild, independent end-to-end proof reconstruction or exhaustive literature-priority determination was performed. This release is a dated written research draft.
