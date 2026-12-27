# Noncommutative Lp embeddings and expected copies

**Research drafts — 27 December 2026.** Jason Gray and Nick Etz; assisted by Astra 6.3 research collaboration. These are three related written manuscripts, not independently certified results or a claim of first-proof priority.

## Papers

1. [An expected copy from an isomorphic embedding of noncommutative Lp spaces above two](injectivity.pdf) ([TeX](injectivity.tex)). For 2<p<∞, uniform upper and lower bounds on all matrix levels are claimed to imply a normal expected copy in a corner of a countable target amplification for a source with separable predual. The scalar version for properly infinite source and target retains that source assumption and may reverse multiplication on a central summand. The distinct broad result (Theorem 1.3) claims that an ordinary real-linear isomorphic Lp embedding into an injective target forces injectivity of the source, with neither complementability nor separability required. The given embedding need not itself be multiplicative.
2. [Recovering matrix structure from subspaces of noncommutative Lp above two](matrix-recovery.pdf) ([TeX](matrix-recovery.tex)). Finite source with separable predual and no type I summand, expected copy up to central reversal in an amplification; an arbitrary finite-source injective-target corollary; common matrix-level bounds for stabilized sources after allowing the opposite algebra. These supporting claims are used by the first manuscript.
3. [Isomorphic embeddings of noncommutative Lp spaces and the flow of weights, without complementability](flow-embeddings.pdf) ([TeX](flow-embeddings.tex)). For hyperfinite pure type III source with separable predual and arbitrary target, the draft claims the same one-way scalar embedding order for every finite positive p≠2, through a normal equivariant Markov map of the flow of weights and an expected corner. A separate corollary excludes any nonzero type III summand from embedding into a semifinite target for those exponents. This is not an unrestricted classification of all von Neumann algebras or arbitrary scalar embeddings.

## Prior work and review boundary

[Gao–Huang–Zhu, Theorem A](https://arxiv.org/abs/2611.40414v2) gives the injective-target implication for 1≤p<2 and the complementary above-two implication for complemented embeddings. Their Theorem B addresses the flow criterion, with the hypotheses stated there. The drafts also cite [Huang–Sukochev](https://arxiv.org/abs/2610.11055v4) and the other references listed in the manuscripts. The uncomplemented above-two implication is the precise comparison here; these citations do not independently establish the new results. No exhaustive literature priority determination has been made.

A targeted reading of the sources and companion dependencies did not isolate a fatal gap, but does not reconstruct the full infinite-dimensional proofs. Priority review and independent specialist review are outstanding. Important audit seams:
- The same stationary map must recover both normal module actions in the original target support corner, including unequal modular frequencies, not merely in an enlarged tensor extension. Then verify the absolute p-convexity decay and analytic continuation in the modular covariance argument.
- Verify matrix-recovery's random-word product coefficient and dual trace concavity step, followed by the finite-source reduction and extension to arbitrary preduals.
- Verify flow-embeddings' retained-part lower bound for p>2 and the refinement of the spectral distribution to an equivariant map uniformly over the claimed exponents.

## Reproducibility and provenance

The principal manuscript commit was `cda5b63dffaf9a7e4da6fdf3c8aa87fe1c53428d` at 05:49:35 UTC on 27 December 2026. Exact exported contents were pinned at private Math revision `6aeb1d28fe85e7976207f8db39e8e11588019026`.

Original dated manuscripts and checkers are in [original/](original/); exact Git blob identities and SHA-256 digests are recorded in [SOURCE-BLOBS.tsv](SOURCE-BLOBS.tsv) and [SHA256SUMS](SHA256SUMS). The historical byline is preserved exactly. The credited TeX changes only the byline and PDF author metadata setting; the credited PDFs add a visible author line in the original title-page whitespace and set the author metadata, preserving the original collaboration acknowledgment. The mathematics, text, other pages, and pixels outside that line are unchanged, as checked by the export script. The PDFs are credit-only overlays, not fresh LaTeX builds.

Three original finite check scripts passed in Python with SymPy and NumPy. See [CHECKS.txt](CHECKS.txt). They test finite identities only, not the modular, martingale, ultraproduct, flow, or infinite-dimensional assertions. No Lean proof or full independent proof audit is claimed.

To replay: from `original/` run `python -B injectivity_check.py`, `python -B matrix_recovery_check.py`, and `python -B flow_embeddings_check.py`.
