# An exponential price for one more word — research draft

**Dated continuation (26 December 2026 UTC).** The proof and precision continuation were first located in source commit `56f10128fd2ac17cc22ef0c71230fc217ac81f8b` (2026-12-26 05:21:51 UTC). The public package preserves the selected research source at revision `191b2824f37144f0df3b63ff707944ffa0c1eb50`, not a final journal paper or new Lean proof.

- [An exponential price for one more word](source/research/finite-information/one-more-word.md): for any fixed $0<\eta<1$, large even $t$, and $2\le m\le2^t$, a stationary one-dependent hidden Markov law on fourteen letters has all word-list classical widths through $m$ slots at most $Cmt^2$, but a panel of $m+1$ equal-length words has CP width greater than $2^{2t}$. Every next-letter probability lies in $[(1-\eta)/14,(1+\eta)/14]$; the marginal is uniform. The panel lower bound uses the specified matching construction, parity functional, and normalization.
- [How accurate must the extra word be?](source/research/finite-information/precision-at-one-more-word.md): at $\log(1/\epsilon)=o(t)$ the same family admits a stationary normalized quantum predictor of order $m2^{o(t)}$, and relative approximation of every table through $m+1$ slots with that order. For fixed $m$, exponential-precision lower bounds persist. The theorem gives the scale, not a threshold constant. For growing $m$ the converse loses a factor $m$ in the precision exponent; exponential separation at fixed relative error is not established.

The original sources are Markdown manuscripts; there are no original PDFs for these two files at this checkpoint. Consult the prior [Many Cuts manuscript (PDF)](../binary-one-dependent-memory/prediction-and-clock-2026-12-26/many-cuts.pdf) for the word-width criterion. Its exact [LaTeX source](source/research/realization-limits/many-cuts.tex) is included at the linked relative path for reproducibility. The matching experiment is described directly in the new manuscript. The relative link to the working handoff is served by a small public navigation note, not by releasing the private handoff.

## Verification boundary

[Verification record](VERIFICATION.md) · [Source blob and provenance manifest](SOURCE-BLOBS.tsv) · [SHA-256 checksums](SHA256SUMS). The three original checker sources are included; they test finite algebra and path calculations or numeric filter inequalities, not the asymptotic PSD/CP-width lower bound. No fresh full proof audit, Lean replay, or LaTeX rebuild is claimed.

This is a distinct finite word-list separation; it does not answer the rank-three binary, nearly fair, stationary nonquantum question.
