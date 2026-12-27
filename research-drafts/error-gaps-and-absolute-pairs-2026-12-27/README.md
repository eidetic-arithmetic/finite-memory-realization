# Error gaps and absolute pairs of deterministic capacity regions

**Jason Gray and Nick Etz · Eidetic Arithmetic · 27 December 2026 (UTC) · Research drafts**

Two dated manuscript continuations. Both original PDFs and TeX entry points already name both authors, retain their Codex/Astra and Luna acknowledgments, and identify themselves as research drafts. Original bytes, prior public editions and citations are retained. These are written mathematical claims with finite diagnostic tests, not complete independent proof audits or Lean formalizations.

## Manuscripts

- [Sharp error gaps for deterministic interference (PDF)](erasures.pdf) · [TeX](erasures.tex). Original two-user draft (12:46:54 UTC, source `383fbd7d57bee5725839ecf4ffc42da363e2b717`), extended at 12:55:59 UTC (`c6652e568c59404737bd190bc9227c808e269db6`). Claims the sharp supremum two for vanishing-average-error versus zero-error sum capacity even with a clean first link. For any fixed directed unicast wiring with direct links, its undirected interference graph $G$ gives the sharp factor $\chi_f(G)$, the fractional chromatic number. The asymptotic examples approach a box versus a scaled independence polytope. They are fixed finite tables at every block length for each alphabet parameter, not statements about arbitrary fixed-error networks. The prescribed-projection extension gives any downward-closed collection containing the singletons as the agreeing perfect/average-error projections of one finite table. The stronger additive question in Levi–Vilenchik–Langberg–Effros's [2013 paper](https://arxiv.org/abs/1307.6779) remains open; the manuscript cites their question and erasure/identity family rather than claiming the underlying family is new.
- [Two capacity regions of one deterministic channel (PDF)](paired.pdf) · [TeX](paired.tex). Extended 13:10:55 UTC at `051449be9f1d53b1c2c9033acbd81f29e870995f`. In addition to the translated, bounded-price unicast inverse theorem, the new absolute multicast theorem realizes ordered downward convex compact polytopes (or bodies with the stated positive-coordinate and bounded price-ratio properties) in bits per use, with no additional senders, translation or scaling. They must admit computable dense sequences and share individual ceilings achievable by finite deterministic multicast channels. The required **ceiling-edge condition** is that whenever the larger region allows another positive rate at an attained positive individual ceiling, the smaller region also permits some positive rate for that other user at that ceiling. This is a hypothesis, not a claimed necessity for arbitrary networks. Removing it and eliminating exact singleton-tie overhead are open.

## Proof dependencies and chronology

The original bibliography contains private source links for provenance. Public readers can find the corresponding existing mathematics here, with the older releases left unchanged:

- [Earlier paired region/selector package](../binary-capacity-and-nash-spectra-2026-12-27/README.md), including [selector-codes.tex](../binary-capacity-and-nash-spectra-2026-12-27/clocks/classical-capacity/selector-codes.tex).
- [Absolute region package](../absolute-capacity-and-nash-selection-2026-12-27/README.md), including [regions.tex](../absolute-capacity-and-nash-selection-2026-12-27/clocks/classical-capacity/regions.tex), [prices.tex](../absolute-capacity-and-nash-selection-2026-12-27/clocks/classical-capacity/prices.tex), [charts.tex](../absolute-capacity-and-nash-selection-2026-12-27/clocks/classical-capacity/charts.tex), [recursive.tex](../absolute-capacity-and-nash-selection-2026-12-27/clocks/classical-capacity/recursive.tex), [polytopes.tex](../absolute-capacity-and-nash-selection-2026-12-27/clocks/classical-capacity/polytopes.tex) and [absolute-polytopes.tex](../absolute-capacity-and-nash-selection-2026-12-27/clocks/classical-capacity/absolute-polytopes.tex). These exact blobs match the cited private revision.
- [Classical capacity/game-region package](../game-regions-and-capacity-2026-12-27/README.md): [model.tex](../game-regions-and-capacity-2026-12-27/clocks/classical-capacity/model.tex) and [clean.tex](../game-regions-and-capacity-2026-12-27/clocks/classical-capacity/clean.tex) match the cited earlier files exactly. [capacity.tex](../game-regions-and-capacity-2026-12-27/clocks/classical-capacity/capacity.tex), [local-profile.tex](../game-regions-and-capacity-2026-12-27/clocks/local-profile.tex), [sum-profile.tex](../game-regions-and-capacity-2026-12-27/clocks/sum-profile.tex) and [zero-broadcast.tex](../game-regions-and-capacity-2026-12-27/incidence/zero-broadcast.tex) are the existing public, attribution-only variants of the cited earlier mathematics.
- [O'Keefe's interference-channel manuscript](https://github.com/devinokeefe/information-theory/tree/a3a27e26e59063f78e658ed9d396414795594d3e/papers/interference-channel) is explicitly cited in the paired manuscript; no priority claim over that prior work is implied.

The full 25-file source package includes both complete TeX input closures, exact original PDFs, two build scripts, the three new tests and their original helpers, and the original paired test. Source snapshot: `52a29c14fca93c0aeaef5ff135ef8358aecc6e00` (13:26:54 UTC), original path `research/obstructions-and-realization/clocks/classical-capacity/`. See [SOURCE-BLOBS.tsv](SOURCE-BLOBS.tsv) for exact original Git blob identity and [SHA256SUMS](SHA256SUMS) for content hashes. New drafts already carry coauthorship, so no credit-only derivatives were needed here.

## Verification

Three new source-provided Python checkers were freshly executed unchanged in memory with their exact helper modules. See [REPLAY.txt](REPLAY.txt) for outputs. Tests are finite corroboration only. The two source-provided PDFs were preserved byte-for-byte (and both PDF author metadata fields checked). Full TeX rebuild, independent mathematical proof reconstruction, literature-priority review and Lean verification were not performed in this release.

```sh
sha256sum -c SHA256SUMS
python3 -B check_erasures.py
python3 -B check_erasures_many.py
python3 -B check_paired_absolute.py
./build-erasures.sh
./build-paired.sh
```
