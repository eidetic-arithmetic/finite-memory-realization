# Absolute multicast regions and independent Nash selection

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.** Research drafts dated 27 December 2026 UTC. Original source snapshot: 528505190a3273b96715814a7986933d5d4a7eae (27 December 2026, 10:42 UTC). Earlier public editions are preserved.

## Classical channels: complete capacity regions

[Reading PDF](clocks/classical-capacity/regions.pdf) · [LaTeX entry point](clocks/classical-capacity/regions.tex) · [Build script](clocks/classical-capacity/build-regions.sh)

- [Absolute polyhedral inverse theorem](clocks/classical-capacity/absolute-polytopes.tex): a nonempty compact convex downward polytope with any fixed number of independent senders is realizable as a deterministic multicast capacity region exactly when it has a computable dense sequence and its individual ceilings are of the explicit finite-entropy optimization class defined in the manuscript. One table realizes all three error criteria. A wider class with bounded positive price ratios and separated positive generating coordinates is included. This is not a classification of arbitrary closed regions or an exact unicast theorem in absolute units.
- [Universal optimizing faces](clocks/classical-capacity/faces.tex): for each dimension and c.e. oracle a single fixed unicast host table realizes every nonempty compact convex body in the cube effectively closed in that oracle as an affine image of a rational-price optimizing face, with uniformly computable support heights and a separately prescribed c.e. set of finite witnesses. For the halting-set oracle this includes every finite deterministic network region in that dimension. It does not preserve the original table's alphabet or code lengths.
- [All finite and limiting vectors](clocks/classical-capacity/all-contacts.tex): independently prescribed finite witnesses and regions on all coordinate projections; exact integer alphabet condition for perfect vectors. See [attainment](clocks/classical-capacity/attainment.tex) for the computability limits.
- [Binary-visible](clocks/classical-capacity/binary-visible.tex): one visible bit and two hidden bits at the first sender suffice for every left-c.e. degree in multicast sums.

## Games: independent Nash selection

[Reading PDF](game-theory/colored-selection.pdf) · [LaTeX](game-theory/colored-selection.tex) · [Finite rational checks](game-theory/colored_selection_check.py)

One fixed family of **convexified** colored public arrays admits every ordered pair of Medvedev degrees of nonempty Cantor classes effectively closed relative to the halting set, with a sharp additional bound for a specified c.e. oracle computing the public arrays. Both middle games have only the zero report; either player's reduced selection component has its prescribed degree. Fixed rational utilities, endpoint polytopes, and reduced dimensions 15/11. The raw-array convention is different: fixed raw arrays force separate affine equivalences. The game-theoretic model uses tensor closure and commuting strategies and does not assert effective operator recovery, finite-attainment at closure points, a compiler to explicit Bell tables, or classification for every individually specified public family.

## Reproduction and scope

The exact original manuscript files and existing PDFs are preserved. Both source title pages and both delivered PDF author metadata identify Jason Gray and Nick Etz. Original citations and acknowledgments are unchanged. The previous public collection contains the companion [capacity manuscripts](../game-regions-and-capacity-2026-12-27/clocks/classical-capacity/), [support profiles](../game-regions-and-capacity-2026-12-27/arithmetic/support.tex), [local](../game-regions-and-capacity-2026-12-27/clocks/local-profile.tex) and [sum profiles](../game-regions-and-capacity-2026-12-27/clocks/sum-profile.tex), [broadcast](../game-regions-and-capacity-2026-12-27/incidence/broadcast-sum.tex) and [zero-broadcast](../game-regions-and-capacity-2026-12-27/incidence/zero-broadcast.tex), and [game-theoretic prerequisites](../game-regions-and-capacity-2026-12-27/game-theory/). Some source bibliography hyperlinks refer to original research snapshots; their references are retained as provenance, not claims of external publication.

[Source blob manifest](SOURCE-MANIFEST.md) · [Fresh finite replay](REPLAY.txt). The 19 supplied finite checkers ran successfully; this is not an independent reconstruction of the analytic or computability proofs, a fresh PDF rebuild or an end-to-end Lean verification. No priority claim is implied.
