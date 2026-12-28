# Perfect joint communication with vanishing classical capacities

**Jason Gray and Nick Etz · Eidetic Arithmetic research programme · 28 December 2026**

[All-length paper](Sharp-Communication.pdf) · [LaTeX](Sharp-Communication.tex) · [Verification](VERIFICATION-SHARP.md) · [Independent audit and literature](INDEPENDENT-AUDIT.md) · [Historical consolidation](Perfect-Communication.pdf)

**[Correction](Sharp-Communication.tex#L1102) to the earlier joint converses.** The weighted trace in the old conditional collision calculation needs an inverse square root on each side. The [counterexample and replacement](INDEPENDENT-AUDIT.md#correction-to-the-conditional-collision-comparison) apply to the old audit, Bell converse, consolidated paper and first private all-length drafts. The entropy conclusions survive. The historical sources below keep their original bytes.

The new family sends $m=b-2\log b-O(\log\log b)$ bits with certainty in one use. At **every** block length, unrestricted Holevo information is at most $m+O(1/\log b)$ bits per use, even for entanglement across all inputs. The individual ordinary capacities vanish. The new bound uses $O(b^3\log^8 b)$ qubits per system. The earlier affine-plane construction has a smaller logarithmic factor. The all-length additive gap for that specific pair remains open.

| Question | Proof in the all-length paper |
| --- | --- |
| How close is an exact code to ordinary capacity? | [Theorem 1.1](Sharp-Communication.tex#L101) and [Theorem 7.1](Sharp-Communication.tex#L929) bound the joint deficit using the actual reference dimension and a tensor-power argument. |
| When can one sample a small part of a large quantum memory? | [Lemma 5.2](Sharp-Communication.tex#L653) uses disjoint memories and commuting auxiliary tests. [Equation (16)](Sharp-Communication.tex#L1090) works for negative conditional entropy. |
| How can one control every principal kernel of a partially specified alternating form? | [Theorem 6.1](Sharp-Communication.tex#L721) uses at most four successive restrictions of the graph of free entries. [The triangle obstruction](Sharp-Communication.tex#L1130) explains the change of construction. |
| Which alphabet is exact? | [Proposition 3.1](Sharp-Communication.tex#L385) gives Bell mixtures and their optimal success. [Proposition 8.1](Sharp-Communication.tex#L1183) prescribes any finite alphabet including two for modified channels. |
| Can one also prescribe the ordinary capacity? | [Theorem 1.2](Sharp-Communication.tex#L132) gives the exact rectangular count $L^{\min(a,c)}$, zero separate zero-error capacities, and joint ordinary capacity equal to any $R>\log L$ or arbitrarily close to $\log L$. [Group sampling](Sharp-Communication.tex#L1263), [Flag construction](Sharp-Communication.tex#L1458), [Rate choice](Sharp-Communication.tex#L1610). |
| Can the same pair send classical labels carrying quantum data? | [Theorem 1.3](Sharp-Communication.tex#L162) admits every one-use list $\sum_i d_i^2\le L$ and bounds the log of that sum at every length to within $\delta$ bits per use. For $\delta<\log(1+1/L)$ the one-use criterion is exact. [Lemma 11.1](Sharp-Communication.tex#L2049), [Hybrid decoder](Sharp-Communication.tex#L2076), [Individual obstruction](Sharp-Communication.tex#L2150), [Finite-error converse](Sharp-Communication.tex#L2246), [Growing alphabets](Sharp-Communication.tex#L2280). |
| How large must the physical systems be? | [Theorem 10.1](Sharp-Communication.tex#L1677) gives input and Schmidt rank bounds of order $1/\delta$ and output and environment bounds of order $1/\sqrt{\delta}$ for capacity at most $\delta$. At most one pure codeword can evade the rank bound. |
| What if only the separate zero-error capacities must vanish? | [Theorem 10.2](Sharp-Communication.tex#L1764) attains the minimum inputs $(4,4)$ for a perfect classical bit. [Theorem 10.3](Sharp-Communication.tex#L1860) attains $(4,5)$ for an unknown qubit. Both use the minimum environment dimensions $(3,3)$. |
| Where are the original estimates? | [Appendix A](Sharp-Communication.tex#L2337) reconstructs both extraction bounds and the chain of conditioning. [Sections 3–4](Sharp-Communication.tex#L333) give restoration and the separate noise proof. |

The [audit checkpoint](https://github.com/Jason1649/Math/commit/28ef739f8f9cfe538f202afb5fc71d7b3ee02958) gives pins, comparisons with Wang and the distinction from independent encoders, binary actions and strategy regions. The new TeX compiles in three passes using the command below with `Sharp-Communication.tex`, `-output-directory=.build` and `SOURCE_DATE_EPOCH=1798416000 FORCE_SOURCE_DATE=1`. The [first all-length checkpoint](https://github.com/Jason1649/Math/commit/b22b8ecb7d3ffe317f5147599069fd795505486c) used a three-dimensional geometry. The smaller construction now uses early and late signs on a plane. Run `python3 -B verify_sharp.py` for exact tests of the Schur recurrence, rank laws, incidence and Gram sums. The [near-cubic checkpoint](https://github.com/Jason1649/Math/commit/4e26c87d7dda86a384d68edce9b813999bb13af7) gives the reduced size and finite checks. The [alphabet checkpoint](https://github.com/Jason1649/Math/commit/a1162e11ceec7c20befe35300e8eaa34863c0c15) proves the exact rectangular law. Run `python3 -B verify_minima.py` for the 48 window identities, the positive specialization and both transitivity witnesses. The [dimension checkpoint](https://github.com/Jason1649/Math/commit/28a7d5cff170c9f6f0ba7624aba4b605461ab004) includes the full polynomial construction. `bash verify-sharp.sh` now checks the alphabet argument and thinning over commuting projections. The [first formal checkpoint](https://github.com/Jason1649/Math/commit/4e5e1abe00bd7a1554110c456e42ee903668b40b) adds the standard-library supplement. `bash verify-formal.sh` checks the Mathlib Gram norm, support count, finite sums and tensor-power argument. The [Gram checkpoint](https://github.com/Jason1649/Math/commit/73e496bace11bf6eda30f34c2908ba8ab51ea65d) verifies the operator and scalar reductions. Run `python3 -B verify_collision.py` for the counterexample and 360 exact branch tests. The [repaired statement](https://github.com/Jason1649/Math/commit/aca0da80fb28ad3009c8a7dbf82ae9c6f3a86545) now has Lean proofs of the spectral, flag and noncommuting trace calculations. The [matrix checkpoint](https://github.com/Jason1649/Math/commit/573319992feeab09ac6aa259b58f4152eb54e9e3) includes fresh proofs of both entropy comparisons and the counterexample. The new row and column construction gives a classical and quantum rate region within an additive error of the line $R_{\rm cl}+2R_{\rm qu}=\log L$ for $L$ square. It is a separate pair from the exact rectangular construction. The [hybrid checkpoint](https://github.com/Jason1649/Math/commit/16eb78665902f3ff270b0eb02a4004adb67605cb) includes the exact transmission test. `python3 -B verify_hybrid.py` checks the decoder and finite sampling examples. The row and column converse is replayed in [PJCGrid](Formal/PJCGrid.lean). The [grid checkpoint](https://github.com/Jason1649/Math/commit/b6ddf2c6cf95ec517c5639a6934b3dbb471d0fd3) includes sampling and the finite hybrid tests. [PJCDirections](Formal/PJCDirections.lean) and [PJCDrift](Formal/PJCDrift.lean) check the five-point and path probability arguments. The [geometry checkpoint](https://github.com/Jason1649/Math/commit/48e482fe5bb487d6cb40c235f17edff01676056d) includes both proofs. [PJCKernel](Formal/PJCKernel.lean) and [PJCSchur](Formal/PJCSchur.lean) now check the deterministic descent and the alternating extension. The next steps concern the finite probability bounds and the remaining endpoint questions. The historical formalization covers only the components listed in its own map.

## The 27 December edition

[Read the paper](Perfect-Communication.pdf) · [LaTeX](Perfect-Communication.tex) · [Proof and verification map](VERIFICATION.md) · [Lean entry point](Lean/Audit.lean)

Two channels can have arbitrarily small individual **unassisted classical capacities** while a single use of their product delivers an arbitrarily long message with **exactly zero error**. The sender entangles the two inputs locally. There is no entanglement shared in advance with the receiver.

The construction puts the same word in every check block. The first channel chooses a random affine line. The second supplies a visible prefix from which the receiver can compute and cancel the entire error on the selected check block. The capacity proof has a different task. It must bound every input to arbitrarily many uses, including encodings entangled across uses. The first channel uses incompatible measurements with disjoint side registers. The second uses a bound on the sum of squared Pauli coefficients.

## What is proved

| Result | Location |
| --- | --- |
| One use sends $b-2\log b-O(\log\log b)$ bits perfectly with $O(b^3\log^4 b)$ qubits per system. Both ordinary capacities are $O(1/\log b)$. | Theorem 1.1 and §§3–5 |
| Unrestricted Holevo information is within $o(1)$ total bits of the code on growing blocks. A separate noise choice gives an $O(\sqrt{\log b})$ regularized gap. | Theorems 6.1–6.2 |
| Rank-one cross pairings require at least $b(b+1)/M$ bits of first-channel capacity for $M\ge2b$ distinct targets. | Theorem 7.1 |
| Separate variants impose zero individual zero-error capacity at every length, carry an unknown quantum state exactly, or do both. | Theorem 8.1 |
| One common output permits exact recovery of overlapping quantum factors. The whole first channel and the common channel can both have vanishing capacity with exponentially many alternative decoders. | Theorem 9.1 and Corollary 9.3 |
| An antidegradable channel (one admitting a two-output extension with both marginals equal to itself) cannot pair with a PPT channel to transmit a qubit exactly at any finite block length. | Theorem 9.4 and Corollary 9.6 |

The receiver chooses one decoder to apply to the shared register and the selected ports. The paper specifies what every subset recovers from a single common encoding. The dimension lower bound in §7 assumes a particular architecture. The open all-length question for this version concerns its particular affine-plane channels.

## Provenance and verification

This self-contained paper consolidates results from the [dated collection](https://github.com/eidetic-arithmetic/finite-memory-realization/tree/6bcf86dbb8180a7768e0d269c99f0bc5a1e96e88/research-drafts/vanishing-classical-capacities-2026-12-26). It gives a shorter linear-noise converse, a stronger size lower bound and new resource estimates for shared outputs. Section 2 separates what follows from the two constructions of Wang. No exhaustive priority claim is made.

Lean checks specific algebraic and combinatorial parts. The capacity theorem still relies on written quantum-information arguments. Section 10 and [VERIFICATION.md](VERIFICATION.md) identify the boundary. Research and formalization were assisted by OpenAI Astra and Codex.

From this directory, using Lean 4.36.0 with its bundled standard library, Python 3.10 or later, and a TeX distribution with Latin Modern, run

```sh
sha256sum -c SHA256SUMS
bash verify.sh
python3 -B verify.py
pdflatex -halt-on-error -interaction=nonstopmode Perfect-Communication.tex
pdflatex -halt-on-error -interaction=nonstopmode Perfect-Communication.tex
pdflatex -halt-on-error -interaction=nonstopmode Perfect-Communication.tex
```

The checksum manifest covers the distributed bytes. A local PDF rebuild can differ through timestamps, fonts or the TeX distribution. The source is standalone and has an embedded bibliography.
