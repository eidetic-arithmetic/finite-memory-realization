# Perfect joint communication with vanishing classical capacities

**Jason Gray and Nick Etz · Eidetic Arithmetic research programme · Research draft of 27 December 2026**

[Read the paper](Perfect-Communication.pdf) · [LaTeX](Perfect-Communication.tex) · [Proof and verification map](VERIFICATION.md) · [Lean entry point](Lean/Audit.lean)

**28 December continuation.** The [independent audit](INDEPENDENT-AUDIT.md) records the checked public and private revisions, the full chain of estimates, the different coding and game models and an [exact alphabet at every length](INDEPENDENT-AUDIT.md#prescribing-an-exact-alphabet) for a switched pair. The 27 December manuscript below remains the historical edition. Work continues on unrestricted joint capacity and the smallest admissible resources. The next test is to isolate the effect of degenerate support forms on the all-length upper bound.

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

The receiver chooses one decoder to apply to the shared register and the selected ports. The paper specifies what every subset recovers from a single common encoding. The dimension lower bound in §7 assumes a particular architecture. The all-length additive gap for unrestricted encoding is open.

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
