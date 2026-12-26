# When finite tables determine a quantum model

**Research draft, released 26 December 2026 (UTC).** Original reversible classification proof checkpoint 26 December 2026 at 00:29:00 UTC, Math commit `5b2938c2107b85d02b7d74e3e2d9a841f418c268`. Exact source snapshot `5d4b23dea4b188169d942820a78c306b69c1e422`. This is a continuation of the two earlier binary one-dependent examples, not an amendment of the original undecidability theorem.

[PDF](reversible.pdf) · [TeX](reversible.tex) · [Exact symbolic checks](reversible_check.py) · [Verification](VERIFICATION.md) · [Source identities](SOURCE-BLOBS.tsv) · [SHA-256 checksums](SHA256SUMS).

The written main theorem treats a stationary one-dependent bit law with a **minimal presentation of rank at least three and reversible updates** (both letter updates invertible and automorphisms of the closed reachable cone; not statistical time reversal).
- Bounded PSD rank of finite past–future tables, bounded-dimensional exact generation at all finite horizons (possibly date-dependent), and existence of one stationary finite-dimensional quantum instrument are equivalent to a single symmetric bilinear form satisfying the normalized Lorentz signature and covariance conditions of Theorem 1.1.
- The form, when it exists, is unique and can be recovered from runs of zeros. The construction allows one Kraus operator per letter and dimension at most 2 raised to the ceiling of (r−1)/2. With the additional **word inverses** promise, failure gives a square-root logarithmic lower bound on middle-date required dimension as horizon increases.
- The classical finite-memory criterion under reversibility is exactly rank at most two. Under the word-inverse promise, the manuscript proves quantitative width requirements and a sharp uniform fixed-map prediction obstruction.
- **Small-bias rigidity:** for the reversible class, bias at most 1/32 forces the quantum criterion to pass. This locates where a possible arbitrarily nearly fair, rank-three nonquantum example must escape the reversible class; it does **not** resolve that unrestricted existence problem or the binary one-dependent undecidability problem.

The two prior public examples remain available: [One skipped bit](../one-bit.pdf) and [One-dependent bits beyond finite quantum memory](../no-qubit.pdf).

## Older comparison: positive dynamics without completely positive realization

[Exact PDF](static.pdf) · [TeX](static.tex). Original research 13 December 2026 at 01:56:35 UTC, commit `f7ceff8a3324305ef80ec3acedbf3d86339c3e75`. This cited earlier dependency deals with one-dependent full-support sources with positive matrix presentations of size 19 and bounded static PSD factorizations. The written result claims the existence question for a finite completely positive replacement is recursively enumerable complete even under that promise; it includes a binary version with fixed finite dependence. This is a distinct promise from the reversible theorem and does not contradict it. It is provided for the specific comparison in the new manuscript; no fresh analytic proof replay is claimed.

Both are research drafts with written mathematical arguments. Fresh exact symbolic regressions exercise the reversible examples; no full proof audit, peer review, Lean verification, or priority audit is claimed.