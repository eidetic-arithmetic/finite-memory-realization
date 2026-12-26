# The classical cost of adding phases

**Research draft — Jason Gray mathematics programme.** Original manuscript attribution preserved. Public archival release: **26 December 2026 UTC**. Mathematical source checkpoint: [bebc0d0503](https://github.com/Jason1649/Math/commit/bebc0d050325739b3f031c31fe54802a73191748), 2026-12-26 02:44:35 UTC. Exact file snapshot: [1c17c31dc8](https://github.com/Jason1649/Math/tree/1c17c31dc86d8bd8aa60877ddbe7d28ecd139631).

[PDF](phase-width.pdf) · [TeX](phase-width.tex) · [finite checker](phase_width.py)

For every strictly positive trigonometric polynomial $f$, the written theorem gives $d_k(f)=\Theta_f(k^{r_*(f)/2})$ for the worst nonnegative-chain width of $f(x_1+\cdots+x_k)$ at arbitrary finite grids, and the same exponent for the $k$-th root of its nonnegative product-mixture count. The direction count $r_*(f)$ is the least rank allowing a finite sum of **strictly positive** trigonometric polynomials, with possibly different rational directions for each summand. A positive margin is essential: $a+\cos(2\pi x)+\cos(2\pi y)+\cos(2\pi(x+y))$ has width order $\sqrt{k}$ for $a>3$, and order $k$ for $3/2<a\le3$. The manuscript also gives finite-margin approximation and varying-error bounds; exact zero-margin decision in larger rank and sharp varying-error laws remain open.

The phase-source application concerns the specifically constructed binary stationary and one-dependent models; it does not settle nearly fair rank-three nonreversible examples with no finite quantum realization. The exact cited earlier proofs are [Many cuts](../prediction-and-clock-2026-12-26/many-cuts.tex) and [What a quantum clock can hide](../prediction-and-clock-2026-12-26/date.tex) already in this repository.

Fresh finite `python3 -B phase_width.py` (with SymPy) passed. These decision and identity tests are not a complete audit of the product-mixture proof or of stationary transfers, nor a new Lean replay or typeset build. See [verification](VERIFICATION.md), [source blobs](SOURCE-BLOBS.tsv), and [checksums](SHA256SUMS).
