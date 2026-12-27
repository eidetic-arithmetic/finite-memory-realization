# Hidden first-coordinate graph capacity — binary first alphabet

**Jason Gray and Nick Etz · Eidetic Arithmetic research programme · Research draft, 27 December 2026 UTC**

Original mathematical proof engineering and combinatorial verification assisted by Gemini Neon Lead and Flash research scouts. Independently separated from Campaign 05 Front B, [source revision `b71a940e35119edcd0ad578a45dc7c83e4923d1b`](https://github.com/Jason1649/Math/commit/b71a940e35119edcd0ad578a45dc7c83e4923d1b), `research/architecture-of-walls/campaigns/05-gl3-langlands-and-shannon-capacity/REPORT.md` lines 175–213 (B2), source Git blob `d017114824a64e9ae06aab296b213703cb3346ff`. The source checker was `research/architecture-of-walls/campaigns/05-gl3-langlands-and-shannon-capacity/shannon_gadget.py`, blob `74de7cc35147bf1fcec06306a48ceefc3cd8f1e5`. This is a narrow mathematical adaptation of that section, with a separate fresh exact-integer checker. It does not publish Front A (Langlands), other campaign materials, or assert the unconditional weighted-profile extension B1.

## Hidden first alphabet

Let \(G\) be a finite simple graph with \(r\geq1\) vertices, and set \(\alpha_k=\alpha(G^{\boxtimes k})\), with \(\alpha_0=1\). Write \(\Theta(G)=\sup_{k\ge1}\alpha_k^{1/k}\) for graph Shannon capacity. Suppose maps \(f_x:V(G)\to Z\), for \(x\in[q]\), have the property that two distinct vertices are adjacent exactly when their sets of labels \(\{f_x(v):x\in[q]\}\) intersect. Here \(q\ge2\). This is equivalent to a clique edge cover in which each vertex lies in at most \(q\) cliques (unused slots are filled by private singleton labels or repeated labels).

Make a finite deterministic, one-sided interference channel with independent senders. The first letter \(x\in[q]\) is exactly received by receiver 1. Receiver 2 sees \((1,f_x(v))\) on an active second letter \(v\in V(G)\), and \((0,z)\) on a dummy second letter \(z\in[L]\). In particular it does **not** receive \(x\). Messages are independently chosen; a perfect length-\(n\) code has two codebooks \(A \subseteq [q]^n\) and \(B\subseteq(V(G)\sqcup[L])^n\) with no receiver-2 confusions over all pairs.

**Theorem.** For every integer \(L\ge qr-\alpha(G)\) the optimal zero-error message product is
$$
 M_n=q^n\sum_{k=0}^n\binom nk L^{n-k}\alpha_k,
$$
attained by the full first codebook \(A=[q]^n\). Consequently the zero-error sum capacity is
$$C_0=\log_2q + \log_2(L+\Theta(G)).$$

### Proof

When the first codebook is full, for each active set \(S\subseteq[n]\) and fixed dummy word, the receiver-2 supports of distinct active words intersect precisely when the words are adjacent in the strong graph power. Choose a maximum independent set there. Distinct active patterns or dummy labels are themselves disjoint at the output. This gives the stated product.

For an arbitrary nonempty \(E\subseteq[q]^k\), let \(\beta(E)\) be the maximum number of active words whose output sets under \(E\) are pairwise disjoint. It is nonincreasing in \(E\), and \(\beta([q]^k)=\alpha_k\). Define
$$\Phi_b(A)=\sum_{S\subseteq[n]}L^{n-|S|}\beta([q]^b\times\pi_S A),\qquad
H_b(n)=\sum_{k=0}^n\binom nk L^{n-k}\alpha_{b+k}.$$
The upper bound on the second codebook is \(|B|\le\Phi_0(A)\). We show by induction on \(n\), simultaneously for every \(b\), that \(|A|\Phi_b(A)\le q^nH_b(n)\). Equality holds at \(n=0\).

Split \(A\) into first-coordinate sections \(A_x\). Let \(U=\bigcup_x A_x\), \(W=\bigcap_x A_x\), and choose a largest section \(A_*\). Then \(|A_*|\ge|A|/q\) and \(|A|\le(q-1)|U|+|W|\). Terms without the first active coordinate give \(L\Phi_b(U)\). Partition the code words by the active symbol in this first new coordinate and restrict that coordinate to the corresponding index of \(A_*\): the full terms containing it are at most \(r\Phi_b(A_*)\). If \(W\ne\varnothing\), they are also at most \(\Phi_{b+1}(W)\), because all first symbols are available with every word of \(W\). Here free prefixed coordinates commute with the newly active coordinate by relabelling.

Let \(t=|W|/|U|\) and \(h=H_{b+1}(n-1)/H_b(n-1)\). The induction hypothesis gives
$$\frac{|A|\Phi_b(A)}{q^{n-1}H_b(n-1)}
 \le (q-1+t)L+\min\{qr,[(q-1+t)/t]h\},$$
where at \(t=0\) only the first branch of the minimum is used. Supermultiplicativity of the independent-set counts gives \(h\ge\alpha_1\); partitioning by the new vertex gives \(h\le r\).

The right side is at most \(q(L+h)\): if \(h=r\) this follows directly. If \(h<r\), the branches meet at \(t_*=(q-1)h/(qr-h)\). For \(t\le t_*\), the excess of the minimum over \(qh\) is at most \(qr-qh=(qr-h)(1-t_*)\le L(1-t)\). For \(t\ge t_*\) it is \((q-1)(1-t)h/t\le(qr-h)(1-t)\le L(1-t)\). Finally \(q(L+h)H_b(n-1)=qH_b(n)\). This completes the induction.

For the limit, \(\alpha_k\le\Theta(G)^k\) gives the upper exponential bound. For any \(u<\Theta(G)\), choose \(j\) with \(\alpha_j^{1/j}>u\). Supermultiplicativity yields \(\alpha_k\ge c_u u^k\) for all \(k\) (a positive constant absorbs the remainder modulo \(j\)). The binomial sum is therefore between constant multiples of \((L+u)^n\) and \((L+\Theta(G))^n\). Let \(u\) approach the capacity.

## Binary first-coordinate criterion and scope

With \(q=2\) the clique-label condition is precisely membership in the class of line graphs of multigraphs (via the classical clique-cover characterization: label each endpoint of an edge, allowing parallel edges and adding private singleton endpoint labels as needed). Conversely, each vertex with at most two clique labels becomes an edge between those labels. Thus all cycles and all Johnson graphs \(J(m,2)=L(K_m)\) have this binary-first encoding. No exact revealed-alphabet equivalence number for Johnson graphs is needed or claimed here. The first receiver's visible alphabet is binary, **not the second input/output alphabet or the entire channel**.

For a cycle \(C_r\), use labels \(f_0(v)=v\), \(f_1(v)=v+1\pmod r\), so \(L\ge2r-\lfloor r/2\rfloor\). At \(r=5,L=8,n=2\), the formula gives \(M_2=404\); at \(r=7,L=11,n=2\), \(M_2=788\). For the nonlinear first-codebook \(\{000,010,100,111\}\) on three active coordinates, the old revealed-coordinate projection bound would give 25 on \(C_5\), but the actual maximum second codebook is 26; on \(C_3\) the corresponding figures are 3 and 4. The new direct induction is needed.

This gives a smaller exact reduction of graph Shannon capacity on the line-graph class, not a solution of graph Shannon-capacity computability or a reduction from arbitrary graphs to binary-first channels. It concerns **zero-error** coding. The previously published [revealed-first reduction](../clean.tex) applies to arbitrary graphs with possibly larger alphabets. It does not make the hidden-first proof automatic.

## Independent finite checks

Run `python3 -B verify.py` (stdlib only). This fresh checker uses an exact bitset maximum-clique algorithm on the compatibility graph of output sets, not the source's floating-point MILP solver. Every first codebook of length two was included for each named cycle, and the nonlinear active example was solved exactly. It also checks 364,560 rational instances of the induction inequality. See [CHECKS.txt](CHECKS.txt). Finite checks complement the written all-block proof.
