# The exceptional rate in the regularized Hoeffding problem

**Eidetic Arithmetic research programme — Jason Gray and Nick Etz.**

## The answer

The two regularizations in [Fang and Hayashi, Definition 10,
Lemma 16 and Remark 17](https://arxiv.org/html/2508.12901v3#S3)
can differ **even when both limits are finite**, all states
commute, the null hypothesis is i.i.d., and the rate lies
strictly between zero and the relative entropy rate. There
is exactly one candidate rate for disagreement. The operational
exponent at that rate also requires a separate case.

Use base two as in the [source, version 3](https://arxiv.org/abs/2508.12901v3).
Let $A_n,B_n$ be nonempty compact convex sets of states on
$\mathcal H^{\otimes n}$ for fixed finite-dimensional $\mathcal H$.
Assume $A_m\otimes A_n\subseteq A_{m+n}$ and similarly for $B$.
Take at least one nonorthogonal pair at length one, as in
Assumption 26 (C4). Write

$$
 D_a(\rho\Vert\sigma)=\frac{\log\operatorname{tr}\rho^a\sigma^{1-a}}{a-1},
 \qquad D_0(\rho\Vert\sigma)=-\log\operatorname{tr}\Pi_\rho\sigma
$$

for $0<a<1$ and the order-zero endpoint, where $\Pi_\rho$ is
the support projection. Use infima over the two sets to define
$D_a(A_n\Vert B_n)$. Put

$$
 d_a=\inf_n n^{-1}D_a(A_n\Vert B_n),\qquad r_0=d_0.
$$

These infima are limits by subadditivity and the nonorthogonal
pair. In particular $\lim_{a\downarrow0}d_a=d_0$ by monotonicity
and testing any fixed pair at any fixed length.

For $r>0$ set

$$
 H_{n,r}=\inf_{\rho\in A_n,\ \sigma\in B_n}
   \sup_{0<a<1}\frac{1-a}{a}\big(D_a(\rho\Vert\sigma)-nr\big),
 \qquad
 G(r)=\sup_{0<a<1}\frac{1-a}{a}(d_a-r).
$$

Here $G(r)$ is $\mathfrak H_r^\infty$ in the paper. The other
regularization is $H_r^\infty=\lim_n H_{n,r}/n$ when it exists.

* If $r>r_0$, this limit exists and equals $G(r)$.
* If $0<r<r_0$, both are infinite.
* At $r=r_0>0$ the [exact support formula](#when-the-rate-equals-the-support-threshold)
  below gives every $H_{n,r}$. The [finite gap](#a-strict-gap-between-two-finite-values)
  and [possible nonexistence of the limit](#when-even-and-odd-lengths-disagree)
  occur here. In all cases $G(r_0)$ is the right limit of
  $H_r^\infty$ as $r\downarrow r_0$.

For the [operational problem](#the-operational-exponent) with
worst-case type-II error **at most** $2^{-nr}$, the optimal
type-I error exponent is infinite for $r\le r_0$ and $G(r)$
for $r>r_0$. The distinction at equality matters even for
a pair of fixed classical product distributions.

## Why a common multiple suffices

Write $f_n(a)=(1-a)(D_a(A_n\Vert B_n)/n-r)/a$.
By [finite minimax, Lemma 13](https://arxiv.org/html/2508.12901v3#S3),
$H_{n,r}/n=\sup_{0<a<1} f_n(a)$. The reverse order is
$G(r)=\sup_{0<a<1}\inf_n f_n(a)$, so $H_{n,r}/n\ge G(r)$.
If $r<r_0$, then $d_a\ge r_0$ proves both quantities infinite.

Suppose $r>r_0$. Fix one pair at length $b$ with
$D_0(\rho\Vert\sigma)/b<r$. Its normalized expression tends
to $-\infty$ as $a\downarrow0$ and has a finite limit as
$a\uparrow1$. This also bounds $G(r)$ from above.
For the other endpoint use the exact reversal identity

$$
 f_n(a)=D_{1-a}(B_n\Vert A_n)/n-(1-a)r/a.
$$

In particular $G(r)\ge \inf_n D_0(B_n\Vert A_n)/n$ by taking
the infimum in the pointwise lower bound from order zero
and then letting $a\uparrow1$. This step requires no continuity
of a regularized divergence at order one.

Take any $u>G(r)$. The pair of length $b$ gives $f_b<u$ near
zero. At one, take a pair with reverse order-zero divergence
per slot below $u$ and use reversal again. At every interior
point some length and some pair give a strict bound below
$u$, which persists on a neighborhood by continuity for that
nonorthogonal pair. These neighborhoods cover $[0,1]$ including
the two endpoint neighborhoods. Select a finite subcover and
take a common multiple $N$ of its lengths. Tensor repetition
gives $f_N(a)\le f_n(a)$ for each selected length $n$ and
every $a$, so $H_{N,r}/N\le u$.

For completeness, $H_{n,r}$ is subadditive by tensoring
pairs and bounding a supremum of a sum. All sufficiently large
lengths have finite $H_{n,r}$. Repeat the strict pair of length
$b$ and pad with fewer than $b$ nonorthogonal one-site pairs.
Order zero adds, hence is strictly below $nr$ eventually.
Thus $H_{n,r}/n$ converges to its infimum (leave a bounded
remainder in the finite range when repeating any fixed block).
This proves equality above $r_0$. Finally $G(r)$ is a
supremum of continuous decreasing affine functions of $r$,
so its right limit equals its value, including at $r_0$.

## When the rate equals the support threshold

For any pair diagonalize $\rho,\sigma$ in bases $u_i,v_j$ with
eigenvalues $p_i,q_j$ respectively. Define two classical laws

$$
  P_{ij}=p_i|\langle u_i,v_j\rangle|^2,\qquad
  Q_{ij}=q_j|\langle u_i,v_j\rangle|^2.
$$

They have the same Petz overlaps as the quantum pair. On the
common support $S$ we have $Q(S)=\operatorname{tr}\Pi_\rho\sigma$.
At $r=r_0$ this mass never exceeds $2^{-nr_0}$. The exact formula is

$$
 H_{n,r_0}=
 \inf_{\substack{\rho\in A_n,\ \sigma\in B_n\\
                 Q(S)=2^{-nr_0}}}D(Q(\cdot\mid S)\Vert P),
$$

with empty infimum infinite. Indeed a strictly smaller mass
gives infinite pairwise supremum at $a\downarrow0$. In the
equality case write $Q'=Q(\cdot\mid S)$. Factoring out
$Q(S)^{1-a}$ in the Petz overlap leaves exactly
$D_{1-a}(Q'\Vert P)$ for the pairwise objective. The supremum
is its order-one limit.

In particular, let $J$ be the set of positive lengths with a
saturating pair. It is closed under addition. If $J$ is empty,
all values are infinite. Otherwise set $g=\gcd J$. Every large
multiple of $g$ belongs to $J$. To see this divide by $g$,
choose a length $b$ and observe that the attained residues
modulo $b$ form a subgroup, necessarily the whole group. Add
copies of $b$ to a representative of each residue. Along the
multiples of $g$, subadditivity now gives convergence of
$H_{n,r_0}/n$ to its finite infimum. Every other length has
infinite value. In particular a finite ordinary limit requires
$g=1$.

## A strict gap between two finite values

Use three classical bits per slot. Let $U=(1/2,1/2)$ and
$V=(3/4,1/4)$. The singleton null is the product of $n$ copies
of $(1,U,U)$, where the first entry is a flag fixed at one.
The alternative always has the last bit i.i.d. $V$, independent
of the others. Partition the slots arbitrarily. Take independent
blocks, choosing one of the following laws on the first two
bits in each block.

1. **Fixed block.** The flag is fair and the second bit has
   law $V$, independently at every slot.
2. **Mixed block.** Draw $t$ uniformly on $[0,1/2]$ once for
   this block. Given $t$, use independent Bernoulli$(t)$ flags
   and independent second bits of law $U$.

Let $B_n$ be the convex hull of these finitely many block laws.
The integral defines **one** law per mixed block. The laws at
individual parameter values are not separately included.
These sets are compact, convex, invariant under permutations,
closed under taking marginals and stable under tensor products.
All alternative states have full support.

On a block of length $m$ the all-one flags have probability
$2^{-m}$ in the first case and $2^{-m}/(m+1)$ in the second,
by integration. Thus $r_0=1$ and the only saturating law is
the all-fixed product. The support formula yields

$$
        H_{n,1}/n=2D(V\Vert U) \qquad\text{at every length}.
$$

At fixed $0<a<1$, the flags and second bits contribute at
least $n$ to $D_a$ by order zero. Taking one mixed block of
size $n$ costs exactly $n+\log(n+1)$ on those bits, since
conditionally on the all-one flags the second bits match the
null. The independent last bits add $nD_a(U\Vert V)$ to either
calculation. Consequently

$$
 d_a=1+D_a(U\Vert V),\qquad
 G(1)=\sup_{0<a<1}D_{1-a}(V\Vert U)=D(V\Vert U).
$$

The same bounds at order one give relative entropy rate
$1+D(U\Vert V)>1$. Hence the two finite values differ by
$D(V\Vert U)>0$ at a strictly positive rate **below** that
threshold. One can also remove the mixed option, in which case
the two regularizations agree and the operational exception
below still occurs.

## When even and odd lengths disagree

Keep only the flag and one payload bit. Use the null $(1,U)$
i.i.d. and independent i.i.d. alternative payload $V$.
Form the convex hull of products on arbitrary partitions
into singles and pairs. Each single flag has probability $1/3$
of a one. On a pair use probabilities $(7,1,1,3)/12$ in
the order $00,01,10,11$. Both marginals are the single law.
The hypotheses above again hold. The largest null-support
mass is $2^{-n}$ at even lengths and $(2/3)2^{-n}$ at odd
lengths. Thus $r_0=1$, and $H_{n,1}/n$ is $D(V\Vert U)$
on even lengths and infinite on odd ones. This illustrates
why the finiteness condition for the subadditive limit in
Remark 12 of the paper matters at the support threshold.

## The operational exponent

Let $\alpha_{n,r}$ be the minimum worst-case probability of
rejecting $A_n$ over effects $0\le T\le I$ satisfying
$\max_{\sigma\in B_n}\operatorname{tr}\sigma T\le2^{-nr}$,
as in [equation (97)](https://arxiv.org/html/2508.12901v3#S4).
Then

$$
 \lim_{n\to\infty}-\frac1n\log\alpha_{n,r}
 =\begin{cases}
       +\infty & 0<r\le r_0,\\
       G(r) & r>r_0.
   \end{cases}
$$

For $r\le r_0$ take the projection onto the span of all null
supports. By finite dimension and convexity it is the support
of a single state in $A_n$, obtained by mixing a finite spanning
list. Its largest type-II error is $2^{-D_0(A_n\Vert B_n)}$
and its type-I error is zero. Thus at $r=r_0$ the upper bound
(111) and equality (112) in
[Theorem 27](https://arxiv.org/html/2508.12901v3#S5)
fail whenever $0<r_0<D^\infty$ and $H_{r_0}^\infty$ is finite.
The all-fixed example alone gives this even with a singleton
i.i.d. hypothesis on each side. The non-strict inequality
in (97) is important.

### Direct bound above the threshold

Fix $0<a<1$ and let
$Q_a=\max_{\rho\in A_n,\sigma\in B_n}\operatorname{tr}\rho^a\sigma^{1-a}$.
For $t>0$, bilinear minimax and the
[quantum Chernoff trace inequality of Audenaert et al.](https://arxiv.org/abs/quant-ph/0610027)
give a common effect with worst-case errors $\alpha,\beta$
satisfying

$$
 \alpha+t\beta
 =\max_{\rho,\sigma}\min_{0\le T\le I}
   \{\operatorname{tr}\rho(I-T)+t\operatorname{tr}\sigma T\}
 \le t^{1-a}Q_a .
$$

Here the two worst cases are independent choices from the sets.
Choosing $t=(2^{nr}Q_a)^{1/a}$ ensures $\beta\le2^{-nr}$
and $\alpha\le2^{-nf_n(a)}$. Take the rate limit and the
supremum in $a$.

### Converse with strict room in the support

Let $r>r_0$ and $\epsilon>0$. There is a pair of states
$\rho,\sigma$ of some length $b$ with

$$
 D_0(\rho\Vert\sigma)<br,\qquad
 H_{b,r}(\rho\Vert\sigma)/b\le G(r)+\epsilon,
$$

where the pairwise expression means the supremum before
minimizing over states. Indeed take a near-minimizing finite
pair using the common-multiple result. Its order-zero value
is at most the allowed budget by finiteness. If necessary
take many repetitions and append one fixed block with strict
order-zero inequality. This makes the inequality strict,
with arbitrarily small extra cost by pairwise subadditivity.

Form $P,Q,S$ from this pair as above. There is a probability
law $W$ on $S$ with

$$
 D(W\Vert Q)<br,\qquad D(W\Vert P)\le H_{b,r}(\rho\Vert\sigma)+b\epsilon.
$$

Indeed minimize $D(W\Vert P)$ on that simplex subject to
$D(W\Vert Q)\le br$. The law $Q(\cdot\mid S)$ is strictly
feasible and positive there. Convex duality with multiplier
$t\ge0$ gives the supremum of

$$
   -(1+t)\log\sum_{x\in S}P(x)^{1/(1+t)}Q(x)^{t/(1+t)}-tbr.
$$

This is the pairwise Hoeffding expression by $a=1/(1+t)$
with the endpoint $t=0$ included by continuity from above.
Mix a minimizer slightly with the strictly feasible law.

Take $k=\lfloor n/b\rfloor$ copies of the block pair and pad
the remainder with a fixed nonorthogonal one-slot pair. These
product states belong to the hypotheses. In their two spectral
bases take the event $C$ of a joint type approximating $W$
on the $k$ blocks, supported on $S$, and fix a single common
outcome on each spare slot. Write $P_n,Q_n$ for the corresponding
classical laws. The multinomial formula gives

$$
 P_n(C)=2^{-kD(W\Vert P)+o(k)},\qquad
 \max_C P_n/Q_n=2^{k(D(W\Vert Q)-D(W\Vert P))+o(k)} .
$$

For any test $T$ with errors $\alpha,\beta$ on this pair,

$$
             P_n(C)\le 2\alpha+2(\max_C P_n/Q_n)\beta .
$$

To see this split each overlap $\langle u_i,v_j\rangle$
using $I-T$ and $T$, and bound its square by twice the sum
of the two squared magnitudes. Weight the first part by $p_i$
and the second by $(\max_C P_n/Q_n)q_j$. Sum over all pairs
after this bound and use $(I-T)^2\le I-T$ and $T^2\le T$.
At $\beta\le2^{-nr}$ the second term is exponentially smaller
than $P_n(C)$ by strict feasibility. The worst-case exponent
is therefore at most $D(W\Vert P)/b\le G(r)+2\epsilon$.
Let $\epsilon$ tend to zero.

[Finite checks](hoeffding_check.py) verify the mixed flag laws,
saturating lengths and the noncommuting overlap estimate.
