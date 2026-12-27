# What the Rényi curve determines for a composite null

**Eidetic Arithmetic research programme — Jason Gray and Nick Etz.**

## Three answers for the same data

Keep the [finite-dimensional setup](Strong-Curve.md#what-the-regularized-anti-divergence-computes)
and let the null be any nonempty compact convex tensor-stable
family $A_n$ of states. Thus $B_n$ consists of subnormalized
comparisons and has a full-rank one-slot member $\tau_0\ge2^{-c}I$.
Use base two. Define

$$
\begin{aligned}
 e_n(r)&=-\frac1n\log
  \max_{0\le T\le I,\ h_n(T)\le 2^{-nr}}
                      \min_{\rho\in A_n}\operatorname{tr}\rho T,\\
 d_n(t)&=\frac1n\log\inf_{\rho\in A_n,\ \sigma\in B_n}
 \|\sigma^{-t/2}\rho\sigma^{-t/2}\|_{1/(1-t)},\\
 d(t)&=\inf_n d_n(t)=\lim_n d_n(t),\qquad
 H^*(r)=\sup_{0<t<1}\{tr-d(t)\}.
\end{aligned}
$$

Here $0<t<1$, $h_n(T)=\max_{\sigma\in B_n}\operatorname{tr}\sigma T$,
and the limit follows by tensoring. We use infinite cost on
support failure. The function $d(t)/t$ is the regularized
sandwiched Rényi divergence of order $1/(1-t)$.

**Theorem.** For every $r\ge0$,

$$
 H^*(r)\le\liminf_n e_n(r)\le\limsup_n e_n(r)\le
 U(r):=\inf_{0<t<1}\max\{r-d(t)/t,\ ct-d(t)\}.              \tag{1}
$$

There are **three** permutation-invariant classical problems
with the **same analytic** $d$, the same regularized relative
entropy $1$, and the same maximally mixed i.i.d. comparison
on four letters ($c=2$). At every $1<r<2$ they respectively have

1. limit $H^*(r)$,
2. limit $U(r)$, with even its lower convex envelope strictly
   above $H^*(r)$,
3. upper limit $U(r)$ and strictly smaller lower limit.

Thus both bounds are attained on the entire curve for the
same data. Smoothness and comparison polar stability together
do not extend the [singleton result](Strong-Curve.md#two-ways-to-get-equality)
to composite nulls. These statements concern the scope of
the lower bound in [Fang and Hayashi, Theorem 32, (191)](https://arxiv.org/html/2508.12901v3#S6).
Their matching upper bound has additional hypotheses including
a singleton i.i.d. null. The examples here need no consistency
of the null sets under taking marginals.

## Proof of the bounds

Write $f_\rho(s)$ for the finite exponent with just the state
$\rho\in A_n$ as null, keeping the whole $B_n$. Minimax on
the effect and the state gives $e_n(r)=\max_{\rho\in A_n}f_\rho(r)$.
The [two spectral decompositions](Strong-Curve.md#a-uniform-finite-bound-by-two-spectral-decompositions)
work for each $\rho$ with the same constants. In particular, for
$v=\lceil cn\rceil+3$ and $\epsilon_n=\log(4v(1+2v))/n$,

$$
 d_n(t)-\epsilon_n\le
   \inf_{\rho\in A_n}\max_{0\le s\le c}\{ts-f_\rho(s)\}
 \le d_n(t).                                             \tag{2}
$$

The exponents are nondecreasing and 1-Lipschitz, vanish at
zero, and have slope one past $c$. Thus one may use all $s\ge0$
in (2). Evaluating at $s=r$ gives the first inequality of (1).
In addition $d$ extends to a nondecreasing $c$-Lipschitz function
on $[0,1]$ by (2), with $d(0)=0$.

For $0\le r\le c$ choose a maximizing null at $r$ and put
$z=e_n(r)$. Its curve is at least $(s-r+z)_+$ up to $r$
and at least $z$ afterwards. The maximum in (2) for this
null is at most

$$
                 \max\{t(r-z),tc-z\}.
$$

Take a subsequence attaining the upper limit and then use every
$t$. This proves the upper bound in (1). For $r\ge c$ the
two bounds coincide at $r-d(1)$ by taking $t\uparrow1$ and
using the Lipschitz bound. In particular (1) gives convergence
there. For $r\le c$ and $z=\limsup_n e_n(r)>0$, choosing
$t=z/(c-r+z)$ by continuity gives the simpler bound

$$
                  H^*(r)\ge\frac{z^2}{c-r+z}.             \tag{3}
$$

This controls the absolute error even when a relative bound
fails. The square is sharp. On four letters restrict the null
to all laws on binary words with mass at least $2^{-n\delta}$
at $0^n$, for $0<\delta<1$. These sets are convex, compact,
tensor stable and permutation invariant. Under uniform comparison
the support and the single atom give
$d(t)=\max\{t,2t-\delta\}$, with the upper bound by mixing
the atom of weight $2^{-n\delta}$ with uniform binary noise.
Testing the support or the atom, and using that same mixture
for the reverse bound, gives $z=\delta$ at $r=1+\delta$.
Here $H^*(r)=\delta^2$.

## The common analytic function

Let $h$ denote binary entropy, $b=1/4$ and $L=h(1/4)/b$. Put

$$
             a(x)=2-h(1/2-x),\qquad 0\le x\le1/2.
$$

At length $n$ let $C_n(x)$ be the binary words of weight at
most $n(1/2-x)$ among all four-letter words. Under the uniform
comparison $Q_n$,

$$
         Q_n(C_n(x))=2^{-n a(x)+O(\log(n+1))}
                  \le 2^{-n a(x)} .                     \tag{4}
$$

The estimate is uniform in $x$ by the type bounds and the
entropy modulus for rounding a frequency by $1/n$.

Define $x_t\in[0,b]$ by
$Lx_t=t(2-a(x_t))$ for $0\le t\le1$. Then

$$
            d(t)=t a(x_t)=2t-Lx_t.                       \tag{5}
$$

Indeed (5) will be the limiting function in all three problems.
The solution increases from $0$ to $b$. It is analytic since
$L+t a'(x_t)>0$. Differentiating gives
$(L+t a'(x_t))x_t'=2-a(x_t)$ and
$(L+t a'(x_t))x_t''=-2a'(x_t)x_t'-t a''(x_t)(x_t')^2$.
Thus $d$ is convex, strictly so in the interior, and its
slopes lie in $[1,2]$. Also $d(t)/t=a(x_t)$ extends analytically
to zero. Each problem below has relative entropy rate one.
The binary support gives the lower bound, and the inequality
of relative entropy with every order above one gives the upper
bound by $t\downarrow0$.

For $1\le r\le 2$ define $y\in[0,b]$ by $r=a(y)+Ly$.
The two terms defining $U$ are $r-a(x_t)$ and $Lx_t$, so

$$
                     U(r)=Ly.                            \tag{6}
$$

For $r\le1$ both bounds are zero. For $r\ge2$ they equal
$r-d(1)$. In between, $U$ is concave since $a(x)+Lx$ is
increasing and convex. Its lower convex envelope is the chord
$Lb(r-1)$ there, continued by $0$ to the left and by $r-d(1)$
to the right. Since $0<Lb<1$, this continuation is convex.
For every $0<t<1$ we have $d(t)>\max\{t,2t-Lb\}$. Therefore
$H^*(r)<Lb(r-1)$ for $1<r<2$. Indeed the maximum for the
piecewise linear comparison is unique at $t=Lb$.

## Attaining the lower bound at every rate

Let $A_n$ consist of binary laws $P$ satisfying, for every $x$
in $[0,1/2]$,

$$
               P(C_n(x))\ge 2^{-nH^*(a(x))}.             \tag{7}
$$

The point mass at $0^n$ is feasible. Convexity, compactness and
permutation invariance are immediate. Taking the same $x$ on
two blocks proves tensor stability, since the two balls concatenate
into the larger ball. Testing $C_n(x)$ at rate $a(x)$ gives
$e_n(a(x))\le H^*(a(x))$ by (4). The same constraint implies
$d_n(t)\ge t a(x)-H^*(a(x))$ by Hölder. Taking the supremum
over $x$ gives $d_n(t)\ge d(t)$ by convexity of (5) and its
slope interval.

For the reverse moment inequality, put $m=\lfloor n/2\rfloor$,
$s_j=2-h(j/n)$ and
$p_j=2^{-nH^*(2-h(\min\{(j+1)/n,1/2\}))}$ for $0\le j\le m$,
with $p_{-1}=0$. Mix the uniform laws on the balls of integer
radii $j$ with weights $p_j-p_{j-1}$. The weights are nonnegative
and sum to one. Each ball of radius $j$ receives at least $p_j$,
which enforces (7) up to the next jump of the radius.
Its uniform law has weighted norm
$\|Q_n^{-t}P_j\|_{1/(1-t)}=Q_n(C_n(1/2-j/n))^{-t}$ in diagonal
notation. By (4), the Lipschitz bound for $H^*$ and the entropy
modulus, each weighted summand has norm at most

$$
            2^{n(ts_j-H^*(s_j))+O(\log(n+1))}
                 \le 2^{n d(t)+O(\log(n+1))}.
$$

Sum the norms. This proves the common limit (5), so (1) and the
tests above give convergence to $H^*$ everywhere.

## Attaining the upper bound at every rate

For $0\le x\le b$ let $K_n(x)$ be the laws supported on $C_n(x)$
with mass at least $2^{-nLx}$ at $0^n$. Take
$A_n=\operatorname{conv}\bigcup_{x\in[0,b]}K_n(x)$.
This is compact since the graph of the constraints is closed.
Tensoring laws with parameters $x_1,x_2$ uses their length-weighted
average. This proves tensor stability, and the constraints are
invariant under permutations.

Each law in $K_n(x)$ has weighted norm at least
$2^{n\max\{t a(x),2t-Lx\}}$ by its support and its atom.
A mixture can be grouped into at most $n+1$ laws of this form.
Indeed for a fixed integer radius the sets are nested and the
largest allowable $x$ for that radius relaxes the atom constraint
the most. One group has weight at least $1/(n+1)$, and diagonal
norms are monotone. Thus the limiting exponent of the minimum
norm is at least $\min_{0\le x\le b}\max\{t a(x),2t-Lx\}=d(t)$.
For the other inequality mix a mass $2^{-nLx_t}$ at zero with
the remaining mass uniform on $C_n(x_t)$ and use (4) and the
triangle inequality. This gives (5).

At rate $1<r<2$ use the same mixture with $y$ from (6).
Any feasible test accepts it with probability at most

$$
               2^{-nLy}+2^{-n(r-a(y))+O(\log(n+1))}.
$$

The two exponents are equal. This gives the lower bound $Ly$
on the limiting exponent, matching the upper bound in (1).

## Losing convergence without changing a single limiting order

Use block lengths $N_1=1$, $N_{i+1}=(N_i+1)^3$. At length $n$
take the convex hull of permutations of all products of laws
from the preceding construction on blocks of these lengths
summing to $n$. These sets are again compact and tensor stable.
They are contained in the preceding null sets and equal them at
$n=N_i$. Subadditivity of the log minimum norm therefore gives
the same limit (5). In detail, Fekete's lemma gives a limit on all lengths, and the subsequence $N_i$ identifies it. At the selected lengths, $e_n(r)\to U(r)$.

Now take $n=(N_i+1)^2$. Every block has length at most $N_i=o(n)$.
For a binary word $w$ let $z(w)=(1/2-|w|/n)_+$ with $|w|$ its
weight. The test

$$
  T(w)=\frac1{n+1}\min\{1,2^{-n(r-a(z(w)))}\}
$$

is zero on other words. Summing over the at most $n+1$ weight
classes shows feasibility by (4), using just binary support
above weight $n/2$.

Consider a product with block lengths $m_j$ and parameters $x_j$
in $[0,b]$. It suffices to consider individual components before
mixing. Put $x=\sum_j m_j x_j/n$. For any $0\le\lambda\le1$ one
can choose a subset $J$ of blocks with

$$
 \frac1n\sum_{j\in J}m_j x_j=\lambda x+o(1),\qquad
 \frac1n\sum_{j\in J}m_j(1/2-x_j)=\lambda(1/2-x)+o(1).
$$

Select independently with probability $\lambda$. Both variances
are at most $N_i/n$, giving errors uniform in all data.
The event that the chosen blocks are all zero has probability
at least $2^{-n(\lambda Lx+o(1))}$. On it,
$z(w)\ge x+\lambda(1/2-x)-o(1)$ by the support constraints
on the remaining blocks. The rejection of nonbinary words
never affects this estimate. Consequently the exponent along
these lengths is at most

$$
 \max_{0\le x\le b}\ \min_{0\le\lambda\le1}
 \{\lambda Lx+[r-a(x+\lambda(1/2-x))]_+\}+o(1).           \tag{8}
$$

The test is common to all products, permutations and mixtures.
The function minimized over $\lambda$ is continuous on a compact
rectangle. For $x<y$ take $\lambda=1$, and for $x>y$ take
$\lambda=0$. Both give strictly less than $Ly$. At $x=y$
take $\lambda<1$ close enough to one that the argument of $a$
gives a value above $r$, possible since $r<2$. This also gives
strictly less than $Ly$. Compactness makes the gap uniform.
This proves nonconvergence at every interior rate.

The [diagnostics](composite_curve_check.py) check the finite
mixtures, tensor inequalities, common test and analytic
inequalities. The proofs above take the limits for all rates.
