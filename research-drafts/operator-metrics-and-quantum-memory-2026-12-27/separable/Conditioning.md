# Conditioning gives the exact strong converse

**Eidetic Arithmetic research programme — Jason Gray and Nick Etz.**

## The statement

Use [the notation of the composite testing problem](Composite-Curve.md#three-answers-for-the-same-data).
Thus $A_n$ consists of states, $B_n$ of positive operators of
trace at most one. Both sequences are nonempty, compact, convex
and closed under tensor products. Some $\tau_0\in B_1$ satisfies
$\tau_0\ge 2^{-c} I$. Use base two. Assume in addition

* **Conditioning of the null.** For $\rho\in A_{p+m+q}$, applying
  a positive effect on the first $p$ slots and tracing out those
  slots and the last $q$ slots leaves, after normalization, a
  member of $A_m$ whenever the outcome has positive probability.
  Empty prefixes and suffixes are allowed.
* **Products of comparison tests.** For $X,Y\ge0$ the support
  functions satisfy $h_{m+n}(X\otimes Y)\le h_m(X)h_n(Y)$,
  where $h_n(T)=\max_{\sigma\in B_n}\operatorname{tr}\sigma T$.

**Theorem.** At every $r\ge0$ the exponent for maximizing worst
null acceptance with comparison acceptance at most $2^{-nr}$ is

$$
   \lim_n e_n(r)=H^*(r)=\sup_{0<t<1}\{tr-d(t)\}.
$$

Here $d(t)$ is $t$ times the regularized minimum sandwiched
Rényi divergence of order $1/(1-t)$. Both hypotheses may be
composite and correlated. No permutation symmetry or smoothness
of the order dependence is required. The [three families with
identical orders](Composite-Curve.md#the-common-analytic-function)
show what can happen without control of the null.

For any block size $1\le m\le n$, put $K=\lfloor n/m\rfloor$,
$\ell=n-Km$, $v=\lceil cm\rceil+3$. A sequential test with
measurements on $m$ slots at a time gives

$$
 0\le e_n(r)-H^*(r)\le
 \frac{\ell c+cm\sqrt K+K\log(8v^2)}{n}.                 \tag{1}
$$

The lower inequality at finite length follows below.
Choosing $m$ of order $n^{1/3}\log^{2/3}(n+1)$ makes the
right hand side $O_c((\log(n+1)/n)^{1/3})$, uniformly in $r$.
In particular an unknown, even correlated, null needs no
single spectral interval with large probability under every
state. The test updates its order as the measured score changes.

## One measurement for a specified order

For a block of length $m$ define

$$
 M_m(t)=\max_{X\ge0,\ h_m(X)\le1}\ \min_{\rho\in A_m}
                         \operatorname{tr}\rho X^t .
$$

The maximization is compact since $X\le2^{cm}I$.
Operator concavity and minimax interchange the two extrema
when $0<t<1$. The [finite norm estimate](Strong-Curve.md#a-uniform-finite-bound-by-two-spectral-decompositions)
for each state gives

$$
          M_m(t)\le 2^{m d_m(t)}\le 4v M_m(t).
$$

Moreover $M_{m+n}\ge M_m M_n$. Tensor the optimizers and use
the comparison product bound. For the lower expectation on a
null state, first condition the second block by the first
positive factor, then apply the marginal condition on the first
block. An effect can always be rescaled before conditioning.
It follows by repetition that

$$
  \frac1m\log M_m(t)\le d(t)\le d_m(t)
       \le \frac1m\log M_m(t)+\frac1m\log(4v).             \tag{2}
$$

Thus every block gives a certified interval for the limiting
orders. Also $e_{m+n}(r)(m+n)\le me_m(r)+ne_n(r)$ by exactly
the same product argument for effects. Since the
[general lower bound](Composite-Curve.md#proof-of-the-bounds)
gives $\liminf e_n(r)\ge H^*(r)$, each $e_n(r)\ge H^*(r)$.

For an optimizing $X$ round eigenvalues below one up to one
and those above one down to the nearest power of two. Write
the rounded matrix as $Y=\sum_z 2^z P_z$. The indices are
integers in $[0,cm]$, with at most $v$ outcomes. Since
$Y\ge X/2$ and $X\ge 2^zP_z$ for $z>0$, we have

$$
 h_m(P_z)\le 2^{-z},\qquad
 \min_{\rho\in A_m}\sum_z 2^{t z}\operatorname{tr}\rho P_z
                  \ge 2^{m d(t)}/(8v).                  \tag{3}
$$

For $z=0$ the first bound is the trace bound on comparisons.
At $t=0$ use $Y=I$. At $t=1$ take the optimizer of the linear
objective by continuity from below, then round. Continuity
of $d$ up to the endpoints follows from
[the finite transform bound](Composite-Curve.md#proof-of-the-bounds).

## Choosing the order from past outcomes

Let $g$ be the lower closed convex envelope of $d$ on $[0,1]$.
It is nondecreasing and $c$-Lipschitz. Indeed $d$ has both
properties, and the affine minorants $0$ and
$d(1)-c(1-t)$ give the endpoint values and bound the slopes
of the envelope. The supremum of $tr-g(t)$ equals $H^*(r)$
by convex duality.

With $k$ blocks left and remaining score target $s\in\mathbb R$,
define

$$
 F_k(s)=\max_{0\le t\le1}\{ts-km g(t)-\lambda t^2\},\qquad
                    \lambda=cm\sqrt K/2 .
$$

Initially $k=K$, $s=nr$. At each step take the unique
maximizing $t$ and measure the projections from (3) on the
next block. Subtract the outcome $z$ from $s$, then continue.
For every outcome,

$$
  F_{k-1}(s-z)
    \le F_k(s)-tz+m g(t)+\frac{(cm)^2}{4\lambda}.        \tag{4}
$$

To see this, moving from $t$ to any $u\in[0,1]$ in the
objective for $F_k$ loses at least $\lambda(u-t)^2$ by
strong concavity, including a maximum on the boundary.
The added term $m g(u)-zu$ differs from its value at $t$
by at most $cm|u-t|$ since the slopes of $mg$ and $z$ lie in
$[0,cm]$. Maximizing the resulting quadratic gives (4).

For any null, conditioned on any history of positive probability,
(3) holds on the next block. Thus

$$
 \mathbb E[2^{-F_{k-1}(s-z)}\mid\text{history}]
 \ge 2^{-F_k(s)}\,2^{-(cm)^2/(4\lambda)}/(8v)
$$

using $d(t)\ge g(t)$. At the end accept with probability
$v^{-K} 2^{-s_+}$. Since $F_0(s)\ge s_+-\lambda$, iterating
the last inequality bounds the negative log of true acceptance by

$$
 F_K(nr)+\lambda+K(cm)^2/(4\lambda)+K\log(8v^2)
       \le nH^*(r)+\ell c+cm\sqrt K+K\log(8v^2).
$$

Here $g\le c$ covers the discarded $\ell$ slots. For false
acceptance, each complete history is a product of its chosen
projections tensored with the identity on those slots. Its
comparison probability is at most $2^{-\sum z}$ by (3) and
the comparison product inequality. The final acceptance factor
is at most $v^{-K}2^{-nr+\sum z}$. Summing at most $v^K$ paths
gives $2^{-nr}$. This proves (1). The comparison family never
needs to be closed under conditioning.

## An exact one-slot answer against a fixed alternative

Suppose $B_n=\{\sigma^{\otimes n}\}$ with $\sigma>0$.
Then for any null satisfying the conditioning hypothesis,

$$
                 d(t)=d_1(t) \qquad (0<t<1).
$$

Indeed by Schatten norm duality and minimax there is a positive
$Z$ with $\|Z\|_{1/t}\le1$ such that
$\min_{\rho\in A_1}\operatorname{tr}\rho\,\sigma^{-t/2}Z\sigma^{-t/2}
=2^{d_1(t)}$. Tensoring $Z$ is dual feasible at every length.
The conditional lower expectation of the positive tensor
product is at least the product of the one-slot minima.
The reverse inequality follows from tensor closure.
Consequently the exponent is the supremum over orders of
the one-slot expression even for entangled null states.

For example fix a compact convex set $C$ of one-slot states.
Take all states on $n$ slots whose conditional state at **each**
slot, after every nonzero-probability effect on its complement,
belongs to $C$. This defines closed convex sets by linear
inequalities using the separating hyperplanes of $C$. They are
closed under conditioning and tensoring. For tensoring, contracting
the effect over the independent second block gives a positive
effect on the remaining slots of the first block, and conversely.
The one-slot set is $C$.

Take $C$ to be the qubit states of Bloch radius at most $1/2$.
The state $\frac12|\Phi^+\rangle\langle\Phi^+|+\frac12 I/4$
belongs to the two-slot null. Its conditional states are the
half-depolarized normalized transposes of the effects. Its
partial transpose has a negative eigenvalue $-1/8$.
For $\sigma=\operatorname{diag}(9/10,1/10)$ a closest null
at every order is $\operatorname{diag}(3/4,1/4)$ by dephasing
and monotonicity of the binary objective up to its minimizer.
Thus this correlated problem has exactly the classical
strong-converse curve of that pair. The [finite checks](conditioning_check.py)
cover the potential, the path accounting, conditional qubit
states and tensor witnesses.
