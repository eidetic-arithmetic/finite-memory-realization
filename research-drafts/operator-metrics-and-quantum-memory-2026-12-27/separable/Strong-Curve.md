# Strong converses and the convex envelope of the testing curve

**Eidetic Arithmetic research programme — Jason Gray and Nick Etz.**

## What the regularized anti-divergence computes

Consider an i.i.d. null $\rho^{\otimes n}$ and a nonempty compact
convex comparison set $B_n$ of positive operators of trace at most
one on the same finite-dimensional space. Assume
$B_m\otimes B_n\subseteq B_{m+n}$, and let $B_1$ contain a
full-rank member $\tau_0\ge 2^{-c}I$ for some $c>0$. Set

$$
 h_n(X)=\max_{\sigma\in B_n}\operatorname{tr}\sigma X,\qquad
 e_n(r)=-\frac1n\log\max_{\substack{0\le T\le I\\ h_n(T)\le2^{-nr}}}
                            \operatorname{tr}\rho^{\otimes n}T.
$$

Use base two and put $e(r)=\liminf_n e_n(r)$ for $r\ge0$.
The testing problem maximizes the probability of accepting the
true state under an exponential bound on false acceptance.

For $0<t<1$ write $\alpha=1/(1-t)$ and put

$$
 d_n(t)=\frac1n\inf_{\sigma\in B_n}
     \log\|\sigma^{-t/2}\rho^{\otimes n}\sigma^{-t/2}\|_\alpha,
 \qquad d(t)=\inf_n d_n(t)=\lim_n d_n(t).
$$

Here $\|\cdot\|_\alpha$ is the Schatten norm, with the value
infinite on support failure. Thus $d(t)$ is $t$ times the
regularized sandwiched Rényi divergence of order $\alpha$.
The limit follows by tensor closure and subadditivity of $nd_n$.

**Theorem.** The regularized Hoeffding anti-divergence

$$
                  H^*(r)=\sup_{0<t<1}\{tr-d(t)\}
$$

is exactly the **lower closed convex envelope** of $e(r)$.
The [commuting example](#a-strict-gap-at-a-rate-above-relative-entropy)
has a limit at the tested rate and gives $e(r)\ge2H^*(r)>0$,
with strict inequality between $e(r)$ and $H^*(r)$.

If the positive polars are tensor stable, equivalently

$$
         h_{m+n}(X\otimes Y)\le h_m(X)h_n(Y)
                     \quad (X,Y\ge0),
$$

then $e_n(r)$ converges to $H^*(r)$ at **every** rate.
The opposite support inequality already follows by tensoring
comparisons. No differentiability, permutation invariance or
universal comparison state is required.

Compare [Fang and Hayashi, Definition 20 and Theorem 32](https://arxiv.org/html/2508.12901v3#S6)
for the general lower bound and a sufficient condition for
equality. The example separates the general lower bound from
the answer under tensor stability of the states alone. It does
not satisfy their hypotheses for the matching upper bound.
The polar condition used here is the support condition in
[Fang, Fawzi and Fawzi, Assumption 24](https://arxiv.org/html/2411.04035v4).
Their generalized asymptotic equipartition theorem concerns
the threshold at fixed error. Here we compute the rate of
decay of success. The [direct exponent and its exceptional
support rate](Hoeffding.md#the-operational-exponent) use a
different argument.

## A uniform finite bound by two spectral decompositions

Fix $n$, abbreviate $\eta=\rho^{\otimes n}$ and define

$$
 W=\sup_{0\le T\le I,\ T\ne0}
          \frac{\operatorname{tr}\eta T}{h_n(T)^t},
 \qquad
 M=\sup_{X\ge0,\ h_n(X)\le1}\operatorname{tr}\eta X^t .
$$

Write $v=\lceil cn\rceil+3$. Uniformly in $0<t<1$,

$$
  W\le M\le 2^{nd_n(t)}\le 4v M,\qquad M\le (1+2v)W.       \tag{1}
$$

The first inequality uses $T^t\ge T$. For the second fix
$\sigma\in B_n$ with the target in its support. Hölder and
the Araki–Lieb–Thirring inequality give

$$
 \operatorname{tr}\eta X^t
 \le \|\sigma^{-t/2}\eta\sigma^{-t/2}\|_\alpha
         \|\sigma^{t/2}X^t\sigma^{t/2}\|_{1/t}
 \le \|\sigma^{-t/2}\eta\sigma^{-t/2}\|_\alpha
                          (\operatorname{tr}\sigma X)^t.
$$

For the last bound in (1), $W\ge1$ by testing the identity,
and $h_n(X)\le1$ implies $\|X\|_{\rm op}\le2^{cn}$ by using
$\tau_0^{\otimes n}$. Eigenvalues up to one contribute at
most one. In each interval $(2^j,2^{j+1}]$ with $j\ge0$ the
spectral projector $T_j$ satisfies $h_n(T_j)\le2^{-j}$.
The interval therefore contributes at most
$2^{(j+1)t}\operatorname{tr}\eta T_j\le2W$. Sum the intervals.

To prove the remaining inequality define $M_\sigma$ like $M$
using just $\operatorname{tr}\sigma X\le1$.
Then $M=\min_{\sigma\in B_n}M_\sigma$. Indeed apply Sion's
minimax theorem to

$$
         \operatorname{tr}\eta X^t-t\operatorname{tr}\sigma X
$$

over all $X\ge0$ and $\sigma\in B_n$, using operator concavity
and the compact comparison set. Optimizing the scalar multiple
of $X$ turns a ratio supremum $m$ into $(1-t)m^{1/(1-t)}$,
both for a fixed $\sigma$ and after minimizing over $\sigma$.
This formula includes an infinite supremum by passage to the
limit. The minimum exists by lower semicontinuity.

Mix a minimizing comparison equally with $\tau_0^{\otimes n}$
to obtain $\tau\in B_n$. Then $M_\tau\le2^tM$.
Round eigenvalues of $\tau$ up to the nearest power of two,
giving $\tau\le\widehat\tau\le2\tau$ with at most $v$ levels
since $\tau\ge 2^{-cn-1}I$. Pinch $\eta$ in these levels,
obtaining $\eta'$ with $\eta\le v\eta'$ by Cauchy–Schwarz.
The two comparison operators commute, so

$$
 \begin{aligned}
 2^{nd_n(t)}
 &\le \|\tau^{-t/2}\eta\tau^{-t/2}\|_\alpha\\
 &\le 2^t v\|\widehat\tau^{-t/2}\eta'\widehat\tau^{-t/2}\|_\alpha
 \le 2^t v M_\tau .
 \end{aligned}
$$

The last step is scalar Hölder duality in a common eigenbasis
of $\eta'$ and $\widehat\tau$. The diagonal optimizing $X$ has
$\operatorname{tr}\widehat\tau X\le1$, hence is feasible for
$\tau$, and has the same $X^t$ expectation under $\eta$ and
$\eta'$. This finishes (1). Only the rounded spectrum needs few
levels, even if the optimizing comparison has exponentially many.

## Passing to the limit

Scaling effects down shows that $e_n$ is nondecreasing and
1-Lipschitz with $e_n(0)=0$. For $r\ge c$ the effect bound
$T\le I$ is automatic for positive $T$ with $h_n(T)\le2^{-nr}$.
Thus $e_n(r)=e_n(c)+r-c$ there. We have

$$
 \frac1n\log W=\sup_{r\ge0}\{tr-e_n(r)\}
             =\max_{0\le r\le c}\{tr-e_n(r)\}.
$$

For the first equality assign a nonzero effect the rate
$-n^{-1}\log h_n(T)$, and conversely use a maximizing effect
at each prescribed rate. Equation (1) puts this supremum
within $\log(4v(1+2v))/n$ of $d_n(t)$.

It follows that $d(t)=\sup_{r\ge0}\{tr-e(r)\}$.
One inequality follows by fixing $r$ and taking a subsequence
attaining its lower limit. For the other take maximizing rates
along a convergent subsequence in $[0,c]$, replacing them by
their limit using the common Lipschitz bound. The same argument
works for every uniform subsequential limit of $e_n$ on $[0,c]$,
extended with slope one. Such limits exist by compactness.

Extend $e$ and the subsequential limits by zero at negative
rates. Their conjugates are infinite outside $[0,1]$, and
continuous on $[0,1]$ because the supremum there uses only
$[0,c]$. Biconjugation therefore proves the envelope assertion
using just $0<t<1$.

### Two ways to get equality

If the positive polars are tensor stable, product effects give

$$
 (m+n)e_{m+n}\left(\frac{mr+ns}{m+n}\right)
                  \le me_m(r)+ne_n(s).
$$

At fixed rate this gives convergence to the infimum, and
taking lengths in any fixed rational proportion gives convexity
of the limit by continuity. It equals its convex envelope.

Alternatively, suppose $d$ is differentiable on $(0,1)$.
This condition alone, without polar stability, suffices under
the initial hypotheses. For any uniform subsequential limit
$f$ on $[0,c]$ and any $t$ in this interval of orders, every
maximizer of $tr-f(r)$ belongs to $\partial d(t)$ and so equals
$d'(t)$. Thus $f=H^*$ at every such rate. These rates fill an
interval by the intermediate value property, possibly a single
point. At its lower endpoint $H^*=0$, by letting $t\downarrow0$
and using $d(0)=0$. Beyond its upper endpoint $H^*$ has slope
one by taking $t\uparrow1$. Monotonicity below the interval
and the Lipschitz bound above it force $f=H^*$ everywhere.
Every convergent subsequence has this same limit. In particular
a gap can only occur over a nontrivial interval of rates
belonging to a single interior subgradient set.

### Application to the two conjugate lists

Use the [comparison operators](Matching-Tests.md#the-comparison-operators)
with $h_n=g$ on each block. The positive polar condition holds
by the list inequality. With false acceptance at most $2^{-nr}$
the exact decay exponent of true acceptance for matching tests
on the two lists is $2H^*(r/2)$, since both probabilities
are squares. This gives the full curve above the
[threshold](Matching-Tests.md#an-exact-hypothesis-testing-interpretation),
without a smoothness assumption.

For these comparisons $d(t)$ is additive even across different
states for every fixed $t$. Indeed the defining tensor closure
makes it subadditive on products. Tensor the positive tests
in $M$ for the opposite inequality, using multiplicativity
of $g$ across the two systems. The discrepancy in (1) vanishes
after division by the block length on each fixed system.

## A strict gap at a rate above relative entropy

Use a classical alphabet containing $0,1$ and a spare symbol.
The null is i.i.d. uniform on $\{0,1\}$. Fix a positive integer
$k$. For a binary word $x$ of length $m$ and weight $j$, put

$$
                 w(x)=2^{k\max(6m,8j)} .
$$

For each nonempty subset $J$ of the slots require an alternative
probability law $Q$ to satisfy

$$
       \sum_{x\in\{0,1\}^{J}}Q_J(x)w(x)\le1 .
$$

Use all diagonal states satisfying these inequalities. The sets
are compact, convex, permutation invariant, closed under taking
marginals and tensor stable. For the last assertion use
$w(xy)\le w(x)w(y)$, setting $w(\emptyset)=1$.
A full-rank i.i.d. law is allowed by giving the binary symbols
total probability at most $2^{-8k}$. On an alphabet of size
$2^{8k+1}$ this includes the uniform distribution.

For every nonnegative diagonal test $T$ supported on binary
words,

$$
                  h_n(T)=\max_x T(x)/w(x).
$$

The full-set constraint gives the upper bound. For the reverse
bound put mass $1/w(x)$ on the chosen word and the rest on the
constant spare word. Every subset constraint holds because
$w(x_J)\le w(x)$. Tests can be taken diagonal and zero off
the null support by dephasing and truncation. For $M$ this
also follows by operator Jensen for $X^t$ under dephasing.

The relative entropy rate is $6k$. Indeed the total binary mass
is at most $2^{-6kn}$. Conversely put $2^{-n}/w(x)$ on each
binary word and the balance on the spare word. This mixture of
the preceding alternatives gives per-slot cost
$\mathbb E\log w(X)/n\to6k$ by the law of large numbers.

The optimal acceptance probability at rate $r$ is exactly

$$
           \mathbb E\min\{1,2^{-nr}w(X)\}
$$

for a uniformly random binary word $X$. Take $r=6k+1/8$.
The expression inside the expectation is at least $2^{-n/8}$
everywhere and equals it up through weight $3n/4$. The rest
has probability at most $2^{-nD(3/4\Vert1/2)}$ by the binomial
Chernoff bound, with binary relative entropy greater than $1/8$.
Thus $\lim e_n(r)=1/8$.

On the other hand $M=\mathbb E w(X)^t$ by the same support
formula. Bounding a maximum by the sum of its two terms gives

$$
               d(t)=\max\{6kt,\ \log((1+2^{8kt})/2)\}.
$$

Let $u$ be the unique root above one of $u^3-u^2-u-1=0$, so
$9/5<u<2$. The branches cross at
$t_*=(\log u)/(2k)$ since $1+u^4=2u^3$. The slopes there are
$6k$ and $8ku^4/(1+u^4)>7k$. Our rate lies strictly between
these slopes. Consequently

$$
        H^*(6k+1/8)=t_*/8<1/(16k),\qquad
        e(6k+1/8)=1/8 .
$$

The ratio is unbounded as $k$ grows, even on the same
three-symbol alphabet if only full rank is required.
The positive polar condition fails explicitly. On one slot
take tests weighted by $w(0)$ at zero and by $w(1)$ at one.
Their individual supports are one. Their product has support
$2^{2k}$ since $w(01)=2^{12k}$. The [finite checks](strong_curve_check.py)
also verify the subset constraints, the moment calculation
and noncommuting matrix estimates in (1).

## Unbounded ratios within one fixed problem

In the preceding integer family the smallest comparison
eigenvalue can decrease. Even varying the problem is unnecessary.
There is **one** normalized, marginal-closed three-letter
problem with a fixed full-rank comparison and rates $r_j$
decreasing to its relative entropy rate such that
$e(r_j)/H^*(r_j)\to\infty$.

Use the same subset inequalities on binary words, now with
$w(x)=2^{m f(q)}$ for a word of length $m>0$ and fraction $q$
of ones. Let

$$
 c_1=1/4,\quad c_{j+1}=c_j^4,\quad \delta_j=c_j^2,\qquad
 f(q)=1+\sum_{j\ge1}c_j(q-1/2-\delta_j)_+ .
$$

Convexity gives $w(xy)\le w(x)w(y)$. Adding one letter
increases $\log w$ by at least $1-\sum_j c_j>0$ by writing
each hinge before division by the length. Thus the support
formula and optimal test above are unchanged. Since
$f\le2$, the single fixed law $(1/8,1/8,3/4)$ and all its
powers are feasible. One can also use the uniform law on
eight letters.

With $D(q)=D(q\Vert1/2)$ in bits, summing the binomial types
gives actual limits at every rate and order,

$$
 e(r)=\min_{0\le q\le1}\{D(q)+[r-f(q)]_+\},\qquad
 d(t)=\max_{0\le q\le1}\{tf(q)-D(q)\}.                    \tag{2}
$$

Indeed the type probabilities are between $2^{-mD(q)}/(m+1)$
and $2^{-mD(q)}$, and the grids become dense. The relative
entropy rate is one by the same mixture as before. Also
$d(t)/t\to1$ as $t\downarrow0$ since every maximizing $q$
converges to $1/2$.

Put $r_j=1+\delta_j^2$. For $q\le1/2+\delta_j$ only the
later hinges contribute, and their sum is at most
$2\delta_j c_j^4=2\delta_j^3$. For larger $q$, Pinsker gives
$D(q)\ge2\delta_j^2/\ln 2$. Evaluating at the center gives

$$
     (1-2\delta_j)\delta_j^2\le e(r_j)\le\delta_j^2 .
$$

At $q=1/2+2\delta_j$ the gain $f(q)-1$ is at least
$c_j\delta_j$, while $D(q)\le 16\delta_j^2/\ln 2$ by the
chi-squared bound. Taking also the center in (2) gives

$$
 tr_j-d(t)\le\min\{t\delta_j^2,\,
 16\delta_j^2/\ln 2-t(c_j\delta_j-\delta_j^2)\}.
$$

The two lines meet at $t=16\delta_j/(c_j\ln 2)$. Therefore
$0<H^*(r_j)\le16c_j\delta_j^2/\ln 2$. This proves divergence
of the ratio in a single experiment. It is consistent with
the [sharp absolute bound](Composite-Curve.md#proof-of-the-bounds).

## A fixed rate and any common finite initial segment

For a different strengthening, fix any integer $N\ge1$ and
$0<\epsilon<1/8$. Use

$$
 f_\epsilon(q)=1-\epsilon^2+(q-1/2-\epsilon)_+,\qquad
 \log w(x)=\max\{m f_\epsilon(q),\,2\min(m,N)\}.
$$

Both branches are nondecreasing under addition of a letter
and subadditive under concatenation. They are at most $2m$.
Thus the same full-rank law works, and all comparison sets
through length $N$ are independent of $\epsilon$. At large
lengths only the first branch matters. The relative entropy
rate is $1-\epsilon^2$ by the same expectation argument.
Formula (2) gives $e(1)=\epsilon^2$ by Pinsker on the region
$q>1/2+\epsilon$. Testing the center and $1/2+2\epsilon$
as above gives $0<H^*(1)\le16\epsilon^3/\ln 2$. Hence no
ratio bound follows even from the full comparison data for
any prescribed finite initial segment at the common rate one.
