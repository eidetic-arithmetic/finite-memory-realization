# Matching tests on two conjugate lists

**Eidetic Arithmetic research programme — Jason Gray and Nick Etz.**

## An additive quantity for arbitrary states

Fix finitely many laboratories and group like laboratories on
tensor products. Use full separability, $E=E_R^\infty$,
$P(\rho)=E(\rho\otimes\bar\rho)$, the separable support function
$h$ and $g(X)=\sqrt{h(X\otimes\bar X)}$. Use natural logs. Set

$$
 J_g(\rho)=\sup_{X>0}\{\operatorname{tr}\rho\log X-\log g(X)\},
 \qquad F(\rho)=\lim_n\frac1n J_g(\rho^{\otimes n}).
$$

Then $F$ is **fully additive**, strongly superadditive on
correlated registers and nonincreasing on average under
separable instruments. For arbitrary states,

$$
       E(\rho)/2\le F(\rho)\le P(\rho)/2\le E(\rho).
$$

The [product-test question](../HORIZONS.md#what-quantity-is-the-paired-relative-entropy-measuring)
is equivalent to $F=E$ on states locally unitarily equivalent
to their conjugates. Indeed $F(\rho\otimes\bar\rho)=2F(\rho)$
and this paired state is such a state by a local swap.
Conversely $P=2E$ on that class.

We give finite upper and lower bounds for $F$. We also show
that $2F$ is the exact testing exponent when the two lists use
conjugate copies of a single accepting effect, with an
exponential strong converse.

## The comparison operators

On any one block take the compact convex set

$$
 \mathcal K=\operatorname{conv}\left\{
    \sigma^{1/4}B\sigma^{1/4}:
    \sigma=\bigotimes_i\sigma_i,\quad
    \sigma_i\text{ a state},\quad B\ge0,\quad
    \operatorname{tr}B^2\le1\right\}.
$$

There is no product restriction on $B$. All members have trace
at most one by Cauchy–Schwarz. Taking $B=\sigma^{1/2}$ includes
all product states, so $\mathcal K$ contains the separable
states. Tensoring two members gives a member for the combined
block, by tensoring the defining data and distributing mixtures.

For $X\ge0$ we have

$$
 \max_{\tau\in\mathcal K}\operatorname{tr}\tau X
   =\max_{\sigma\ {\rm product}}\|\sigma^{1/4}X\sigma^{1/4}\|_2
   =g(X).
$$

The first equality is Hilbert–Schmidt duality, the second the
[vectorization identity](paired-entropy.tex#L448). By
[Nilsson's list bound](https://certxiv.org/abs/certxiv:2612.00141v2),
$g(\bigotimes_j X_j)=\prod_jg(X_j)$, using product optimizers
in the other direction. Thus on a joint state $\omega$ with
marginals $\rho_j$,

$$
             J_g(\omega)\ge\sum_j J_g(\rho_j)
$$

by using product tests. This gives existence of the regularized
limit by superadditivity, since $J_g$ is bounded above by $E_R$
by measurement.

## Two finite bounds with logarithmic separation

For a normalized state $\eta$ put

$$
          R(\eta)=\min_{\tau\in\mathcal K}D(\eta\Vert\tau).
$$

Use the ordinary formula with $\log\tau$, with no normalization
of the second argument, and infinity on support failure.
If the one-copy Hilbert space has dimension $L$, then

$$
 J_g(\rho^{\otimes n})\le n F(\rho)\le R(\rho^{\otimes n})
 \le J_g(\rho^{\otimes n})+\log\binom{n+L^2-1}{L^2-1}.
$$

Here is the pinching proof (compare the
[separable argument](bipartite.tex#L416)). Scaling $X$ replaces
$-\log g(X)$ in the supremum by $1-g(X)$. Interchange the
supremum and the minimum over $\tau$ by Sion's theorem, using
compact convex $\mathcal K$, concavity of the logarithm and
affinity in $\tau$. This gives

$$
 J_g(\eta)=\min_{\tau\in\mathcal K}
 \sup_{X>0} \big(\operatorname{tr}\eta\log X+
                             1-\operatorname{tr}\tau X\big).
$$

The inner value is at most $D(\eta\Vert\tau)$ by measuring in
the eigenbasis of $X$ and using the scalar variational formula.
Data processing also holds here by normalizing $\tau$ and
adding $-\log\operatorname{tr}\tau$. For $\eta=\rho^{\otimes n}$
average a minimizer over simultaneous slot permutations.
The value cannot increase by convexity. All powers of the
resulting $\tau$ are permutation invariant. They lie in the
span of the symmetrized words in an $L^2$-element operator
basis, of dimension at most the displayed binomial coefficient.
Hence this bounds its number $v$ of distinct eigenvalues.

Pinch $\eta$ in those eigenspaces to obtain $\eta'$. Taking
$X$ diagonal in a joint eigenbasis of $\eta'$ and $\tau$
gives at least $D(\eta'\Vert\tau)$ by scalar optimization,
using limits for zero weights. Finiteness follows for the
chosen $\tau$ by comparison with the maximally mixed state.
The entropy increase under pinching is at most $\log v$,
since it averages $v$ unitaries. Thus

$$
 R(\eta)\le D(\eta\Vert\tau)
          \le D(\eta'\Vert\tau)+\log v\le J_g(\eta)+\log v .
$$

Finally $R$ is subadditive on products by tensor closure.
Consequently its regularization equals that of $J_g$,
and their infimum and supremum bounds give the two inner
inequalities. This proves the finite statement. In particular
$F$ is subadditive on products by $R$, and strongly
superadditive by $J_g$, proving both assertions.

## Instruments and the two bounds by entanglement

For a trace-preserving separable operation $\Phi$,
$g(\Phi^*X)\le g(X)$ by applying $\Phi\otimes\bar\Phi$ to
the doubled comparison. Operator Jensen for $\log$ under the
unital adjoint proves $J_g(\Phi(\rho))\le J_g(\rho)$.

For a flag held at one laboratory, test with $\bigoplus_j X_j$.
Its $g$ value is $\max_j g(X_j)$. Indeed read both flags
in the comparison. Every conditional comparison is separable
and $h(X_j\otimes\bar X_k)\le g(X_j)g(X_k)$ by the list
bound. Matching flags achieve the maximum. Scale each $X_j$
to have $g(X_j)=1$. This gives the lower bound by the average
of the conditional $J_g$ values, and convexity and invariance
under adjoining a pure local register give the upper bound.

Consequently $J_g$ obeys the instrument inequality. Apply it
to $n$ independently flagged copies. On a word having $n_j$
copies of state $\rho_j$, use the lower bound by
$\sum_j J_g(\rho_j^{\otimes n_j})$. Divide by $n$ and average.
The law of large numbers and boundedness per letter give the
lower bound by the average of the conditional $F$ values.
The upper bound for flags follows by convexity of $F$.
This proves the instrument assertion.

Testing on the two lists with $X\otimes\bar X$ gives
$2F\le P$ by measurement. The inequality $P\le2E$ is
subadditivity. Finally $g(\sqrt X)\le\sqrt{h(X)}$ by
Cauchy–Schwarz on the two commuting factors of the doubled
test, whose one-list comparisons are separable. Use $\sqrt X$
in $J_g$ and the [measured formula for $E$](bipartite.tex#L416)
to get $F\ge E/2$. The factor is sharp even on full-rank
bipartite PPT states by the [sign averages](Sign-Averages.md#the-dimension-question).
On [multiplicity-free states](Commutative-Twirls.md#the-formula)
$F=P/2$ already by the first test.

## An exact hypothesis-testing interpretation

Let $0\le T_n\le I$ be one effect on $n$ copies of the original
register. On the two lists use the single accepting effect
$T_n\otimes\bar T_n$. The acceptance probabilities on the
target and the worst separable comparison are respectively

$$
     (\operatorname{tr}\rho^{\otimes n}T_n)^2,\qquad g(T_n)^2.
$$

For every rate below $2F(\rho)$ there are tests with comparison
acceptance at most $e^{-n\,\mathrm{rate}}$ and target acceptance
tending exponentially to one. For every rate above $2F(\rho)$
that comparison bound forces target acceptance exponentially
to zero. The statements concern all sufficiently large $n$.

**Direct part.** Take a block length $b$ and $X>0$ with
$g(X)=1$ for which $2\operatorname{tr}\rho^{\otimes b}\log X/b$
beats the desired rate. Choose $a$ strictly between half the
rate times $b$ and that log expectation. Use the spectral event
$X^{\otimes m}\ge e^{ma}$ with $m=\lfloor n/b\rfloor$,
ignoring spare slots. The finite log outcomes on the target
are independent with mean greater than $a$, giving exponentially
small error by the Chernoff bound. In positive order the effect
is at most $e^{-ma}X^{\otimes m}$ tensored with identities, so
its $g$ is at most $e^{-ma}$ by multiplicativity.

**Converse.** Choose $b$ and full-rank $\tau\in\mathcal K$
on that block with $D(\rho^{\otimes b}\Vert\tau)$ strictly
below half the rate times $b$. This is possible by the finite
bounds, mixing in a little maximally mixed state if needed.
With $\eta=\rho^{\otimes b}$ reduce to $m$ blocks, averaging
the effect over the unused target slots. More precisely,
contract the spare inputs against their product of copies of
$\rho$, obtaining an effect $T$ on the first $mb$ slots. Then

$$
  \operatorname{tr}\eta^{\otimes m}T=\operatorname{tr}\rho^{\otimes n}T_n,
  \qquad
  \operatorname{tr}\tau^{\otimes m}T\le L^b g(T_n).
$$

Indeed on the spares the target is at most $L^b$ times the
normalized identity, which can be tensored onto the comparison.

Here are details of the elementary exponential estimate. Write
$p_i,|i\rangle$ and $q_j,|j'\rangle$ for eigenvalues and bases
of $\eta,\tau$. Under the law $p_i|\langle j'|i\rangle|^2$,
the finite random variable $\log(p_i/q_j)$ on its support
has mean $D(\eta\Vert\tau)$. Choose $a$ between that mean
and half the rate times $b$. In the mixed product bases split
$V=(\eta^{\otimes m})^{1/2}$ entrywise as $V_0+V_1$, keeping
in $V_0$ just entries with product eigenvalues $p\le e^{ma}q$.
Then $\|V_1\|_2^2$ is the upper-tail probability for that
sum of $m$ independent log ratios, exponentially small.

Write $Q_q$ for the spectral projector of $\tau^{\otimes m}$
at $q$. We have $Q_q V_0=Q_q V\,\mathbf1_{\eta^{\otimes m}\le e^{ma}q}$,
of operator norm at most $e^{ma/2}\sqrt q$.
There are only polynomially many distinct $q$ at fixed $b$.
By orthogonality of the ranges, with $v_m$ their number,

$$
  \|(\tau^{\otimes m})^{-1/2}V_0\|_{\rm op}^2\le v_m e^{ma}.
$$

Thus

$$
 \sqrt{\operatorname{tr}\eta^{\otimes m}T}
 \le\|\sqrt T V_0\|_2+\|V_1\|_2
 \le \sqrt{v_m e^{ma}L^b g(T_n)}+\|V_1\|_2 .
$$

Both terms are exponentially small, proving the claim.

Allowing an arbitrary joint accepting effect instead gives
exponent $P(\rho)$. The same proof applies with the paired
state as the one-copy state and the separable comparison set
in place of $\mathcal K$, using the measured formula for $E$.
The remaining equality question is exactly whether the joint
effect improves this exponent.
