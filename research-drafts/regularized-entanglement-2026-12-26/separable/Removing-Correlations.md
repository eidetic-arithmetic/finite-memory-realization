# Removing correlations by adding separable registers

**Eidetic Arithmetic research programme — Jason Gray and Nick Etz.**

## Product of the marginals

Fix finitely many laboratories and registers $X_1,\ldots,X_k$.
Each register may itself be split across all laboratories.
All dimensions are finite. For a state $\omega$ on the registers
write $\rho_j=\omega_{X_j}$ and $\pi=\bigotimes_j\rho_j$.
Use full separability across the laboratories, grouping all
copies of a laboratory together, and put $E=E_R^\infty$.

**The product is a cheapest coupling of its marginals.** In fact

$$
                  E(\omega)\ \ge\ E(\pi).
$$

For equal register spaces, symmetrize within a copy by a shared
random permutation of the registers. This gives the further bound

$$
 E(\omega)\ \ge\ k E\left(k^{-1}\sum_j\rho_j\right).
$$

Indeed this local randomization cannot increase $E$ on any
number of copies, and $E$ is homogeneous on integer powers.
Thus the coefficient is **one** for the sum of the individual
values when the marginals coincide. For different marginals
the right side of the first inequality retains the full joint
cost of the product, including any [savings from nonadditivity](bipartite.tex#L89).

## A finite comparison of permuted states

For each register fix a real basis of its Hermitian matrices
consisting of product density matrices $A_0,\ldots,A_b$ across
the laboratories. For example use on each local space the
projectors on basis vectors and on normalized sums of two
distinct basis vectors with relative phases $1$ and $i$, taking
tensor products of these local bases. The differences
$D_i=A_i-A_0$, $1\le i\le b$, together with $A_0$ form
another basis. Use a separate such basis at each register.

Expand $\omega-\pi$ in their tensor product. Every nonzero
term contains **at least two** differences. The all-$A_0$
coefficient vanishes by the trace. Taking each one-register
marginal eliminates all terms except the all-$A_0$ term and
the differences on that register alone, whose coefficients
therefore also vanish. Write $C$ for the sum of the absolute
values of the coefficients. At fixed dimensions the basis
gives a uniform finite upper bound for $C$.

For each difference reserve a separate batch of $s$ extra
slots of that register in the separable state

$$
 B_i(s)=\frac1{s+1}\sum_{r=0}^s
             A_i^{\otimes r}\otimes A_0^{\otimes(s-r)} .
$$

Let $\mathcal T$ append all these independent batches and
uniformly permute the $n+b_js$ slots of each register $j$,
independently across registers. The same permutation is
applied at every laboratory holding part of that register.
All these operations are local with shared randomness.

For symmetrization on $s+1$ slots of a single register,

$$
 \operatorname{Sym}(D_i\otimes B_i(s))=
 \frac{A_i^{\otimes(s+1)}-A_0^{\otimes(s+1)}}{s+1}.
$$

The intermediate counts cancel in pairs. The trace norm is
at most $2/(s+1)$. Hence for $s\ge1$,

$$
 \left\|\mathcal T(\omega^{\otimes n})-
         \mathcal T(\pi^{\otimes n})\right\|_1
         \le \frac{4 C n}{(s+1)^2}.
$$

To see this, replace the $n$ copies one at a time. At the
changed position expand $\omega-\pi$ as above. Before the
full permutation average we may average each difference
with its own batch, since those permutations belong to
the full group. These averages act on disjoint slots.
Each of at least two differences gives a factor $2/(s+1)$
in trace norm. All the other states have trace norm one,
and the final average is contractive. Sum the bounds.
This comparison uses no commutation or classicality of
the original state.

## What is lost on forgetting the positions

Put $L_j=\dim X_j$, $N_j=n+b_js$, $L_*=\prod_j L_j^{N_j}$,
and $\epsilon=\|\mathcal T(\omega^{\otimes n})-
\mathcal T(\pi^{\otimes n})\|_1/2$. Then

$$
 E_R(\pi^{\otimes n})-E_R(\omega^{\otimes n})
 \le\sum_j\log\binom{N_j}{n}+\epsilon\log L_*+
 (1+\epsilon)\log(1+\epsilon)-\epsilon\log\epsilon .
$$

Indeed, $E_R(\mathcal T(\omega^{\otimes n}))\le
E_R(\omega^{\otimes n})$ by separability of the added states
and convexity under local permutations. Compare the two
permuted states by [continuity](paired-entropy.tex#L116).

On the product side condition only on the sets of original
positions in the $k$ lists. Discarding the other positions
and reordering then gives $\pi^{\otimes n}$ exactly, since the
original product is invariant under independent permutations.
Thus every conditional state's $E_R$ is at least
$E_R(\pi^{\otimes n})$. Forgetting the sets decreases the
average by at most their Shannon entropy, bounded by the
binomial sum. This is the [mixture inequality](paired-entropy.tex#L130)
for the unregularized quantity. No lower bound for the
correlated side after forgetting positions is needed.

With $s=\lceil n^{2/3}\rceil$ the total loss is
$O_{L_1,\ldots,L_k}(n^{2/3}\log(n+1))$, uniformly in $\omega$.
Division by $n$ and passage to the limit prove the theorem.
The same argument works with any choice
$\sqrt n\ll s=o(n)$ where $\sqrt n/s\to0$.

## An exact formula with only one-register constraints

Write $\bar\rho$ for conjugation in a product basis,
$\xi=\rho\otimes\bar\rho$ and $P(\rho)=E(\xi)$.
Take two lists of $n$ slots and let $\mathcal C_n$ consist
of all joint states whose **average** first-list marginal
is $\rho$ and whose average second-list marginal is $\bar\rho$.
There is no hypothesis on their correlations. Then

$$
 nP(\rho)\ \le\ \min_{\theta\in\mathcal C_n} E_R(\theta)
 \ \le\ E_R(\xi^{\otimes n}).
$$

For the lower bound randomize the positions of the two lists
independently so that the $2n$ marginals equal their respective
averages. Apply the theorem to these $2n$ registers and use
$E_R\ge E$. Here $n$ is fixed when the theorem is applied.
The upper bound tests the independent state. Thus dividing
by $n$ gives the paired cost in the limit. Exactly the same
argument works for any finite list of prescribed averages.

This gives a dual with a single Hermitian matrix $H$ on the
original register. Write $K_n(H)=\sum_{i=1}^n(H_i+\bar H_{i'})$,
with primed indices on the second list, and put

$$
 \Psi_n(H)=\frac1n\sup_{\sigma\in{\rm Sep},\,\sigma>0}
             \log\operatorname{tr}\exp(\log\sigma+K_n(H)).
$$

Then the limit $\Psi(H)$ exists, and

$$
 P(\rho)=\sup_{H=H^\dagger}
             \big(2\operatorname{tr}\rho H-\Psi(H)\big).
$$

Indeed the Gibbs variational formula and optimization over
$\sigma$ give

$$
 n\Psi_n(H)=\max_\theta
       \{\operatorname{tr}\theta K_n(H)-E_R(\theta)\}.
$$

Full-rank comparisons suffice by mixing in the maximally
mixed state with weight tending to zero. Average $\theta$
with its conjugate with the lists exchanged. This preserves
the linear term and cannot increase $E_R$. The two average
marginals are now $\tau,\bar\tau$ for some $\tau$. The preceding
constraint bound gives
$\Psi_n(H)\le\sup_\tau(2\operatorname{tr}\tau H-P(\tau))$.
In the other direction use $(\tau\otimes\bar\tau)^{\otimes n}$
for each fixed $\tau$ and take the lower limit. This proves
convergence and identifies the conjugate function. Finally $P$
is [convex](paired-entropy.tex#L341) and continuous by the
[regularized continuity bound](paired-entropy.tex#L116),
so finite-dimensional convex duality gives the formula,
including at boundary states.

Golden–Thompson and [Nilsson's list inequality](https://certxiv.org/abs/certxiv:2612.00141v2)
give $\Psi_n(H)\le 2\log g(e^H)$, with
$g(Y)=\sqrt{h(Y\otimes\bar Y)}$ and $h$ the separable support
function. The formula isolates an issue in the
[product-test question](../HORIZONS.md#what-quantity-is-the-paired-relative-entropy-measuring).
The exponential here contains $\log\sigma$ **inside** the sum.
Moving the comparison outside gives an inequality in one
direction. The correlation argument by itself gives no
reverse Golden–Thompson inequality.
