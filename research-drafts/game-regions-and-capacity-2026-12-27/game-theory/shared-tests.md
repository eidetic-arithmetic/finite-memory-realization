# Removing a common penalty

**Eidetic Arithmetic research programme — Jason Gray and Nick Etz.**

[Eidetic game theory](README.md)

A team is evaluated on several payoffs at once. A verification gives a vector $R$ of rewards and a scalar defect $D$. On the face $D=0$ the team realizes exactly the desired compact convex body $K$. Away from the face one estimate works for each price $\theta$,

$$
\theta\cdot R\le h_K(\theta)+C D,\qquad
h_K(\theta)=\max_{x\in K}\theta\cdot x,\qquad \|\theta\|=1 .
$$

How can we remove the verifier's side condition? Subtracting the defect in one fixed direction fails for prices pointing the other way.

## Theorem

Take rational affine functionals $D,R_1,\ldots,R_d$ of a finite team correlation table. Work in any of the classical shared-randomness, finite tensor or commuting models. Use closures of tables. Suppose $0\le D\le1$ on this model, the image at $D=0$ is $K$, the above inequality holds with finite $C\ge0$, and $h_K(\theta)\ge r>0$ on the unit sphere. Then the **full** image of one rational vector payoff on $k$ disjoint copies of the team is exactly $K$ for every integer $k\ge 1+C/r$. The same construction works for any finite list of models with their own $K,C,r$, taking the largest required $k$.

A common rational interior point can be translated to zero. If the affine hull is proper, use rational coordinates within it and a rational inverse. For $k>1+C/r$, at an exposed supporting hyperplane every copy has zero defect. Quantitatively, if the shortfall of a price is $\epsilon$, **each** copy has defect at most

$$
\epsilon /\big(r-(r+C)/k\big).
$$

The estimate for $k=1$, $C=0$ is unnecessary. With these parameters $R$ already has the required image.

## Proof

Use the payoff
$$
U=\frac1k\sum_{i=1}^k R_i\prod_{j\ne i}(1-D_j),
$$
where subscripts now indicate copies. This is an ordinary affine functional of the joint table. Interpret a product of functionals on disjoint copies by multiplying coefficients and evaluating on joint question and answer tuples, extending constants by normalization. In particular, the expression is **not** a product of numbers evaluated at the marginals. No factorization of the strategy is assumed.

Fix local measurements. Each scalar functional is represented by its score operator, obtained by substituting products of effects for probabilities. A bound true in every state is an operator inequality. This holds in the commuting model because a new vector for the same measurements is allowed, and in the finite tensor model by varying the state on the team's tensor product. In the classical case condition on all random seeds. Thus $0\le D_i\le I$ and $\theta\cdot R_i\le hI+C D_i$, where $h=h_K(\theta)$. Different copies commute. No commutation between $D_i$ and $R_i$ on the same copy is used.

Let $P_s$ be the sum over sets $S$ of size $s$ of
$\prod_{i\in S}D_i\prod_{j\notin S}(I-D_j)$. These are positive and sum to $I$. Multiplying the $i$-th inequality by the positive factor on the other copies gives
$$
\theta\cdot U
\le hP_0+\frac{h+C}{k}P_1
\le hI-\big(r-(r+C)/k\big)(I-P_0).
$$
Every $D_i\le I-P_0$. Taking expectations and then limits proves containment by separation and gives the quantitative assertion. For the converse take independent copies of any witness on the face, using approximating products if necessary. Every coordinate of its reward is preserved. $\square$

## Why the hypotheses matter

* If separate prices use different witnesses for their upper bounds, the argument still works provided the inequalities are universal and use the **same defect and rewards**. If one must change the equations or the payoff with the price, there is no $U$ to install.
* A modulus of order $\sqrt D$ cannot be substituted. At a strictly positive support height the gain $\sqrt D$ on independent copies beats the loss of order $kD$ for small $D$ at every fixed $k$. The [first variation](../separable/one-game.tex#L441) is the step that gets the needed order.
* An operator between zero and one need not come from a zero-one predicate for each question tuple. The conclusion here concerns rational payoffs. If the defect itself is a rejection event, $U$ has a direct interpretation. Choose one team uniformly to earn rewards and require every other team to pass.
* One cannot give all copies' questions to the same players and assume that the factors still commute or that the induced measurements depend only on their own questions. This is where a reduction in the number of players needs a new argument.
