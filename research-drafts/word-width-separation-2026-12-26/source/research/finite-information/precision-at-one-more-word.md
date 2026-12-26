# How accurate must the extra word be?

## The precision scale

Consider the [14-letter law](one-more-word.md#one-stationary-source) indexed by $t,m$, with $\rho=1/2$. Write $B=kt/2$, $h=\sum_p U_p\in\{1,\dots,B\}$ and $S=h-1/2$. A read splits mass in proportions $S/B$ and $1-S/B$, in one order or the other. Fix $0<\epsilon\le1/4$ with $\log(1/\epsilon)=o(t)$.

**Theorem.** There is a stationary, normalized quantum instrument of order
$$
        m\,\mathrm{poly}(t)\exp\!\left(O\left(d\log(1+t/d)\right)\right)
                 =m\,2^{o(t)},\qquad d=\sqrt{t\log(1/\epsilon)},
$$
whose conditional probabilities after **every** history are within relative error $\epsilon$ of the source. Its law is itself one-dependent. Also **every** table of at most $m+1$ arbitrary words admits an entrywise relative $\epsilon$ approximation by CP factors of this order. These last factors may use the slot boundaries.

Conversely, for **fixed** $m$ there is $C_m>0$ such that at relative error $2^{-C_m t}$ the equal-length word experiment still requires order greater than $2^{2t}$. So does uniform relative prediction to that accuracy, even if one increases $C_m$ to pay for taking products. Thus on these sources an exponential dimension lower bound for fixed $m$ requires exponentially fine relative precision. The estimates locate the scale, not the threshold constant.

## A polynomial that respects both probabilities

Take an integer $r=\lceil C\log(1/\epsilon)\rceil=o(B)$ for a sufficiently large absolute $C$. We construct a polynomial $g$ of degree $O(\sqrt{Br})$ with
$$
 0\le g(x)\le B\quad(0\le x\le B),\qquad
 0\le g(h)-(h-1/2)\le\epsilon/16\quad(1\le h\le B,\ h\text{ integral}).
 \tag{1}
$$
Use $a_j=2^j r$ through the largest $a_J\le B/2$, $n_j=\lceil 3r\sqrt{B/a_j}\rceil$ and the Chebyshev polynomial $T_n$. Put
$$
 P(x)=\prod_{\ell=1}^r(1-x/\ell)
       \prod_{j=0}^J
       \frac{T_{n_j}((B+a_j-2x)/(B-a_j))}
            {T_{n_j}((B+a_j)/(B-a_j))},
 \qquad
 g(x)=x-\tfrac12+\tfrac12(P(x)/P(1/2))^2 .
$$
The degree bound follows by a geometric sum. Every Chebyshev factor has modulus at most one on $[0,B]$. On $[a_j,B]$ its modulus is at most $2e^{-6r}$, by $\operatorname{arcosh}((B+a_j)/(B-a_j))=2\operatorname{artanh}\sqrt{a_j/B}$. For $x\ge r$ take the last scale $a_j\le x$. Then $x\le4a_j$, the first product is bounded in modulus by $(ex/r)^r$ and
$$
 |P(x)|\le(4e\,2^j)^r(2e^{-6r})^{j+1}\le e^{-2r}.
$$

On $[0,1/2]$ all factors are positive and decreasing. The first product at $1/2$ is $\binom{2r}r/4^r\gtrsim r^{-1/2}$. Each Chebyshev factor has absolute logarithmic derivative at most $n_j/\sqrt{(a_j-x)(B-x)}$ there, by differentiating the hyperbolic cosine. The sum of these bounds is $O(\sum_j r/a_j)=O(1)$. Hence $P(1/2)\gtrsim r^{-1/2}$. On $[0,r]$ the first product has modulus at most one. Indeed if $l=\lfloor x\rfloor$ then the first $l$ absolute numerator factors in $\big(\prod_{i=1}^r(i-x)\big)/r!$ multiply to at most $l!$, the others to at most $(r-l)!$.

Consequently $g\ge0$ even below $1/2$ and $g\le O(r)<B$ through $r$ for all large $B$. At the positive integers up to $r$ the correction is zero. Above $r$ it is $O(r e^{-4r})\le\epsilon/16$. This proves (1), including the upper bound at $B$.

## From the polynomial to a stationary instrument

Replace $S$ by $g(h)$ in the [source](one-more-word.md#one-stationary-source). The same signed construction proves stationarity and one-dependence. We will realize the new law with a small CP instrument.

Each of $g,B-g$ is a sum of squares of real polynomials times factors from $1,x,B-x,x(B-x)$, with degrees of the terms bounded by its degree. To see this, factor over the reals. Interior roots have even multiplicity, irreducible monic quadratics are sums of squares and linear factors of fixed sign can be oriented as nonnegative combinations of $1,x$ or $1,B-x$. Multiply and absorb even powers into squares. On the bits $U_p$, the factors $x$ and $B-x$ become sums of the squares of $U_p$ and $1-U_p$. Thus each read weight is a sum of squared amplitudes, each amplitude a polynomial in those bits of degree $D=O(\sqrt{Br})$.

Here are explicit registers for computing those amplitudes in word factors. For every subset of at most $D$ labels retain a separate block of coordinates. That block tracks the joint deterministic state of the chosen labels, one of at most $C_k$ possibilities per label, using [the cell and union update](one-more-word.md#all-words-through-m-slots). The counter and cumulative sign are common. Each block starts with a single unit coordinate. A bit or pad maps each basis vector to its prescribed next basis vector linearly. Carry the **one vector formed by all blocks together** as a rank-one PSD matrix, updating by congruence. At any counter value the empty subset coordinate equals one on a unit input. At completion, the product of the union bits of a subset is a linear functional on its block. Multilinearization therefore makes every desired amplitude a linear functional on this vector. Apply the corresponding sums of positive rank-one effects divided by $B$ into the two classical flag states, interchanging them according to the sign.

Aborting or reading out the mass of an incomplete payload uses just the squared empty coordinate. A reset prepares the whole vector from this mass. Overflow clears the preparation, and all non-payload operations use the nonnegative two-flag updates. Use distinct classical sectors for the counter and sign, discarding off-diagonal blocks between sectors. All maps are CP, including the positive effects into scalar sectors. This yields one initial state, letter maps and a terminal effect valid for **all** words, including the empty word. The order is at most
$$
 O_k(mt)\sum_{\ell\le D}\binom B\ell C_k^\ell
    \le O_k(mt)\exp(O_k(D\log(1+B/D))).
$$
These maps already bound every exact word width of the modified law by that order. The [word criterion](../realization-limits/many-cuts.tex#L111-L127) gives a normalized stationary instrument of at most the same order. No contraction condition on the intermediate amplitude updates is needed.

## Why the errors do not accumulate in forecasts

In either order the two components of a successful read change by relative error at most $\alpha=\epsilon/8$ by (1), since both original numerators are at least $1/2$. Until the next nonflag, all further masses are nonnegative linear combinations of these two components. A conditional probability is a quotient of two such masses. It changes by a factor in $[(1-\alpha)/(1+\alpha),(1+\alpha)/(1-\alpha)]$, inside the claimed range. The scale from before that read cancels. A nonflag itself costs exactly $1/14$ in either law and clears the old flag difference. During a preparation the only effect on the next-letter probabilities comes after reading. This proves the claim at every history. There is no uniform bound here on the ratio of two arbitrarily long word masses from the two stationary laws.

For a table with at most $m+1$ slots, use the [exact interruption calculation](one-more-word.md#all-words-through-m-slots) with one additional alternative. On a successful read use the exact terms if any phase was whole. If none was whole, kill those terms and use the amplitude calculation just given. The additional branch carries the same two boundary bits, dies on abort or termination and can be kept in a disjoint CP block. An abort still pays exactly once. Computing a whole phase in a slot is allowed since the slot supplies its entire word. Each successful run with no whole phase consumes at least $m$ distinct interior boundaries. The interiors of different runs are disjoint. Hence **at most one** run incurs error. Downstream nonnegative updates preserve the componentwise bounds. The extra exact branches cost $O_k(mt^2)$ and this proves the table claim, including unbounded word lengths and arbitrarily many repeated tests.

## Converse at exponential precision

Use the [equal-length panel](one-more-word.md#equal-lengths-and-positive-shift) and divide out its common positive scalar. Every entry of the exact table is at most $B$. Under a relative perturbation $\gamma<1$ the factors of a putative width at most $2^{2t}$ still admit the same [normalization, smoothing and repair](one-more-word.md#lower-bound-on-the-panel). The choices of columns may change. Every phase on an unrepaired slot costs at most $L^t$ in functional norm including the initial probability averaging, $L=2^{99}$. An ordinary convex average on a repaired slot costs one. Thus the perturbed contraction differs from the evaluation of the original table with **these same** evaluations and weights by at most
$$
           \gamma B L^{mt}(1+2^{-10t})^m .
$$
The original evaluation is at most $-1/4+o(1)$. Taking $\gamma=2^{-(99m+2)t}$ leaves a contradiction. This bound also applies to growing $m$, with the indicated loss in precision.

Finally, uniform relative conditional error $\beta$ on every prefix gives word error at most $(1+\beta)^n-1$ in relative terms at length $n$, by multiplying conditionals. For fixed $m,\eta$ the panel has $n=O_{m,\eta}(t)$. Taking $\beta=2^{-(99m+3)t}$ therefore contradicts the table lower bound for large $t$ at the same dimension. This argument applies to normalized stationary quantum instruments, and also to compatible word weights normalized at the empty word with positive prefix masses and CP word factors of the claimed order.

The gap left for growing $m$ is in the dependence on $m$ of the precision cost of the product functional.
