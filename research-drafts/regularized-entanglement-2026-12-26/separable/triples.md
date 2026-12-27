# Sharp conjugation rates for the projector purifications

**Eidetic Arithmetic research programme — Jason Gray and Nick Etz.**

Take the [controlled Fourier family](controlled-fourier.tex#L51), before full-rank perturbation. Write $\rho_{AB}=P/r$ with $r=q^2/k$, put $d=\log q$, $a=\log k$, $e=\log(1+q^{-\eta})$, and take any minimal purification $v_{ABC}$. Thus $S_A=S_B=d$ and $S_C=2d-a$. Logarithms are natural. Write $R$ for the supremum of asymptotically faithful rates to the conjugate. The following intervals hold for both LOCC and separable operations, in either direction.

| Resource | Lower bound | Upper bound |
|---|---:|---:|
| $v$ | $(2d-a)/(2d)$ | $(2d-a+e)/(2d-e)$ |
| $\rho_{AC}$ or $\rho_{BC}$ | $(d-a)/d$ | $(d-a+e)/(d-e)$ |
| $\rho_{AB}$ | $0$ | $e/(a-e)$ |

Here $a/d$ is a fixed positive constant less than one as the code length grows with the gate fixed. Thus the first two rows give nontrivial limiting rates with error $O(e/d)$. Above each upper bound the squared fidelity vanishes exponentially in the input length. This does not determine each fixed-size optimum.

## Proof

Maximizing the last vector of a product gives
$\epsilon(v^{\otimes n})^2=h(\rho_{AB}^{\otimes n})\le\exp[-n(2d-e)]$
by the product-test estimate. The same relation with the corresponding two-party marginal holds on optimizing either other vector. All single-site states are flat on their supports. Denote the sum of their entropies by $s=4d-a$ and let $t$ be the entropy of the site removed, or zero if none. The remaining state is a normalized projector of rank $\exp(t)$. Its $n$-copy support has maximal product expectation at most $\exp[-n(2d-e-t)]$. Measuring that support gives the same exponent as a lower bound on regularized relative entropy. The [paired theorem](paired-entropy.tex#L75) bounds the joint cost by $s-2t$. Thus **the pure state and every one of its two-party marginals** have a nonadditivity gap at least $a-2e$. For the pure state the geometric measure has the same gap lower bound since it is bounded above by relative entropy on the pair.

For a product Kraus operator $K$ between $n$ and $m$ copies, contract $v^{\otimes(n+m)}$ against its local vectorizations. The uncontracted tensor on the removed laboratory has squared norm at most $\exp[-(n+m)(2d-e)]\|K\|_{\rm HS}^2$ by optimizing the last vector. In Schmidt bases it is the matrix of overlaps between source and conjugated target support bases times $\exp[-(n+m)t/2]$. Sum over Kraus operators using $\sum_K\|K\|_{\rm HS}^2\le\exp[n(s-t)]$ and divide by the source rank. Target support success, hence squared fidelity, is at most
$$
\exp\{n(s-t-2d+e)-m(2d-e-t)\}.
$$
This proves all converses. Conjugating the protocol exchanges the directions.

For the pure input use [entanglement combing](https://arxiv.org/abs/0906.2538) with hub $C$. The two merging orders give Bell rates $(d,d-a)$ and $(d-a,d)$, since merging the first party into $C$ has conditional entropy $d-S_C=a-d<0$ and the remaining pure cut has entropy $d$. Time share equally. At $C$ prepare the conjugate and teleport the two outer systems at cost $d$ each. For $AC$ the [hashing inequality](https://arxiv.org/abs/quant-ph/0306078) distills Bell pairs at rate at least $S_C-S_{AC}=d-a$ from $A$ toward $C$. Prepare the conjugated marginal at $C$ and teleport $A$. The same proof works for $BC$. Rates arbitrarily below the displayed values suffice.
