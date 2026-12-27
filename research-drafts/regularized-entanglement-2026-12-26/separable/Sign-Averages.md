# Logarithmic entanglement with a vanishing cost for the conjugate

**Eidetic Arithmetic research programme — Jason Gray and Nick Etz.**

Write $E=E_R^\infty$ for regularized relative entropy against
separable states, $P(\omega)=E(\omega\otimes\bar\omega)$ and
$I=I(A:B)$ for mutual information. All logs are natural. Group
all copies within each laboratory.

## The dimension question

There are constants $c,a>0$ and full-rank PPT states $\omega$
on $Q$ by $Q$, for unbounded $Q$, with maximally mixed marginals and

$$
 c\log Q\le E(\omega)\le P(\omega)\le I(\omega)
 \le E(\omega)+Q^{-a}.
$$

Thus $E(\omega)+E(\bar\omega)-P(\omega)$ grows proportionally to
$\log Q$ while $P(\omega)-E(\omega)$ tends to zero. The same
bounds hold replacing either individual state by its conjugate.
The upper bound $P\le I$ is the [paired entropy theorem](paired-entropy.tex#L75).
Discarding the second factor gives $E\le P$.

### Fixed input

Fix **one** of the [controlled operators](bipartite.tex#L243)
on $q$ by $q$, $q=2d$, $L=q^2$. It supplies a Hermitian $W$
with zero partial traces, $\|W\|,\|W^\Gamma\|\le1$,
$\operatorname{tr}W^2/L\ge1/20$ and, for $z=d^{-\eta}$ and
every $r\ge1$,

$$
 |\operatorname{tr}\sigma W^{\otimes r}|\le z^r
 \quad\text{for every state separable across } A^r:B^r .
$$

This is the [all-powers estimate](bipartite.tex#L256).
Conjugation by the diagonal sign on Alice's control sends $W$
to $-W$. Set $t=1/2$ and
$\rho_b=(1+(-1)^b tW)/L$ for $b=0,1$, writing $1$ for the
identity. These two commuting states are locally equivalent,
and both they and their partial transposes are positive definite.
By the [variance estimate](bipartite.tex#L270),
$I_0=I(\rho_b)\ge1/240$. Also $I_0\le\log(1+t)<\log 2$.
Take $d$ large enough that $e=\log(1+tz)<I_0$.

### Average the signs

Fix $e<R<I_0$. For block length $k$ put $Q=q^k$ and
$m=\lfloor kR/\log2\rfloor$. For a binary $m$ by $k$ matrix $G$
and any binary row $s$ of length $k$, define

$$
 \omega_s=2^{-m}\sum_{u\in\mathbb F_2^m}
                  \bigotimes_{i=1}^k \rho_{(uG+s)_i},
 \qquad Y_s=Q^2\omega_s .
$$

The marginal, rank and PPT assertions follow term by term.
The shifts are all equivalent by local control signs. Mixing
increases the entropy by at most $m\log 2$, so

$$
 I(\omega_s)\ge k I_0-m\log2\ge k(I_0-R).
$$

Write $W[v]$ for $W$ on the support of a binary column $v$
and identity elsewhere. Character orthogonality gives

$$
 Y_s=\sum_{v:\,Gv=0}(-1)^{sv}t^{|v|} W[v],
 \qquad B(G)=\sum_{0\ne v:\,Gv=0}(tz)^{|v|}.
$$

For independent fair entries of $G$, each nonzero column is
annihilated with probability $2^{-m}$. Consequently

$$
 \mathbb E B(G)=2^{-m}\big((1+tz)^k-1\big)
             \le 2\exp(-(R-e)k).
$$

### The estimate survives every repetition

For any $n$, shifts $s_1,\ldots,s_n$ and state $\sigma$
separable across all of Alice versus all of Bob,

$$
 \left|\operatorname{tr}\sigma\bigotimes_{j=1}^n Y_{s_j}-1\right|
 \le (1+B(G))^n-1 .
$$

Indeed, expand all blocks together. In a term indexed by
$v_1,\ldots,v_n$ trace out both sides of every inactive site.
The remaining state is separable across the laboratories, so
the term including its coefficient costs at most
$(tz)^{\sum_j |v_j|}$. Sum these bounds except for the
all-zero tuple. The input within a laboratory may be entangled
arbitrarily across blocks. Applying the input estimate separately
to each block would have needed an unjustified independence.

Measure $Y_s^{\otimes n}$ on $\omega_s^{\otimes n}$ and
$\sigma$. For the resulting laws $p,r$ of the observed eigenvalue
$y>0$, comparison with the tilt $yr/\mathbb E_r y$ gives

$$
 D(\omega_s^{\otimes n}\Vert\sigma)\ge D(p\Vert r)
 \ge \mathbb E_p\log y-\log\mathbb E_r y
 \ge n I(\omega_s)-n\log(1+B(G)).
$$

Take the infimum and regularize. Choosing $G$ with $B(G)$
at most its mean proves the theorem for any
$c<(I_0-R)/\log q$ and $0<a<(R-e)/\log q$ after dropping
finitely many $k$. Keeping the base dimension fixed is essential
to the positive coefficient of $\log Q$.

### Two further bounds

Let $h$ denote maximum expectation over separable states,
$g(X)=\sqrt{h(X\otimes\bar X)}$, and
$J_g(\xi)=\sup_{X>0}(\operatorname{tr}\xi\log X-\log g(X))$.
For these states even the single-block expression satisfies

$$
 I(\omega_s)-\log(1+B(G))\le 2J_g(\omega_s)\le P(\omega_s).
$$

For the left inequality use $X=\sqrt{Y_s}$. Cauchy–Schwarz
on the two commuting factors and separability of both reduced
states give $g(\sqrt{Y_s})^2\le h(Y_s)\le1+B(G)$.
For the right inequality apply the same relative entropy test to
$X\otimes\bar X$ on each pair. [Nilsson's list bound](https://certxiv.org/abs/certxiv:2612.00141v2)
bounds the support of $n$ such pairs by $g(X)^{2n}$.
The bounds also hold for the regularized expression by using
$Y_s^{\otimes n}$ and homogeneity of $P$. This gives an
inverse-power error for the [variational question](../HORIZONS.md#what-quantity-is-the-paired-relative-entropy-measuring)
on the constructed states.

For fixed $k$ put $\epsilon=\log(1+B(G))<I(\omega_s)$.
The [conversion proof](bipartite.tex#L499) gives exponentially
vanishing fidelity in either direction between $\omega_s$ and
$\bar\omega_s$ under separable operations at any rate above
$\epsilon/(I(\omega_s)-\epsilon)$. Indeed its vectorized test
uses only the all-powers bound above for one orientation,
the normalization $Y_s=Q^2\omega_s$ and a bounded single-block
log spectrum of mean $I(\omega_s)$. The same substitution works
in its correlated catalyst bound.

## Many labels and an exact first-order term

Fix $R<R'<I_0$ and put $\ell=\lfloor kR'/\log2\rfloor-m$.
For some $G$, an $\ell$ by $k$ binary matrix $H$ and some
$\alpha>0$, the $2^\ell$ states $\omega_{wH}$,
$w\in\mathbb F_2^\ell$, have the preceding properties and these
additional ones.

* A single joint measurement recovers $w$ with maximum error
  $O(\exp(-\alpha k))$.
* Every separable measurement on $n$ copies guesses uniform
  $w$ with probability at most $2^{-\ell}(1+B(G))^n$.
* Each of $E,P,I$ equals
  $k I_0-m\log2+O(\exp(-\alpha k))$ on every label,
  with $B(G)=O(\exp(-\alpha k))$.

The separable measurement has only a $1+o(1)$ multiplicative
advantage over blind guessing even with $n=\lfloor Q^\delta\rfloor$
for small fixed $\delta>0$. Indeed, for each nonzero separable
effect $T$ apply the repetition estimate to $T/\operatorname{tr}T$
and sum over guessing effects.

### Joint measurement and choice of matrices

Measure an eigenbasis of $W$, listing eigenvalues $\lambda_y$
with multiplicity. The single-site laws
$p(y|b)=(1+(-1)^b t\lambda_y)/L$ average to the uniform law.
The sign flip gives an involution of the labels exchanging
the two laws. Under either input $\log(Lp(y|b))$ has the same
bounded law of mean $I_0$.

Take independent fair entries in the matrix $C$ formed by
stacking $G$ above $H$. For observations $y^k$, accept a
message $a=(u,w)$ if

$$
 \prod_i Lp(y_i|(aC)_i)>\exp(\theta k),
 \qquad R'<\theta<I_0 .
$$

Decode only if the accepted message is unique. For fixed $C$,
the error probability is **the same for every input message**.
Adding any $a_0$ to all messages permutes the candidate list and
flips the observation labels exactly where $a_0 C$ has a one.
This remains valid before knowing the rank of $C$.

Send zero. The true test fails with exponentially small probability
by Hoeffding's inequality. The observations are independent of $C$.
For every nonzero rival $a$, the word $aC$ is uniform. Even
conditional on the observations its likelihood product has mean
one over $C$. Markov's inequality and summing over rivals bound
the expected false acceptance probability by $\exp((R'-\theta)k)$.
The expected sum of maximum error and $B(G)$ is exponentially
small. Choose a deterministic matrix attaining at most this mean.
For large $k$ it necessarily has full row rank. Forget the decoded
$u$ to obtain the label measurement.

For fixed $w$, take $U$ uniform on the $m$ input bits. The states
commute, so the entropy of the mixture equals the Shannon entropy
of the eigenbasis observations $Y^k$. Thus

$$
 I(\omega_{wH})=k I_0-m\log 2+H(U\mid Y^k,w).
$$

Fano's inequality bounds the last term by $h_2(p_e)+p_e m\log 2$
for the error probability in recovering $U$, with binary entropy
$h_2$ in nats. This remains exponentially small after reducing
the exponent. The relative entropy bounds finish the proof.

[Finite checks](sign_averages_check.py) verify the character
expansion, expectation of $B$, decoder symmetry and the rival
likelihood calculation on a small rational channel. The dimension
and repetition arguments above are analytic.
