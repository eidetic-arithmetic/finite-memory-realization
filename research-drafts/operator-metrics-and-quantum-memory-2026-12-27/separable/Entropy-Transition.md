# The entropy and fixed-mass ranks of an almost optimal Bell memory

**Eidetic Arithmetic research programme — Jason Gray and Nick Etz.**

## The exact leading profile

Use [the dephased Bell pair](Memory-Law.md#the-dimension-law)
with coherence $t$ and any bias in the interval of unchanged
squashed entanglement $f(t)$. Set
$$
 L=\log(1/\varepsilon),\qquad z=\pi^2/a,\qquad
                 Q=\min\{z,L/2\}.
$$
At $t=2/\pi$ take $z=\infty$. Let $S$ be the infimum of the
memory entropy among extensions of cost at most $f(t)+\varepsilon$.
Let $S_{\rm fl}$ charge just the average of the memory entropies
conditioned on a free classical flag. For a fixed $0<p<1$ let
$D_p$ be the least rank of a projection capturing at least $p$
of the memory probability of such an extension. With flags
allow a separate projection of rank at most $D_{p,\rm fl}$ per
branch, requiring captured mass at least $p$ **on average**.

**Theorem.** Uniformly as $Q\to\infty$,
$$
 \boxed{\quad S_{\rm fl}\sim S\sim\log D_{p,\rm fl}
                \sim\log D_p\sim Q/12 .\quad}              \tag{1}
$$
This holds for finite memories and flags, and also allowing
normal memories and countably many flags. The lower bound
on captured mass ranks is a strong converse. For every
$\xi>0$, rank at most $\exp((1/12-\xi)Q)$ in each flag
captures $O(e^{-c_\xi Q})$ mass on average in **every** permitted
extension. At coherence $2/\pi$ the minimum entropy is
asymptotic to $L/24$ nats, and the minimum rank to retain
any fixed positive fraction below one is
$\varepsilon^{-1/24+o(1)}$.

**All Rényi orders and both tails.** Suppose $Q\to\infty$,
$Q/L\to q\in[0,1/2]$ and set
$$
 b=1/q,\qquad \mathcal H(d)=\frac{1+\sqrt{24d}}{12},\qquad
                   \lambda_0=\frac1{1+\sqrt{24b}}.
$$
At $q=0$ put $b=\infty$, $\lambda_0=0$. For every fixed
order $0<\lambda\le\infty$, the infimum of Rényi entropy, again
either unflagged or averaged over the flag, is
$$
 Q\begin{cases}
 (1+1/\lambda)/24,&\lambda\ge\lambda_0,\\[2pt]
 \mathcal H(b)-\lambda b/(1-\lambda),&\lambda<\lambda_0
 \end{cases}
 +o(Q).                                                    \tag{2}
$$
At order zero the least log rank, also when charging average
log rank with a free flag, is asymptotic to $Q/12+\sqrt{QL/6}$.
For $q>0$ this agrees with the second line. At criticality the
change occurs at $1/(1+\sqrt{48})$.

For every fixed $d>0$, with the same two flag conventions,
$$
 \begin{aligned}
 \log D_{1-e^{-dQ}} &= \mathcal H(\min\{d,b\})Q+o(Q),\\
 \log D_{e^{-dQ}} &= (1-\sqrt{24d})_+ Q/12+o(Q).
 \end{aligned}                                            \tag{3}
$$
The first line through $d=b$ at positive $q$ with a charged
flag is [the deep-tail theorem](../arithmetic/critical-memory.tex#L858).
The same sequence of finite extensions realizes the upper
bounds in (1)–(3) simultaneously. In addition, for each
$1<\lambda\le\infty$ the supremum of the average Schatten norm
satisfies
$$
          \log\sup\sum_i p_i\|\tau_i\|_\lambda
                    =-(1-1/\lambda^2)Q/24+o(Q),           \tag{4}
$$
where $p_i,\tau_i$ are the probabilities and conditional
memory states. Thus even exponentially small flag weights
are covered in the second line of (3). The lower bounds on
entropy and rank and upper bound on the norm use only the
cost allowance, so they apply for *any* input bias if such
an extension exists.

The [full dimension law](../arithmetic/critical-memory.tex#L101)
gives $\log D\sim Q/12+\sqrt{QL/6}$ whenever $a=o(L)$,
including at criticality. Our proof gives this again at
$q>0$. It also supplies the rest of the spectrum. In
particular the highest concentration allowed for a single
eigenvalue at criticality is $\varepsilon^{1/48+o(1)}$.

This sharpens the [order estimates](squashing-audit.tex#L819).
The obstruction to [full-state stability](Normal-Rigidity.md#failure-beyond-the-dividing-constant)
supplies the upper bound. For the lower bound we use paired
sine and cosine windows, resetting extracted bits to their
thermal law as in [the exact lattice proof](Normal-Rigidity.md#extracting-all-the-bits).
No resolution of individual lattice sites is needed. The key
is a pair of operator inequalities after tracing out all
earlier bits. We order the bits in batches of increasing
modular time. This lets rare events already tested on earlier
batches suppress the later errors, as in the
[nested argument for two cuts](../incidence/critical-lower.tex#L311).

## Upper bound

Write $z_0=(L+3\log L)/2$. When $z\le z_0$ take the exact
normal model with at most two spectator weights. Otherwise
use the [two endpoint mixture](Memory-Law.md#crossing-the-critical-point-at-controlled-dimension)
at $z_0-16$, with a memory flag. Its excess is $o(\varepsilon)$,
and it has exactly the specified input. In both cases all
models used have parameter $z'=Q+O(\log L)$ with $z'/Q\to1$
(the parameter is exactly $Q$ when $z\le L/2$).
Their memory entropies are $z'/12+O(1)$ by
[the thermal entropy formula](squashing-audit.tex#L667).
The flags add at most a constant. For each fixed $\xi>0$ a
projection of rank at most $\exp((1/12+\xi)Q)$ captures
$1-o(1)$ by [concentration of the thermal information](Normal-Rigidity.md#failure-beyond-the-dividing-constant).
To obtain finite memories, erase arbitrarily small tails in
a memory eigenbasis. This does not increase entropy and preserves
the input, with cost controlled by [the erasure bound](Memory-Law.md#compression-with-linear-loss-in-the-discarded-mass).

For completeness, the thermal product $\Gamma$ at the chosen
parameter has, for each fixed $\lambda>0$,
$$
 \log\operatorname{tr}\Gamma^\lambda
                 =(1/\lambda-\lambda)Q/24+o(Q)
$$
by the [thermal integral](Memory-Law.md#compression-with-linear-loss-in-the-discarded-mass).
At infinity use $\log\|\Gamma\|_{\rm op}=-Q/24+o(Q)$ from the
same partition sum. The model memory has Rényi entropy at
most that of $\Gamma$ plus a constant for every such order.
Indeed include any spectator sign, then dephase by the
reflection. The dephased state has two identical blocks
unitarily equivalent to half the memory. Its spectrum
majorizes the disjoint union of the two half-weight spectra
before mixing, since that union is obtained by pinching the
Gram matrix of the two stacked square roots. The finite
number of flags costs at most a further constant, by the
direct-sum formula. Erasing an eigenbasis tail only groups
probabilities. This proves the upper bound in the first line of (2).

For the first line of (3) keep the largest thermal probabilities, using the
[power-sum truncation](Memory-Law.md#compression-with-linear-loss-in-the-discarded-mass)
with discarded mass $e^{-dQ}/2$ and
$\lambda=1/(1+\sqrt{24d})$. The log rank is bounded by
$$
 \frac{\log\operatorname{tr}\Gamma^\lambda+\lambda dQ+O(1)}
        {1-\lambda}
       =(1+\sqrt{24d})Q/12+o(Q).
$$
Spanning the patterns and their reflections and including
the flags changes log rank by at most a constant.

Use **one** final erasure in a memory eigenbasis at loss
at most $\varepsilon/(20L)$ after the interpolation. Choose
the retained rank by the same power-sum estimate with
$L+O(\log L)$ in place of $dQ$, as in the
[dimension upper bound](../arithmetic/critical-memory.tex#L118).
This gives cost at most $f(t)+\varepsilon$ and, at finite $b$,
log rank at most $\mathcal H(b)Q+o(Q)$. Grouping probabilities cannot
increase the rank for any specified mass. This proves the
remaining upper bound in the first line of (3).
For $0<\lambda<\lambda_0$ apply Hölder to the **compressed**
memory $\tau$ of rank $D'$:
$$
 \operatorname{tr}\tau^\lambda\le
     (D')^{1-\lambda/\lambda_0}
                (\operatorname{tr}\tau^{\lambda_0})^{\lambda/\lambda_0}.
$$
Using the first line of (2) as an upper bound at $\lambda_0$
gives $S_\lambda(\tau)\le Q(\mathcal H(b)-\lambda b/(1-\lambda))+o(Q)$.
This uses $(1/\lambda_0-1)^2=24b$ and proves the second
line including the rank endpoint by the rank estimate itself.
At $q=0$ one may simply erase at arbitrarily small loss.
The first line of (2) for $\lambda>1$ already gives the
lower bound on the supremum in (4).

For the second line of (3), use the thermal occupation law of
a model of weight bounded below. Its probabilities are denoted
by $p_x$. Tilt them to $p_x^v/\sum_y p_y^v$ for $v>1$ fixed.
For this law the negative log original probability concentrates
at $(1+v^{-2})Q/24+o(Q)$ and the negative log tilted probability
at $Q/(12v)+o(Q)$. Indeed the variance of the energy is
$\sum_j \omega_j^2 e^{-v\omega_j}/(1+e^{-v\omega_j})^2=O_v(Q)$
by integral comparison and the mean is $Q/(24v^2)+o(Q)$.
The log partition sum at inverse temperature $v$ is
$Q/(24v)+o(Q)$. Use windows of width $Q^{2/3}$ about the
means. Hence at most $\exp(Q/(12v)+o(Q))$ patterns carry
at least $\exp(-(1-1/v)^2Q/24+o(Q))$ original mass. Their
span and its reflection, including any spectator sign, give
at least that mass up to a constant factor in the model
mixture. The final erasure can only improve this rank bound.
Take $(1-1/v)^2/24$ approaching $\min\{d,1/24\}$ from below.
This proves the required upper bound, including the case
of zero leading coefficient.

## What one memory supplies

For the lower bound work first with finite systems. Condition
on the flag, using one branch if there is no flag. In each
branch, purify on a complementary memory. On the given memory
write $A,B$ for the subnormalized reductions for labels $00,11$
and $\tau=A+B$ for its state. Put $R=A\oplus B$, with exchange
reflection $V$. The [individual deficit](squashing-audit.tex#L689)
is nonnegative and bounds the reflection gain defect and
the scalar transform remainder (the latter up to a factor two).
Its average on the given memory is at most $2\varepsilon$,
since the overlap inequality uses the sum over both memories
and the average coherence. No individual restriction on the
branch input is needed. Moreover
$$
              S_\lambda(R)\le S_\lambda(\tau)+\log2.
$$
Indeed dephasing $R$ by $V$ gives two copies of $\tau/2$
and can only increase any Rényi entropy.
A rank-$k$ projection on $\tau$ tests a rank-$2k$ projection
on $R$ with the same probability.

We may work along sequences with $L/Q\to b\in[2,\infty)$.
If $L/Q\to\infty$, first relax the allowance to $e^{-bQ}$
for an arbitrarily large fixed $b$, leaving $Q$ unchanged.
This covers $q=0$. Subsequence extraction gives the uniform
assertions, for which one may always relax $L$ to $2Q$.

Fix $0<\alpha<1/4$ and discard flags of individual deficit
above $e^{-(1-\alpha/2)L}$, of total probability at most
$2e^{-\alpha L/2}$. In each remaining flag make $R$ faithful by
an arbitrarily small uniform perturbation. Allow twice this
deficit. Write $\nu_a$ for the lattice log-ratio law, with
$\nu_0(dx)=\operatorname{sech}(x/2)\,dx/(2\pi)$, and
$X(g)_{ij}=g(\log(r_i/r_j))V_{ij}$ for eigenvalues $r_i$
of $R$. We use filters with time at most
$$
                    T=(1-\alpha)Q/(2\pi).
$$
These are sums of $e^{-x^2+\lambda x+iu x}$ with $\lambda$
in a fixed finite set and absolute coefficient sums bounded
by a polynomial in $Q$. Time $T'$ means $|u|\le T'$ throughout.
For two filters of time at most $T'\le T$ the
[square-root estimate](../clocks/susceptibility.tex#L237)
gives
$$
 \begin{split}
 &\left\|\{X(g),X(h)\}-2\int g(x)h(-x)d\nu_a(x)\,I\right\|_R
                       \le \mathcal P(Q) E(T'),\\
 & E(T')=\exp\left(-(1-\alpha/2)L/2+2\pi T'\right),
       \qquad \|D\|_R=\|D\sqrt R\|_2.                       \tag{5}
 \end{split}
$$
For both lattice offsets and the continuous limit use the
[uniform verification](../arithmetic/critical-memory.tex#L229).
The two hypotheses are the gain defect and transform remainder
at scale $O(e^{-(1-\alpha/2)L})$. The scalar argument uses
$W_a\asymp1$ uniformly in the shift by periodization, since
$a\to0$. The operator estimate uses the two resolvent bounds
[on the edges of the strip](../clocks/susceptibility.tex#L309),
shifting one term by $i/2$ to control the opposite norm.
The estimate in the norm with entry weights $\min(r_i,r_j)$
is used twice, the second time with both filters multiplied by
$e^{-x/2}$. The scalar is unchanged and the two estimates
give the stated norm bound at the square root of the defect
multiplied by the exponential time factor. This is the
rate needed for (3), even at $q=1/2$.
The operator norms of these filters and their conjugates by
$R^{-1/2}(\cdot)\sqrt R$ are polynomial in $Q$ by Fourier
inversion. Thus (5) permits any fixed number of left and
right multiplications with the same exponential rate.
Throughout $\mathcal P$ denotes polynomial bounds that
may depend on all the fixed choices.

## Matched sine and cosine windows

Fix an integer $N\ge1$, divide the time interval into $N$
equal batches, and give batch $i$ the time $\mathcal T_i=iT/N$.
Fix a compact frequency interval $[l,M]\subset(0,\infty)$.
Given $\eta>0$, we construct pairs $g_j,h_j$ of real even
and real odd filters, respectively. All these functions are
orthonormal in $L^2(\nu_a)$. With centers $x_j\in[l,M]$
and $r_j'=e^{-x_j/2}$, put $k_j=(g_j+h_j)/2$. We require
$$
 \|(e^{-x/2}-r_j')k_j\|_{L^2(\nu_a)}+
 \|(e^{-x/2}-1/r_j')k_j(-x)\|_{L^2(\nu_a)}
                  \le\eta,                               \tag{6}
$$
and for each continuous $\varphi$ on this interval
$$
          \frac{N}T\sum_{j\text{ in batch }i}\varphi(x_j)\longrightarrow
                         \frac1\pi\int_l^M\varphi(x)\,dx. \tag{7}
$$
The sine window is important. Multiplying an even orthonormal
family by $\tanh(x/2)$ does not in general give an orthogonal
second family.

Here are details modifying [the real packet construction](../clocks/magnetic.tex#L631).
Use $f_0(x)=e^{-x^2}$. Choose a small fixed $h>0$ with
$h(M+1)<\pi$, put $m=\lfloor T/(Nh)\rfloor$ and in
batch $i$ put $J=(i-1)m$. Take $\theta_j=\pi j/m$, $1\le j<m$, retaining $x_j=\theta_j/h$
in $[l,M]$. This proves (7). With normalized circle measure
use
$$
 \begin{aligned}
 u_j(y)&=\frac2{\sqrt m}\sum_{k=1}^m
             \cos((k-\tfrac12)\theta_j)\cos((J+k)y),\\
 v_j(y)&=\frac2{\sqrt m}\sum_{k=1}^m
             \sin((k-\tfrac12)\theta_j)\sin((J+k)y).
 \end{aligned}
$$
Each family is orthonormal by the finite cosine sum at the
half-integers, and they are mutually orthogonal by parity.
The sum $u_j+v_j$ equals
$(2/\sqrt m)\sum_{k=1}^m\cos(Jy+k(y-\theta_j)+\theta_j/2)$.
It has squared mass tending to zero outside any fixed circle
neighborhood of $\theta_j$, uniformly in $j$, by geometric
summation. The difference concentrates at $-\theta_j$.

Let $w(y)$ be the density, relative to normalized circle
measure, of $y=hx\bmod 2\pi$ under $f_0^2\nu_0$.
For fixed $h$ this smooth even function is bounded above
and bounded away from zero. The analogous density with
additional factor $1+e^{|x|}$ is bounded too. On
$|y|\le h(M+1)$ its terms with $x\ne y/h$ divided by $w(y)$
are uniformly arbitrarily small for sufficiently small $h$
by Gaussian decay. Normalize both $u_j,v_j$ by dividing by
$\sqrt{w(\theta_j)}$. Take all batches together. In each family the Gram matrix $G$
in weight $w$ now has eigenvalues in a fixed compact subset
of $(0,\infty)$ and $\|(G-I)e_j\|=o(1)$ uniformly.
We must respect time order, so in each batch first project
away **all** frequencies up to $J$ in the weighted space,
including the constant for the even family. This changes each
column by $o(1)$ in norm. Indeed $(w-w(\theta_j))u_j$ and its sine counterpart have
unweighted norm $o(1)$ by the concentration and evenness.
Testing against any weighted unit vector of
the preceding frequencies, the constant weight gives zero by
orthogonality and the error is $o(1)$ by norm equivalence.
The Gram matrix of the projected batch still has a uniform
positive lower bound, by minimizing weighted distance to the
earlier span and using the lower weight bound and unweighted
orthogonality. Its action on each coordinate vector still
differs from identity by $o(1)$, using the bounded analysis
operator of the original batch and the small projection of
that column. Since $|s^{-1/2}-1|\le C|s-1|$ on that compact interval,
the inverse square root of the projected Gram matrix changes each normalized column by $o(1)$ in
unweighted norm. Orthogonalize the two families separately
in this way. Evaluate at $hx$ and multiply by $f_0$ to
obtain $g_j,h_j$.

The changes cost $o(1)$ even in squared-integral norm with
weight $(1+e^{|x|})\nu_0$ by the bounded extra density.
For the sum and difference before orthogonalization use the
common normalization of each pair. Outside the given
neighborhoods the mass vanishes. On the principal translate,
choose their radii small enough that the multipliers in
(6) are uniformly small. On other translates use the
arbitrarily small density ratio above. Thus taking $h$ small
and then $m$ large gives (6) with half the allowance in $L^2(\nu_0)$. The absolute coefficient sums
are $O_{h,N}(\sqrt m)$ by Cauchy–Schwarz.

For $a>0$ make the windows exactly orthonormal under $\nu_a$
by Gram–Schmidt in batch order, separately in each parity.
For products with an additional factor $e^{\lambda x}$,
$|\lambda|\le1$, Poisson summation after a contour shift
by one unit gives error at most
$\mathcal P(Q)\exp(-\pi/a+2T)+O(e^{-z})$, since the density
extends to $|\Im x|\le1$ without poles. Here
$\pi/a-2T\ge\alpha Q/\pi$. Every preceding Gram matrix thus
differs from identity by exponentially little in row sum
norm. Its inverse is uniformly bounded in that norm.
As in the [ordered lattice transfer](Normal-Rigidity.md#recovering-the-two-sector-weights),
the orthogonalizations change coefficients by exponentially
little, with no increase of the assigned times. The same
quadrature covers the squared residuals in (6), proving
all required estimates.

## Extract before using the per-bit errors

Put $a_j=X(k_j)$ and $a_j^\dagger=X(k_j(-\,\cdot\,))$.
Order the bits by batch and use $i$ for the latest batch in
each local calculation. By (5) they obey the fermionic anticommutation relations in
$\|\cdot\|_R$ to error $\mathcal P(Q)E(\mathcal T_i)$, since
$\int k_i(x)k_j(x)d\nu_a(x)=\delta_{ij}/2$ and
$\int k_i(x)k_j(-x)d\nu_a(x)=0$. Write $\doteq$ for such
precision, allowing polynomial factors and keeping the exponential rate.

Write $\Lambda(D)=R^{-1/2}D\sqrt R$. The two residuals
$$
        \Lambda(a_j)-r_j'a_j,\qquad
        \Lambda(a_j^\dagger)-(r_j')^{-1}a_j^\dagger
$$
are filters whose functions have $L^2(\nu_a)$ norm at most
$\eta$. Each can be replaced by an operator of norm at most
$2\eta$ with exponentially small error in **both**
$\|D\sqrt R\|_2$ and $\|\sqrt R D\|_2$. Indeed decompose
the real filter into even and odd parts and multiply the
skew-Hermitian part by $i$. Each resulting Hermitian matrix
$H$ satisfies $H^2\doteq s^2 I$ for some $s\le\eta$ by (5).
Clip at $\pm\eta$, using $(|y|-\eta)_+\le|y^2-s^2|/\eta$.
The same procedure clips $a_j,a_j^\dagger$ to uniformly
bounded operators with exponential precision by clipping their
two parts at one. The exponential rate is independent of the
small fixed $\eta$, though the prefactors may depend on it.

Apply the [four-operator extraction](Normal-Rigidity.md#extracting-all-the-bits)
to each $a_j$, using $r=r_j'$ in the thermal probabilities.
Call its exact operators $K_{j,db}$. They form an isometric
column and satisfy
$\sum_{d,b}r^{2(b-d)}K_{j,db}K_{j,db}^\dagger=I$.
We claim there are matrices $Y_{j,db}$ with
$$
 \|K_{j,db}\sqrt R-\sqrt R Y_{j,db}\|_2\le \mathcal P(Q)E(\mathcal T_i),
 \qquad
 \left\|\sum_{d,b}Y_{j,db}Y_{j,db}^\dagger\right\|_{\rm op}^{1/2}
                   \le 1+C_M\eta.                         \tag{8}
$$

To see this, replace $K_{j,db}$ by its degree-two polynomial
from the polar threshold proof there. Here one must retain the full
rate $E(\mathcal T_i)$ in both weighted norms. For $T=a_j$ one has
$T-TT^\dagger T\doteq0$ and the adjoint relation directly
from the anticommutators. For the thresholded partial isometry
$F$ use the pointwise inequality on singular values
$$
        |\mathbf1_{s\ge 1/\sqrt2}-s|
                             \le C s|1-s^2|\qquad (s\ge0).
$$
Squaring and using both polar squares controls both errors
of $F-T$ at this rate. For the projection factors use
$|\mathbf1_{x\ge1/2}-x|\le 2|x-x^2|$.
Commute the polynomial through $\sqrt R$ by applying $\Lambda$
to each letter and expand using the two residuals. The terms
without residuals give $r^{b-d}$ times the original polynomial,
so replace them by $r^{b-d}K_{j,db}$ to exponential precision
in the left-weighted norm $\|\sqrt R D\|_2$. In all remaining
terms use the clipped residuals and clipped letters, starting
on the **right**. Indeed an error with original factors on
its left costs only polynomial factors in this norm by taking
adjoints and using the conjugated bounds, and all factors now
on its right are bounded. The sum of these remaining clipped
terms has operator norm $O_M(\eta)$, since $(r_j')^{-1}$
is bounded in terms of $M$. This proves (8) by the exact
dual identity.

Consequently any operator column $D=(D_l)$ satisfies
$$
 \|(D_l K_{j,db})_{l,d,b}\|_R
 \le (1+C_M\eta)\|D\|_R+\mathcal P(Q)E(\mathcal T_i)\|D\|_{\rm op}.
$$
Its operator norm does not increase under this operation.
This is [the column estimate](Normal-Rigidity.md#extracting-all-the-bits)
with (8) replacing the exact weights. Let $n$ be the number
of pairs, at most $C_M Q$ by (7). Fix a small $\sigma>0$ and
choose $\eta$ small enough that $(1+C_M\eta)^n\le e^{\sigma Q}$. In the signed
extraction isometry $U$ of (9) there, the [intertwining
estimate (10)](Normal-Rigidity.md#extracting-all-the-bits)
therefore still has exponential precision:
$$
     \|(U a_j-c_j U)\sqrt R\|_2+
     \|(U a_j^\dagger-c_j^\dagger U)\sqrt R\|_2
                 \le \mathcal P(Q)e^{\sigma Q}E(\mathcal T_i).                   \tag{9}
$$
Here $c_j$ lowers the $j$th output bit with the parity sign
of the earlier bits. Explicitly the local exchanges and
the two identities at the bit being extracted use only
the anticommutators, with one column replaced by its
polynomials. Propagate each such error through the suffix
by the last inequality, use isometries on the left and
sum over the $O(n)$ exchanges. Only earlier bits are crossed,
so their error rates are at least as good as that of this bit. All growth in the operator
norm of a local error is polynomial in $Q$.

## Two operator inequalities on every remaining set of bits

Let $\rho=URU^\dagger$. For bit $j$ of batch $i$, (9) and
the clipped residuals imply
$$
 \begin{aligned}
 c_j U\sqrt R&=U\sqrt R Z+H,& \|Z\|_{\rm op}&\le r_j'+2\eta,\\
 c_j^\dagger U\sqrt R&=U\sqrt R Z'+H',&
                  \|Z'\|_{\rm op}&\le (r_j')^{-1}+2\eta,\\
 \|H\|_2+\|H'\|_2&\le\mathcal P(Q)e^{\sigma Q}E(\mathcal T_i).
 \end{aligned}
$$
Indeed use the thresholded $F,F^\dagger$ for the main
terms after commuting through $\sqrt R$, and the clipped
residuals for the rest. Squaring with
$(X+Y)(X+Y)^\dagger\le(1+\eta)XX^\dagger+(1+1/\eta)YY^\dagger$
gives, with $r=r_j'$,
$$
 c_j\rho c_j^\dagger\le(r^2+C_M\eta)\rho+E,\qquad
 c_j^\dagger\rho c_j\le(r^{-2}+C_M\eta)\rho+E'.
$$
Here and in the rest of this section error matrices are positive
and have trace at most $\mathcal P(Q)e^{2\sigma Q}E(\mathcal T_i)^2$.
Fixed factors depending on $\eta$ are allowed in $\mathcal P$.

Let $\rho_j$ be the state after tracing out the first $j-1$
bits, retaining the remaining bits and all auxiliary spaces.
In particular $\rho_1=\rho$. Write its blocks in the $j$th
bit as $A_0,C,C^\dagger,A_1$ in row order. On taking this
partial trace the earlier parity sign in $c_j$ disappears.
Consequently
$$
 |0\rangle\langle0|\otimes A_1\le(r^2+C_M\eta)\rho_j+E,
 \qquad |1\rangle\langle1|\otimes A_0\le
                         (r^{-2}+C_M\eta)\rho_j+E'.          \tag{10}
$$
We claim that with $\gamma_j=\operatorname{diag}(1,r^2)/(1+r^2)$
and $\zeta=C_M\sqrt\eta$,
$$
 (1-\zeta)\gamma_j\otimes\rho_{j+1}-E_j^-
       \le\rho_j\le
 (1+\zeta)\gamma_j\otimes\rho_{j+1}+E_j^+.                  \tag{11}
$$

Here are details of this order comparison. We can replace
each positive error by a block diagonal upper bound
$2I_2\otimes\operatorname{tr}_j E$, by positivity and
Cauchy–Schwarz. The diagonal blocks of (10) give
$$
 r^2 A_0-C_M\eta A_0-E''\le A_1
              \le r^2 A_0+C_M\eta A_0+E'' .
$$
In particular $\operatorname{diag}(A_0,A_1)$ agrees with
$\gamma_j\otimes(A_0+A_1)$ to relative order error $C_M\eta$
plus a positive error in both directions, as $r$ is bounded
away from zero. Subtract the left side of the first inequality
of (10) from its right and divide by the coefficient of
$\rho_j$. The result is positive with off-diagonal block $C$,
upper left block at most $C_M\eta A_0+E''$ and lower right
block at most $A_1+E''$, enlarging the errors if necessary.
For any two vectors bound twice the absolute off-diagonal
form by $\eta^{-1/2}$ times the upper diagonal form plus
$\eta^{1/2}$ times the lower. This proves (11), with the
stated **squared** rate for the additive errors.

Group the bits in each batch. Let $G_i$ be the product of
their $\gamma_j$ and $R_i$ the state remaining just before
that batch, including the residual space ($R_1=\rho$).
Let $n_i$ count its bits, and $B_i^\pm=(1\pm\zeta)^{n_i}$.
Iterating (11) within a batch gives
$$
 B_i^- G_i\otimes R_{i+1}-F_i^-\le R_i
               \le B_i^+ G_i\otimes R_{i+1}+F_i^+ .        \tag{12}
$$
Given any small $\sigma>0$, by reducing $\eta$ in terms
of $\sigma,M$ we may ensure
$\sum_i|\log B_i^\pm|\le\sigma Q$. For large $Q$ the
positive errors satisfy
$$
 \operatorname{tr}F_i^\pm
  \le\exp\big((-e_i+4\sigma)Q\big),\qquad
 e_i=(1-\alpha/2)b-2(1-\alpha)i/N.              \tag{13}
$$
This uses (5), $L/Q\to b$, monotonicity of the rates within
the ordered list and $\operatorname{tr}\gamma_j=1$.
In particular
$$
       e_i\ge \alpha+2(1-\alpha)(1-i/N)      \tag{14}
$$
because $b\ge2$.

## The concentrated part of the spectrum

For $1<\lambda\le\infty$ put
$$
       k_\lambda=(1-1/\lambda^2)/24 .
$$
By (7) the Schatten norms of the batch product obey
$$
 -\frac1Q\log\|G_i\|_\lambda
       =\frac{1-\alpha}N(k_\lambda+o_{l,M}(1))+o_Q(1),
$$
where $o_{l,M}(1)$ tends to zero as $l\downarrow0$, $M\uparrow\infty$.
Indeed the integral of the negative log norm with density
$dx/(2\pi^2)$ on $(0,\infty)$ is
$$
 \frac1{2\pi^2}\int_0^\infty
 \left[\log(1+e^{-x})-\lambda^{-1}\log(1+e^{-\lambda x})\right]dx
      = k_\lambda ,
$$
using $\int_0^\infty\log(1+e^{-x})dx=\pi^2/12$. Omit the
second term at infinity. The integral over the truncated
interval is at most $k_\lambda$.

Iterate the upper inequality in (12) and take Schatten norms,
using the triangle inequality, positivity and $\|F_i^+\|_\lambda
\le\operatorname{tr} F_i^+$. The main term is bounded by
$e^{\sigma Q}\prod_i\|G_i\|_\lambda$. The error in batch $i$
has norm at most
$$
    e^{(5\sigma-e_i)Q}\prod_{k<i}\|G_k\|_\lambda .
$$
By (14) and $k_\lambda\le1/24$, choosing $N$ sufficiently
large in terms of $\alpha$ and $\sigma$ sufficiently small
makes each of these errors exponentially smaller than the
product over all batches. Indeed the missing fraction is
$1-(i-1)/N$, at most $1-i/N+1/N$. This proves
$$
                   \liminf -Q^{-1}\log\|R\|_\lambda
                                  \ge k_\lambda
$$
in the sense of uniform bounds on good flags after taking
$\sigma\downarrow0$, $l\downarrow0$, $M\uparrow\infty$ and
$\alpha\downarrow0$. The order of choices is to fix the
desired accuracy, take a small fixed $\alpha$, fix the
frequency interval and $N$, choose $\sigma$ and then $\eta$,
and finally take $Q$ large. No limit in a growing number of
batches is required.

Since $U$ is an isometry, the estimate applies to the input
of the extraction. The dephasing bound and averaging over
good flags give the lower bound of (2) for $\lambda>1$.
Letting $\lambda\downarrow1$ gives the von Neumann entropy
bound by monotonicity. For any $\xi>0$ choose $\lambda>1$
close enough to one that $(1+1/\lambda)/24>1/12-\xi/2$.
Hölder's inequality for a rank-$k$ projection gives mass
at most $k^{1-1/\lambda}\|\tau\|_\lambda$. Thus the mass
claimed in (1) is exponentially small on good flags.
The discarded flags have exponentially small total probability.
This proves the strong converse.

### Retaining very little mass with a free flag

To prove (4), use the concentrated-spectrum estimate on
**individual deficits** $\Delta_i$. It only requires the
two defects bounded by that deficit. For each $\kappa>0$
smaller than $k_\lambda$, this gives uniformly
$$
 \|\tau_i\|_\lambda\le C_\kappa e^{-(k_\lambda-\kappa)Q_i},
 \qquad
 Q_i=\min\{z,\tfrac12\log^+(1/\Delta_i)\}.
$$
Indeed run the proof with $L_i=2Q_i$ and no flag discard,
using the trivial bound for bounded $Q_i$. For zero deficit
take an arbitrarily small positive allowance and pass to
the limit. Since
$Q_i\ge Q-\tfrac12\log^+(\Delta_i/\varepsilon)$ and
$\sum p_i\Delta_i\le2\varepsilon$, we get the upper
bound in (4) by $\max(1,x)^{(k_\lambda-\kappa)/2}\le1+x$
and then $\kappa\downarrow0$. In particular Hölder gives
$$
 \sum_i p_i\operatorname{tr}P_i\tau_i
       \le D^{1-1/\lambda}\exp(-k_\lambda Q+o(Q))
$$
for projections of rank at most $D$. For $0<d<1/24$
choose $1-1/\lambda=\sqrt{24d}$. Capturing $e^{-dQ}$
requires $\log D\ge (1-\sqrt{24d})Q/12+o(Q)$, proving
the second line of (3). For $d\ge 1/24$ use $D\ge1$.

## The rare part of the spectrum

Use the same fixed choices as above and a fixed
$0<u<1$. In batch $i$ use the tilted occupation law
$G_i^u/\operatorname{tr}G_i^u$. Its entropy and relative
entropy against $G_i$, divided by $(1-\alpha)Q/N$, tend as
$Q\to\infty$ to the integrals
$$
 H=\int_l^M h(p_u(x))\frac{dx}{2\pi^2},\qquad
 J=\int_l^M D(p_u(x)\Vert p_1(x))\frac{dx}{2\pi^2},
 \qquad p_u(x)=(1+e^{ux})^{-1}.
$$
Here $h$ and $D$ are binary entropy and relative entropy.
By [the occupation integrals](../incidence/critical-lower.tex#L646)
or direct integration their full-interval limits are
$$
           H_\infty=\frac1{12u},\qquad
           J_\infty=\frac{(1/u-1)^2}{24}.                 \tag{15}
$$
Indeed $h(p_u)=\log(1+e^{-ux})+uxp_u$ and the relative entropy
is $\log(1+e^{-x})+xp_u-h(p_u)$. Integration by parts gives
$\int_0^\infty x p_1(x)\,dx=\pi^2/12$.

Use the diagonal projection $P_i$ onto strings whose negative
log probability under $G_i$ is within $o(Q)$ of
$(H+J)(1-\alpha)Q/N$. These can be chosen to have tilted
mass $1-o(1)$ while their tilted negative log probabilities
are within $o(Q)$ of $H(1-\alpha)Q/N$, restricting to both
events. This is Chebyshev's inequality for independent bounded
summands, using e.g. windows of width $Q^{2/3}$ around the
actual means. It follows that
$$
 \begin{aligned}
 p_i:=\operatorname{tr}P_i G_i
       &=\exp(-J(1-\alpha)Q/N+o(Q)),\\
 \|P_i G_i P_i\|_{\rm op}
       &\le p_i\exp(-H(1-\alpha)Q/N+o(Q)).
 \end{aligned}                                            \tag{16}
$$

Suppose $J_\infty<b$. Compress the lower bound in (12)
on every batch by $P_i$, iterating from the first batch.
The final main term has trace
$\prod_i B_i^-p_i\ge e^{-\sigma Q}\prod_i p_i$.
Its largest eigenvalue is at most that trace times
$\exp(-H(1-\alpha)Q+o(Q))$ by (16), even with the residual
state. The error introduced in batch $i$ has trace at most
$$
                    \exp((4\sigma-e_i)Q)\prod_{k<i}p_k.
$$
This is the point of using ordered batches. The error retains
the probability of the entire earlier event. We need only
$$
                 e_i>5\sigma+J(1-\alpha)(1-(i-1)/N).
                                                               \tag{17}
$$
This holds for sufficiently large fixed $N$ and sufficiently
small $\sigma$. Indeed the difference without $5\sigma$
and the $1/N$ term is affine in $i/N$. At zero it is
$(1-\alpha/2)b-(1-\alpha)J>0$, and at one it is at
least $\alpha$. This proves (17).

For any rate $s<(1-\alpha)H$, the sum beyond the first
$\lfloor e^{sQ}\rfloor$ eigenvalues of this compression is
therefore at least
$$
                    \exp(-((1-\alpha)J+\sigma)Q+o(Q)).
                                                               \tag{18}
$$
Indeed test by the complement of any projection of that rank.
It removes only a vanishing fraction of the main term and
the error traces are negligible relative to the main trace.
Compression cannot increase an ordered eigenvalue, so the
same lower bound holds for the original state. It passes to
$\tau$ by doubling the test rank, using a strict margin in
$s$, and applies on every good flag.

For $0<d\le b$ in (3), choose $J_\infty$ just below $\min(d,b)$ in (15). Take
the interval sufficiently large, and $\alpha,\sigma$
sufficiently small. Averaging (18) over good flags gives
a tail greater than $e^{-dQ}$ for any rate strictly below
$(1+\sqrt{24d})/12$ by making these choices sufficiently
accurate. This gives the first line up to $d=b$, and
monotonicity gives the same lower bound for $d>b$ when $b$
is finite. At $q=0$ choose the relaxed $b$ larger than $d$.

For $0<\lambda<1$ the [power-sum truncation](Memory-Law.md#compression-with-linear-loss-in-the-discarded-mass)
shows that if the tail at rank $k$ is $w>0$, then
$$
                S_\lambda(\tau)\ge
                      \log k+\frac{\lambda}{1-\lambda}\log w .
$$
For example the $(k+1)$st probability is at most
$(\operatorname{tr}\tau^\lambda/k)^{1/\lambda}$, bounding
the sum of all smaller probabilities by their $\lambda$-power
sum times this bound to power $1-\lambda$.
Take $u=\lambda$ in (15) when $J_\infty<b$ and use
(18) with $s$ arbitrarily close to $(1-\alpha)H$.
The limiting coefficient is
$$
               H_\infty-\frac{\lambda}{1-\lambda}J_\infty
                             =\frac{1+1/\lambda}{24}.
$$
When $b$ is finite and $\lambda\le\lambda_0$ take
$u\downarrow\lambda_0$ instead. This gives the coefficient
$\mathcal H(b)-\lambda b/(1-\lambda)$, agreeing with the first formula
at $\lambda_0$. At zero use (18) directly for rank. This proves (2) on every good flag to the prescribed
accuracy, so also in average.

For order zero with $q=0$, in a good flag of finite memory
rank $D_i$, restrict to its support. The input pair on that
branch has a single state $R$ of dimension $2D_i$ with the
two requisite defects at accuracy $e^{-L'}$ up to an
absolute factor, where $L'=(1-\alpha/2)L$. Apply
[the moving-period argument](../arithmetic/critical-memory.tex#L929)
to this state. It only uses those defects, the individual
supporting inequality and $\log(2D_i)=O(\sqrt{L'/a})$.
The latter can be assumed when testing a violation. Here
$z=Q=o(L')$ and $a=o(L')$. Thus
$\log(2D_i)\ge(1-o(1))\sqrt{QL'/6}$. Average and let
$\alpha\downarrow0$. The matching upper bound is the stated
full dimension law. Infinite ranks cannot lower the infimum.

All lower bounds extend to normal memories by erasing
arbitrarily small eigenbasis tails, grouping all but finitely
many flags into one flag with trivial memory. The latter
operation costs at most the grouped probability times $\log2$
in the objective. Erasure in the retained flags preserves
the input and costs arbitrarily little by [conditional
continuity](../clocks/normal-squashing.tex#L151). Neither
operation increases the charged entropy of any order or
decreases the maximum mass captured at a given positive
rank on average. Grouping probabilities also increases each
Schatten norm of order above one, as does replacing a state
by a trivial memory. One may take the total extra cost below
$\varepsilon^2$. The parameters $Q,L$ then change by $o(1)$
and the strict margins used in the proof are unaffected.
Similarly the arbitrarily small finite-dimensional faithfulness
perturbations can be removed by continuity.

The [finite checks](entropy_transition_check.py) exercise
the paired transforms and their localization, coherent
perturbations in the order comparison, the endpoint margins
in (14) and (17), and the changes between the rate formulas.
