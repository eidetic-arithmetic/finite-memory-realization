# Response just past the parity plateau

**Eidetic Arithmetic research programme — Jason Gray and Nick Etz.**

## The two sides of the transition

Use the [Bell input and lattice parametrization](Memory-Law.md#the-dimension-law).
Put $t_*=2/\pi$, $Z=\pi^2/a$, $u=e^{-Z}$ and $B=B(t)$,
with $u=0$ at $t_*$ and $B=0$ at and above $t_*$. Write
$$
 h=(|b|-B)_+,\qquad G(b,t)=E_{\rm sq}(\rho_{b,t})-f(t).
$$

**Theorem.** At every fixed $0<t<t_*$ one has
$G(b,t)\asymp_t h^2$ as $h\downarrow0$. Uniformly on the
lower branch for $t\to t_*$ and $0<h\to0$,
$$
                 G(b,t)=h^2(u+h^8)^{7/4+o(1)} .             \tag{1}
$$
More precisely there is an absolute upper constant with
exponent $7/4$, and for every $\eta>0$ a positive lower
constant with exponent $7/4+\eta$. These estimates hold
even if $h$ is arbitrarily small compared with $B$.
When $h^8\ge K u$ for a sufficiently large absolute $K$,
[there is no exponent loss on either branch](#a-uniform-supporting-inequality-at-the-lattice-scale).
Together with [the upper branch and the critical point](../clocks/susceptibility.tex#L82)
and [the upper constructions](../clocks/susceptibility.tex#L674),
this gives (1) on **both** sides. One may replace $u$ by
$|t-t_*|$ in the logarithmic-exponent formula. The value is
exactly zero at $h=0$ by [the parity theorem](../clocks/normal-squashing.tex#L124).

The centered proof uses a frequency-zero reflection.
The shifted lattice has no such reflection. Its terminal
contribution is the entire infinite product $B$, which has
to be retained with coefficient **one**. We first recover
that product to absolute precision linear in the square root
of the defect, allowing a loss controlled by the unsaturated
part of a final parity trace. We then subtract two ordered
trace recurrences to gain the additional factor
$\exp(-Z/8+o(Z))$. The loss at the terminal trace can be absorbed
against the unused part of the parity bound.

## The estimate to prove

Fix a shifted lattice. For a finite extension with cost
at most the supporting line at $t$ plus $\varepsilon$ use
[the two defect reduction](../clocks/susceptibility.tex#L175).
The input coherence may even differ from the point of tangency.
There are a density $R$, a parity $P$ commuting with it and
an odd reflection $V$ with $\operatorname{tr} RP=b$.
Use $\tau(X)=\operatorname{tr} R X$,
$\|X\|_R=\|X\sqrt R\|_2$, and write $S=\sqrt R$.
By exchanging labels take $b\ge0$. We may assume $R>0$
by regularization as in that proof, allowing constant factors
on the two defects and then taking a limit.

For $x_{kl}=\log(r_k/r_l)$ in an eigenbasis of $R$ put
$X(g)_{kl}=g(x_{kl})V_{kl}$. Use the symmetric actual
log-ratio law $\nu$ with weights $(r_k+r_l)|V_{kl}|^2/2$,
and lattice law $\nu_a$ with weights
$\operatorname{sech}(x/2)/P_a$ at $x\in a(2\mathbb Z+1)$,
where $P_a$ normalizes the sum. Put
$$
       T_*=\pi/(2a),\qquad e=\exp(Z)\sqrt{\varepsilon}.
$$
Below, $\exp$ denotes the exponential function to distinguish
it from the error parameter $e$. Write $A\lesssim D$ if
$A\le \mathcal P(Z)D$ with a polynomial independent of
dimension and $e$ as $a\downarrow0$. For any single fixed
$a>0$ constants may instead depend on $a$. Fixed packet
parameters introduced later may enter these constants.
In particular no polynomial in $\log(1/e)$ is implicit.
We prove that, for $e<1$ and any $\eta>0$,
$$
                   b\le B+C_\eta \exp((-1/8+\eta)Z)e.     \tag{2}
$$

The [sine remainder](../clocks/susceptibility.tex#L156)
with the origin translated by half a period gives
$$
   \int \operatorname{sech}(x/2)\cos^2(T_*x)\,d\nu(x)
                                      \lesssim e^2.        \tag{3}
$$
Indeed the first variation compares the translate at $x/2$
to the one at the half-step. Parseval on the difference
retains the first harmonic of the periodic sum. Its
amplitude relative to the mean is comparable to $\exp(-Z)$.
This is also the [shifted remainder used in the upper bound](../clocks/susceptibility.tex#L688).
The other inputs are the gain defect and the squared transform
remainder, both $O(\varepsilon)$, as in
[the filtered estimates for either offset](../arithmetic/critical-memory.tex#L229).

## Keeping the direction of the frequency

For a lattice site $v$ of either sign let $w_v$ be the
**combined** mass of $\nu_a$ at $\pm v$ and put
$$
 g_v(x)=w_v^{-1/2}\exp(-(x-v)^2)\operatorname{sinc}(T_*(x-v)),
 \qquad T_v=X(g_v),\qquad \operatorname{sinc}s=\frac{\sin s}{s}.
$$
Use value one at zero. Then $T_{-v}=T_v^\dagger$. From now on
$v,w$ denote positive lattice frequencies with $w\le v$, and
we use the abbreviations
$$
            x=\exp(v/4),\qquad y=\exp(w/4),\qquad r=x^{-2}.
$$
We claim the following estimates, tracking the powers of
$x,y$ without losses:
$$
 \begin{aligned}
 \|T_v\|_{\rm op}&\lesssim x,&
 \|S^{-1}T_v S\|_{\rm op}&\lesssim x^{-1},&
 \|T_v S-r S T_v\|_2&\lesssim e,\\
 \|\{T_v,T_w\}\|_R&\lesssim xy e,&
 \|\{T_v,T_w^\dagger\}-\mathbf1_{v=w}I\|_R
                          &\lesssim xy^3 e,&
 \|\{T_v,T_w^\dagger\}^\dagger-\mathbf1_{v=w}I\|_R
                          &\lesssim x^3y e .              \tag{4}
 \end{aligned}
$$
For $D_v=\{T_v,T_v^\dagger\}-I$ also
$$
                |\tau(D_v)|\lesssim x^3 e.                \tag{5}
$$

The first two bounds follow by Fourier inversion. The
coefficient sum costs $w_v^{-1/2}\lesssim x$ and the
conjugation multiplies the filter by $\exp(-x_{kl}/2)$,
giving an extra $x^{-2}$ after completing the square.
For the third bound the exact squared error is
$$
 \int \frac{2}{1+\exp(s)} |1-\exp((s-v)/2)|^2
                                   |g_v(s)|^2 d\nu(s).
$$
This integrand is bounded by a polynomial in $Z$ times
$\operatorname{sech}(s/2)\cos^2(T_*s)$. Cancel the zero at
$v$ against the sinc denominator. For $s$ near $v$ the
remaining factors cost $O(\exp(-v)w_v^{-1})$ and elsewhere
the Gaussian absorbs $\exp(C|s-v|)$. Use (3).

Here is the direction-sensitive version of the
[two-line estimate](../clocks/susceptibility.tex#L303).
For signed centers $p,q$, the difference of the
anticommutator and its **actual** scalar expectation has
weighted norm at most
$$
 \mathcal P(Z)e\,(w_p w_q)^{-1/2}
                     (1+\exp(-p/2))(1+\exp(-q/2)).         \tag{6}
$$
To see this use $A=R\otimes R$, $W,U,M(s),N(s)$ from
[the contour shift](../clocks/susceptibility.tex#L344).
For the Fourier convention $g_p(x)=\int l_p(s)\exp(isx)ds$
we have $l_p(s)=w_p^{-1/2}\exp(-ips)l(s)$ where $l$ is a
Gaussian convolved with the uniform law on $[-T_*,T_*]$.
Its translates by $\pm i/2$ have the same Gaussian tail
bound up to absolute constants. We need to bound the integral
of $\{M(s)-N(s),U\}$ with coefficient $l_p(s+t)l_q(t)$,
conjugated by $A^{it}$ and integrated over $s,t$.
The two terms require **different** shifts.

* For $U(M-N)$ with $\sqrt A$ on the right use the adjoint
  of the cited shift. The unshifted coefficient costs one
  and the shift by $-i/2$ in $s$ costs $\exp(-p/2)$,
  apart from the normalizers and common time factor.
* For $(M-N)U$ with $\sqrt A$ on the right, first move
  $\sqrt A$ to the left by conjugating the integral with
  $A^{-1/2}(\cdot)A^{1/2}$. In the $t$ integral this is
  equivalent to replacing both Fourier coefficients by
  their translates by $-i/2$. Indeed conjugation changes
  $A^{it}$ to $A^{i(t+i/2)}$, then move the new integration
  line back to the real axis. Now use the left-weighted
  estimate in the cited shift, keeping just its two actual
  lines $s$ and $s+i/2$. The factors are
  $\exp(-(p+q)/2)$ and $\exp(-q/2)$ respectively.

In both bounds the common factor is at most
$\mathcal P(Z)\exp(2\pi T_*)\sqrt{\varepsilon}=\mathcal P(Z)e$.
This follows by Cauchy–Schwarz with the two resolvent
integrals as in the cited proof. The Gaussian centers in time
lie within $[-T_*,T_*]$ and the exponential weight in their
difference costs at most $\exp(2\pi T_*)$ times an integrable
Gaussian factor. All contour moves are in finite dimension
for strictly positive densities. Since $\{N,U\}=0$ and
$\{M(s),U\}$ is half a tensor difference, the squared weighted
norm after integration is half the variance of the one-copy
anticommutator. This last identity holds for complex matrices
by expanding the Hilbert–Schmidt square. It proves (6).

To replace the scalar $2\int g_p(s)g_q(-s)d\nu(s)$ by the
target scalar use the [inverse convolution](../clocks/susceptibility.tex#L263).
The product of the Gaussians is centered at $(p-q)/2$ with
factor $\exp(-(p+q)^2/2)$. Shifting its argument by at most
$\pi i$ and differentiating costs $\mathcal P(Z)\exp(2\pi T_*)$
times a Gaussian at the same center, apart from normalization.
The integral of the convolution error on $[-l,l]$ is
$O(\exp(l/4)\sqrt{\varepsilon})$ for $l\ge1$. Summing on
unit intervals gives a scalar error at most
$$
    \mathcal P(Z)e\,(w_p w_q)^{-1/2}
              \exp\big(|p-q|/8-(p+q)^2/2\big).
$$
For $p=v,q=w$ this is $O(\mathcal P(Z)e\,xy)$.
For $p=v,q=-w$ it is at most $\mathcal P(Z)e\,xy^2$
by absorbing the difference $v-w$ in the Gaussian.
The target scalar follows from the exact lattice zeros.
This proves (4) and (5).

## A summable comparison for the parity trace

Use all positive sites $v\le\log(1/e)$, indexed in increasing
order by $j=1,\dots,n$. The list can be empty. In the
following estimates $x=\exp(v/4)$ at the current site,
so $x^4 e\le1$. Write $T=T_v$, $H=T^\dagger T$, $C=TT^\dagger$.
By (4)–(5) we have
$$
 \|T^\dagger S\|_2\lesssim1,\qquad
 \|T S\|_2\lesssim x^{-2},\qquad
 \|H S\|_2\lesssim x^{-1},\qquad
 \|T^2 S\|_2\lesssim x^2 e.                               \tag{7}
$$
Indeed $\tau(C)\le1+\tau(D_v)$ and $x^3 e\le1$.
The second bound follows by the square-root relation in (4).
Use the rational functions
$$
 L(s)=(1+s)^{-1},\quad N(s)=4s/(1+s)^2,\quad
                  g(s)=(s+3)/(1+s)^2 .
$$
Thus $0\le N\le1$ and $s-N(s)=g(s)(s^2-s)$ on $s\ge0$.
For the current site put $Q_j=I-2N(H)$. These are even
Hermitian contractions. Let
$$
 A_j=P Q_1\cdots Q_j,\quad t_j=\tau(A_j),\quad A_0=P,\quad
                  \Delta=\sqrt{2(1-\Re t_n)} .
$$
We claim that for every $0\le m\le n$,
$$
 \left|t_m-t_n\prod_{j=m+1}^n \tanh(v_j/2)\right|
              \lesssim e\big(1+\log(1/e)\Delta\big).       \tag{8}
$$
The proof requires errors summable even when the number
of sites tends to infinity at **fixed** $a$.

### Moving a square root and commuting earlier factors

We use a useful consequence of $\|T S-r S T\|_2\lesssim e$.
For a Lipschitz function $f$ of the singular value, $f(0)=0$,
the same estimate holds for $T$ with its singular values
replaced by $f$, up to the Lipschitz constant. Also
$\|[S,k(H)]\|_2\lesssim e$ if $s\mapsto k(s^2)$ has bounded
Lipschitz constant. To verify both statements write
$T=U_0\operatorname{diag}(s_i)V_0^\dagger$ and put
$X=V_0^\dagger S V_0$, $Y=U_0^\dagger S U_0$. The two
quantities $s_i X_{ij}-r s_j Y_{ij}$ and
$s_j X_{ij}-r s_i Y_{ij}$ have Euclidean norm over the
entries at most $\mathcal P(Z)e$. Their sum and difference
control $(s_i+s_j)(X_{ij}-rY_{ij})$ and
$(s_i-s_j)(X_{ij}+rY_{ij})$. These control the modified
relations directly, using $|s_i-s_j|\le s_i+s_j$ also to
bound $(s_i-s_j)X_{ij}$.

In particular this applies to $L(H),L(H)^2,N(H),g(H)$
for commutation and to $T L(H)^k$ for $k=1,2$ for the
modified square-root relation. The latter operators are
bounded by one in operator norm. For products of earlier
$Q_i$ the commutator with $S$ costs at most
$\mathcal P(Z)(1+v)e$, by telescoping since the number
of earlier sites is at most $C(1+Z)(1+v)$.
Also $\|(Q_j-I)S\|_2\lesssim x^{-2}$ since $N^2(s)\le4s$.
For $A=A_{j-1}$, contraction and summing from the high end
therefore give
$$
 \|(I-A)S\|_2+\|S(I-A)\|_2\lesssim \Delta+x^{-2}.          \tag{9}
$$
Indeed $\|(I-A_n)S\|_2\le\Delta$ and each step changes the
right-weighted norm by at most $\mathcal P(Z)x^{-2}$.
Apply the commutator bound to pass to the other norm.

Hereafter $V_0'$ denotes any ordered subword of earlier
$Q_i$, omitting $P$. We need
$$
 \|[T,V_0']S\|_2\lesssim x^2 e,\qquad
                 \|S[T,V_0']\|_2\lesssim x^4 e.            \tag{10}
$$
For a single earlier site $w$, write $W=T_w$, $H_w=W^\dagger W$,
$L_w=L(H_w)$. Use
$$
 [T,L_w]=L_w(W^\dagger F-DW)L_w,\qquad
                  F=\{T,W\},\qquad D=\{T,W^\dagger\}.
$$
The same formula for the square is a sum with an extra
$L_w$ on either side. Denote these powers on left and right
by $l,h$, respectively. Then
$\|lW^\dagger\|_{\rm op},\|Wh\|_{\rm op}\le1$.
For $lW^\dagger FhS$ commute $h$ with $S$ and apply (4),
using $\|F\|_{\rm op}\lesssim xy$. For $l D W h S$ use
$W h S=y^{-2}S W h+O_2(\mathcal P(Z)e)$ by the singular
value observation, where $O_2$ is a Hilbert–Schmidt bound.
Use $\|D S\|_2\lesssim xy^3 e$ and $\|D\|_{\rm op}\lesssim xy$.
Both terms cost at most $\mathcal P(Z)xy e$.
Sum over the earlier sites using $\sum_{w<v}y\lesssim x$.
In moving any remaining suffix through $S$ one may use
$\|[T,Q_i]\|_{\rm op}\lesssim x$, so these additional terms
cost at most $\mathcal P(Z)(1+v)^2 x e\lesssim x^2 e$.
This proves the first inequality of (10).
For the second move $S$ through the subword and through
$T$ by (4), paying $r^{-1}=x^2$.

### A scalar commutator with extra decay

For $V_0'=Q_1\cdots Q_{j-1}$ we need
$$
      r^2\left|\tau(P[T,V_0']T^\dagger)\right|
                    \lesssim x^{-1/2}e+x^4 e^2.            \tag{11}
$$
Substitute $r T^\dagger S=S T^\dagger+O_2(\mathcal P(Z)e)$.
By (10) the cost of this substitution is at most
$\mathcal P(Z) r x^4 e^2$. We must now estimate
$$
               r\operatorname{tr} T^\dagger S P[T,V_0']S .
$$
Telescope the commutator, writing the prefix of an earlier
site as $U$ (including $P$) and its suffix as $V'$.
Move the suffix through $S$ at a combined cost at most
$\mathcal P(Z)r(1+v)^2 x e$ by (7). It now suffices to
estimate the traces with $[T,L_w]$ expanded as above. For
the $F$ term use
$$
 \begin{aligned}
 \|F h S\|_2&\lesssim xy e,\\
 \|T^\dagger S U l W^\dagger\|_2
                     &\lesssim\min(1,x/y^2).
 \end{aligned}
$$
In the second line use (7) and boundedness of $l W^\dagger$
for the first choice. For the second, bound $T^\dagger$
in operator norm, commute $S$ through $U,l$ and use
$\|S W^\dagger\|_2\lesssim y^{-2}$. The commutation cost
inside the parentheses is $O(\mathcal P(Z)(1+v)y e)$,
bounded by $\mathcal P(Z)y^{-2}$ because $y\le x$,
$x^4 e\le1$. Summing these contributions gives at most
$$
    \mathcal P(Z)e\sum_{w<v}(y/x)\min(1,x/y^2)
                                \lesssim e/\sqrt x
$$
by the two geometric sums on either side of $y=\sqrt x$.

For the $D$ term replace $W h S$ by $y^{-2} S W h$.
The error costs at most $\mathcal P(Z) r e$ times
$$
 \|T^\dagger S U l D\|_2
       \lesssim x\big(x^3y e+(1+v)xy e\big)\lesssim x^4y e
$$
by (4) on $S D$ and the commutators with $S$.
Summing gives at most $\mathcal P(Z)x^3 e^2$.
For the main term use cyclicity to bring $W h V'$ to the
front. We have
$$
 \|W h V' T^\dagger S\|_2
            \lesssim \min(1,x/y^2)+x^4 e .
$$
Indeed the bound by a polynomial alone follows from (7).
To get the other bound, commute $V'$ through $T^\dagger$
by the adjoint of (10) and then through $S$, at total cost
at most $\mathcal P(Z)x^4 e$. Use $W h=L(WW^\dagger)^k W$
for $k=1$ or $2$, and
$\|W T^\dagger S\|_2\le\|T^\dagger W S\|_2+\|D^\dagger S\|_2
\lesssim x/y^2+x^3 y e$.
The other Hilbert–Schmidt factor costs $\|D S\|_2\lesssim xy^3 e$.
With the prefactor $r y^{-2}$ this gives
$\mathcal P(Z)e(y/x)(\min(1,x/y^2)+x^4 e)$.
Summation proves (11).

### Finishing the comparison

With $A=A_{j-1}$ put $p=\tau(AH)$. Moving $A$ past one
$S$ in the trace and using (7) costs at most
$\mathcal P(Z)(1+v)e/x$. Applying (4) twice then gives
$$
 p=\operatorname{tr} T S A S T^\dagger+
           O(\mathcal P(Z)(1+v)e/x)
   =r^2\tau(T A T^\dagger)+O(\mathcal P(Z)e/\sqrt x).
$$
Since $T A=-A T-P[T,V_0']$ and $C=I-H+D_v$, (11) gives
$$
 (1-r^2)p=-r^2 t_{j-1}
          +O\left(\mathcal P(Z)(e/\sqrt x+x^4e^2+e\Delta)\right).
                                                               \tag{12}
$$
Indeed
$|\tau(A D_v)|\lesssim x^3 e+(\Delta+x^{-2})x^4 e$
by (5), (9) and (4). Retaining the actual scalar in (5)
saves a power of $x$ in this step.

We may replace $H$ by $N(H)$ in $p$ within the same error.
Here is the verification. Use
$$
       H-N(H)=g(H)(H^2-H),\qquad
       H^2-H=T^\dagger D_v T-(T^2)^\dagger T^2 .
$$
For the last term,
$\|T^2 g(H)A^\dagger S\|_2\lesssim x^2 e$.
Move $A^\dagger$ through $S$ using $\|T^2 g(H)\|_{\rm op}
\lesssim x$ since $Tg(H)$ is bounded. Then move $g(H)$
through $S$ using $\|T^2\|_{\rm op}\lesssim x^2$ and
apply (7). Thus its contribution is at most
$\mathcal P(Z)x^4 e^2$.

For the other term consider
$$
        \operatorname{tr} S A g(H)T^\dagger D_v T S .
$$
Replace the last $T S$ by $r S T$. The error is bounded
by $\mathcal P(Z)e\|S A g(H)T^\dagger D_v\|_2$.
Here $\|S A g(H)T^\dagger\|_2\lesssim r$ by commuting
$S$ through $A,g(H)$ and using (7), but an operator
bound on $D_v$ alone would lose the decay. Instead write
$$
 S A g(H) T^\dagger D_v
       \simeq A g(H) S T^\dagger D_v
       \simeq r A g(H) T^\dagger S D_v .
$$
In the first replacement the commutator with $A$ costs
$\mathcal P(Z)(1+v)x^2e$ using boundedness of $g(H)T^\dagger$.
The commutator with $g(H)$ costs at most
$\mathcal P(Z)x^3 e$ by the operator norms. The second
replacement costs $\mathcal P(Z)x^2 e$ by (4).
The last norm is at most $\mathcal P(Z) r x^4 e$.
Consequently the total substitution error is at most
$\mathcal P(Z)x^3 e^2$.

By cyclicity the remaining term is
$r\operatorname{tr} T S A g(H)T^\dagger D_v S$.
We have
$$
       \|T S A g(H)T^\dagger+rS\|_2
                \lesssim x^2 e+r(\Delta+x^{-1}).           \tag{13}
$$
In fact replace $T S$ by $r S T$, then $T A$ by $-A T$
using (10) and boundedness of $g(H)T^\dagger$. Next use
$Tg(H)T^\dagger=Cg(C)$, a bounded function of $C$, with
$\|S(Cg(C)-I)\|_2\lesssim x^4 e+x^{-1}$. This follows
from $C-I=D_v-H$ and $|s g(s)-1|\le C'|s-1|$ for
$s\ge0$. Removing $A$ costs (9). This proves (13).
The main scalar $-r^2\tau(D_v)$ is bounded by
$\mathcal P(Z)e/x$. The error from (13), multiplied by
$r\|D_v S\|_2$, is at most
$\mathcal P(Z)(x^4 e^2+e\Delta+e/x)$. This proves the
claimed replacement.

Finally $t_j=t_{j-1}-2\tau(A N(H))$. Multiply (12) by
$2/(1+r^2)$ and substitute to obtain
$$
 |t_{j-1}-\tanh(v/2)t_j|
                    \lesssim e/\sqrt x+x^4e^2+e\Delta.
$$
Since $\sum x^{-1/2}\lesssim1$ and
$\sum x^4\lesssim1/e$ by geometric summation, iteration
gives (8), using $n\lesssim\log(1/e)$ when $n>0$.

In particular the fixed-$a$ estimate follows already.
The product beyond the cutoff differs from one by at most
$\mathcal P(Z)e$. Taking real parts in (8) with $m=0$ gives
$$
 b\le B(1-\Delta^2/2)
                +O(\mathcal P(Z)e(1+\log(1/e)\Delta)).
$$
At fixed $a$ absorb the linear term in $\Delta$ by the
negative quadratic term, using $e^2\log^2(1/e)=O(e)$.
We next recover the factor $B$ in the error to logarithmic
precision as $a\downarrow0$.

## Testing all retained sites with a localized observable

For the uniform estimate the difficulty is that the product
$B\asymp\exp(-Z/8)$ is exponentially small. We will use
(8) on the residual system after extracting an arbitrary
prefix of modes. Only the **observable** will require an estimate uniform in
the final frequency.

### Any fixed prefix, with its frequency cost

For each prefix of $m$ sites of largest frequency $v_m$ we
have a parity-preserving isometry $U_m$ to $m$ bits times a
residual system with parity $J_m$. Put $U_0=I$, $J_0=P$,
$v_0=0$. The extracted parity is $\Pi_m$, the signed lowering
operators are $c_i$, and
$\Gamma_m$ has independent occupations $(1+\exp(v_i))^{-1}$.
For some residual density $\sigma_m$ commuting with $J_m$,
$$
 \begin{aligned}
 U_mP&=(\Pi_m\otimes J_m)U_m,\\
 \|U_m R U_m^\dagger-\Gamma_m\otimes\sigma_m\|_1
       +|\operatorname{tr}J_m\sigma_m-t_m|
                 &\lesssim \exp(Cv_m)e,\\
 \|(U_m T_{v_i}-c_i U_m)S\|_2+
 \|(U_m T_{v_i}^\dagger-c_i^\dagger U_m)S\|_2
                 &\lesssim \exp(Cv_i)e\qquad (i\le m).
                                                               \tag{14}
 \end{aligned}
$$
Here $C$ is absolute, with arbitrary **fixed** enlargement
allowed between estimates. The last line depends on the site
being tested, independently of the number of later sites.

We detail how the [thermal reset extraction](Normal-Rigidity.md#extracting-all-the-bits)
gives (14). On a prefix ending at frequency $v$, all local
anticommutator errors, including adjoint-adjoint errors,
are bounded by $\mathcal P(Z)\exp(Cv)e$ from (6) and the
scalar comparison. Operator norms and those conjugated by
$S^{-1}(\cdot)S$ are bounded by $\mathcal P(Z)\exp(Cv)$.
Polynomial reduction of any fixed number of letters thus
preserves the indicated error type. Use the
[linear polar estimate](Entropy-Transition.md#extract-before-using-the-per-bit-errors)
$|\mathbf1_{s\ge1/\sqrt2}-s|\le C s|1-s^2|$ on singular
values and $T-TT^\dagger T\simeq0$ and its adjoint to retain
linear errors for both norm directions. Here $\simeq$ uses
the error type just stated. Each column of four thermal
resets obeys the square-root commutation estimate by (4)
and its adjoint, with inverse occupation ratio costing at
most $\exp(v/2)$. Its dual row of rescaled operators has
norm one exactly. Thus the right-appending estimate (8) in
the linked proof has multiplicative factor one, so the
errors accumulate additively. For the intertwining at site
$i$ we move only through **earlier** bits. Later bits form
an isometry. This gives the last line of (14) since the
number of sites through frequency $v$ is $O((1+Z)(1+v))$.

The [square-root recovery](Normal-Rigidity.md#recovering-the-state-from-the-extracted-matrices)
then gives the state assertion. Indeed each signed lowering
relation on $U_m S U_m^\dagger$ bounds the off-diagonal
blocks at that bit and, on the diagonal, bounds the distance
to a bit factor proportional to $(1,\exp(-v_i/2))$. The
projections onto those factors commute. The loss in
Hilbert–Schmidt norm is at most a factor $O(1+\sqrt m)$
times the largest error, and squaring the recovered state
root costs at most a constant in trace norm. If this estimate
is larger than a fixed constant use any even residual density.

Finally $Q_i$ intertwines with the sign of bit $i$ up to
the prefix error. Indeed $N(H)-H=g(H)(H-H^2)$, and the
quadratic $H$ intertwines by the last line of (14) and the
right-multiplier bound for $T_{v_i}$. Multiply these
intertwinings, moving suffixes of the bounded $Q_i$ past
$S$ with total cost at most $\mathcal P(Z)m^2 e$ by the
singular value observation. We obtain
$U_m Q_1\cdots Q_m\simeq(\Pi_m\otimes I)U_m$ in weighted
norm. Parity transport and the state assertion give the
remaining scalar estimate in (14).

The maps are consistent as the prefix is extended. A later
extraction acts on the residual space, controlled by the
parity of the earlier replacement bits in the phase of
[the extraction formula](Normal-Rigidity.md#extracting-all-the-bits).
It is the identity on the earlier **extracted** bits. Thus
any observable on the first $m$ extracted bits has exactly
the same pullback by $U_n$ as by $U_m$.

### A whole ordered word

Write $R_*$ for the full product of thermal occupations,
$P_*$ for its ordinary parity and $V_*$ for its signed flip
reflection, with no spectator. Thus
$\operatorname{tr}R_*P_*=B$. Consider the even packets
$g_j$ and skew partners $d g_j/r_j'$ of the
[ordered argument](Normal-Rigidity.md#recovering-the-two-sector-weights)
on the shifted lattice, where $d(s)=\tanh(s/2)$.
Here packet indices are independent of the prefix indices.
Each filter $\phi$ is a polynomially bounded superposition
of $\exp(-s^2+\lambda s+ius)$ with $\lambda=\pm1/2$ and
$|u|\le T_*$. Use $X_*(\phi)$ for the corresponding
operator on the ideal product, given by the signed lowering
and raising series with coefficients
$\sqrt{w_v}\phi(\pm v)$ at each positive site.

More precisely fix small $\xi>0$, put $T'=(1-\xi)T_*$
and use all batches ending at $T_j=kH\le T'$ for a fixed
batch step $H$. The cited construction gives the following
properties for all sufficiently small $a$.

* The $g_j$ are orthonormal for $\nu_a$ and the $r_j'$
  are the norms of $d g_j$ for this law. They belong
  to a compact interval $J\subset(0,1)$.
* A batch has at most $A H$ filters of time at most $T_j$,
  and $\sum-\log r_j'\ge(\pi/4-\xi)H$ in each batch.
* The [two local estimates](../clocks/susceptibility.tex#L482)
  hold in $L^2(\nu_a)$ with tolerance $\delta>0$, arbitrarily
  small **after** fixing $J,A$. The shifted version follows
  by the same contour shift and triangular Gram–Schmidt as
  in the cited ordered argument. The Poisson error is
  $\mathcal P(Z)\exp(-\pi/a+2T')$. There is no condition
  at zero.

Let $N_0$ be the number of packets and set
$$
 B_j=X(g_j),\qquad D_j=X(dg_j/r_j'),\qquad
                       L_j=\widetilde D_j\widetilde B_j ,
$$
where the tildes clip the Hermitian $iD_j,B_j$ at radius
one and undo the factor $i$. Write $E_j=\exp(2\pi T_j)
\sqrt\varepsilon\le e$. By the
[filtered square-root estimate](../clocks/susceptibility.tex#L237)
the clipped and raw factors differ by $O(\mathcal P(Z)E_j)$
in weighted norm. Indeed the squares of the Hermitian
operators differ from identity by that much. The proof
applies to the shifted lattice since it uses just the gain
defect and the transform remainder with $W_{\rm ref}\asymp1$.
The [change-of-state bound](../clocks/magnetic.tex#L438),
as applied [here](../clocks/susceptibility.tex#L544), gives
for any operator $D$ out of the original space
$$
 \|D L_j S\|_2\le (1+C_J\delta)\|D S\|_2+
                 \mathcal P(Z) E_j\|D\|_{\rm op}.           \tag{15}
$$
Indeed there is an operator $Y_j$ of norm at most
$1+C_J\delta$ with $\|L_j S-SY_j\|_2\lesssim E_j$.
Put $F_0=(1+C_J\delta)^{N_0}$.

We need the following estimate for **any** ordering $L$ of
the $N_0$ pairs, with $L_*$ the same word for the ideal product:
$$
 \left|\tau(P L)-t_n\operatorname{tr} R_*P_* L_*\right|
                 \lesssim F_0 e(1+\log(1/e)\Delta).        \tag{16}
$$
The precision in $e$ is crucial. In particular, bounding the
error of the whole state by the second line of (14) at $m=n$
would lose this precision.

First put $W=\log(1/e)$. For each packet filter $\phi$ above,
$$
 \left\|X(\phi)-\sum_{v>0,\,v\le W}
       \sqrt{w_v}\big(\phi(v)T_v+\phi(-v)T_v^\dagger\big)
                                                     \right\|_R
                  \lesssim e.                              \tag{17}
$$
The scalar multiplier $\rho$ of this difference vanishes at
every retained site of either sign. Both $|\rho(s)|$ and
$|\rho'(s)|$ are at most $\mathcal P(Z)\exp(-c s^2)$ by the
Gaussian weights, the derivative bound for sinc and summation
over the lattice. For $a\le1$ if the nearest lattice site
is retained, the derivative bound gives
$|\rho(s)|\lesssim\exp(-c' s^2)|\cos(T_*s)|$ by the distance
to that site. Use (3). Otherwise $|s|\ge W-a$, and the
Gaussian is bounded by $C e$ there, also for $W\le2$.
This proves (17) by integrating $2|\rho|^2$ against $\nu$
as an upper bound for the squared norm.

Let $X_{*,m}(\phi)$ denote the ideal series restricted to
the first $m$ sites. These truncated factors are contractions
by the exact anticommutation relations for the signed bits
and the normalization and symmetry of the two filters.
The last line of (14) and (17) give
$$
       \|(U_n X(\phi)-X_{*,n}(\phi)U_n)S\|_2\lesssim e.
$$
Indeed the Gaussian sum with the extra factor $\exp(Cv)$
is bounded by a polynomial in $Z$. The same estimate holds
for the pair $L_j$ and its ideal truncation. First use the
raw product, moving through one right factor using its
$S^{-1}(\cdot)S$ bound. Then clip the left factor before
the right using the same bound. For the word the cost is
at most $\mathcal P(Z) F_0 e$ by telescoping. Each pair
difference has operator norm at most two even after appending
any suffix of clipped pairs, so (15) propagates its error
through that suffix. The prefix consists of contractions.

Write $O_m$ for the full word with every ideal factor
truncated to $m$ sites. Use increments
$D^{(0)}=O_0$, $D^{(m)}=O_m-O_{m-1}\otimes I$ for $m\ge1$.
By telescoping over the contractive factors,
$$
             \|D^{(m)}\|_{\rm op}\lesssim\exp(-c v_m^2).
$$
In particular $O_m$ converges in operator norm to $L_*$
upon inclusion into the whole product. By consistency of
the isometries and exact parity transport, the contribution
of $D^{(m)}$, $m\le n$, in the extracted expectation of
parity times $O_n$ equals
$$
 \operatorname{tr} U_m R U_m^\dagger
                      (\Pi_m D^{(m)}\otimes J_m).
$$
By (14) this is within $\mathcal P(Z)\exp(Cv_m)e
\|D^{(m)}\|_{\rm op}$ of
$t_m\operatorname{tr} \Gamma_m\Pi_m D^{(m)}$.
By (8) we may replace $t_m$ by
$t_n\prod_{j>m}\tanh(v_j/2)$ at cost at most
$\mathcal P(Z)e(1+W\Delta)\|D^{(m)}\|_{\rm op}$,
since extending the product past $n$ costs at most
$\mathcal P(Z)e$. The resulting expression is precisely
$t_n\operatorname{tr}R_*P_* D^{(m)}$ by independence.
Sum the Gaussian bounds and include the omitted ideal tail
$m>n$ at cost $\mathcal P(Z)e$. This proves (16).

## Subtracting the ordered recurrences

For $Q$ a word of the preceding $j-1$ pairs in any order
let $F(Q)=\tau(PQ)$. By the
[ordered trace calculation](../clocks/susceptibility.tex#L573)
before taking absolute values,
$$
 F(Q)=\tfrac{r'_j}2\big(F(L_j Q)+F(Q L_j)\big)
                            +O(\mathcal P(Z)F_0 E_j).
$$
Indeed $[R,B_j]=r'_j\{R,D_j\}$ holds entrywise. Multiply
on the left by $B_j P Q$ and take the trace. Commuting
$B_j$ through $Q$ requires anticommutation only with
each earlier $B_i,D_i$, given by the filtered estimate
with zero target scalar by orthonormality and parity of
the filters. Fixed-length products with raw factors cost
polynomials, clipping costs the same error as the square
relations and (15) handles the suffixes. On the full
ideal product the analogous recurrence holds exactly.
All series there converge absolutely in operator norm
and the commutator identity follows entrywise on the
thermal basis.

Subtract $t_n$ times the ideal recurrence from the actual
one. Put $a_j=\prod_{i\le j} r_i'$, $a_0=1$ and
$\lambda=\pi/4-\xi$. By (16) at the terminal words,
$$
 |b-t_n B|\lesssim F_0
       \left(a_{N_0} e(1+W\Delta)+\sum_{j=1}^{N_0}a_{j-1}E_j\right).
$$
Here $a_{j-1}\le\exp(\lambda H-\lambda T_j)$ and
$a_{N_0}\le\exp(\lambda H-\lambda T')$.
Since $E_j=e\exp(-2\pi(T_*-T_j))$ and $2\pi>\lambda$,
this gives
$$
          |b-t_n B|\lesssim F_0\exp(-\lambda T') e(1+W\Delta).
$$
Given $\eta>0$, choose $\xi$ small, then $\delta$ small
with $A,J$ fixed. Since $N_0\le A T'$ and
$T'=(1-\xi)Z/(2\pi)$, we have
$$
 b\le B(1-\Delta^2/2)
     +C_\eta \exp((-1/8+\eta/3)Z)e(1+W\Delta).
$$
Now $B\asymp\exp(-Z/8)$ by the
[midpoint estimate](../clocks/susceptibility.tex#L940).
Completing the square in $\Delta$ costs at most
$C_\eta\exp((-1/8+2\eta/3)Z)e^2 W^2$.
Since $e W^2$ is bounded, (2) follows.
## A uniform supporting inequality at the lattice scale

There is a constant-factor bound without any loss in the
exponent once $h$ is at least a sufficiently large constant
times $u^{1/8}$. On **either** branch let $t_a$ be the
reference coherence, and allow arbitrary actual coherence
$t'$ in the input range. With absolute constants and all
sufficiently small $a$,
$$
 E_{\rm sq}(\rho_{b,t'})\ \ge\
 f(t_a)+f'(t_a)(t'-t_a)+c|b|^{16}-u^2 .                   \tag{18}
$$
This saves the factor $Z$ that would result from using the
critical tangent at $t'=t_a$. On the shifted branch an error
of order $u^2$ is necessary, by taking $t'=t_a$ and $b=B(t_a)$.

Here is a direct transfer of the
[even determinant proof](../clocks/sharp.tex#L188).
For an extension within $\varepsilon$ of this tangent put
$$
 D=\varepsilon+u^2,\qquad T=\frac{\log(1/D)}{4\pi}
                           \le T_*=\frac{\pi}{2a}.
$$
We may assume $T$ large since $|b|\le1$. We use the **continuous**
packet Gram matrices unchanged. It suffices to verify the
[filter estimate used there](../clocks/sharp.tex#L143)
for the continuous scalar measure
$m(s)\,ds=\operatorname{sech}(s/2)\,ds/(2\pi)$ with the
above $T$. After that step the
[construction and determinant](../clocks/sharp.tex#L328)
involve only this scalar measure. The
[transport](../clocks/sharp.tex#L701),
[nested products](../clocks/sharp.tex#L912) and
[trace recursion](../clocks/sharp.tex#L986) use only that
estimate, the exact commutator identity for $R$ and the
parity rules. In particular there is no need to realize an
orthonormal family of lattice filters right at the last
Fourier period.

For two elementary Gaussian-polynomial terms of scales
$H,J$ as [specified in that proof](../clocks/sharp.tex#L143)
write their time modulations as $p,q$. They satisfy
$$
              |p-q|\le2T-0.98(H+J).
$$
The same gain and transform argument, using the lattice
measure $\nu_a$ for the scalar term, costs at most
$$
 C(HJ)^C\exp(\pi|p-q|)\sqrt\varepsilon
                       \le C(HJ)^C\exp(-0.98\pi(H+J))
$$
in both weighted norms. Indeed the two-line estimate for a
single pair of Gaussian terms uses only their time difference,
as in the [quantitative filtering bound](../clocks/sharp.tex#L157).
In the scalar comparison the only possible extra time factor
comes from differentiating the modulation in the inverse
convolution. Integrating first on the imaginary segment costs
at most $\int_0^\pi(1+|p-q|)\exp(y|p-q|)\,dy\le C\exp(\pi|p-q|)$.
The transform primitive estimate is uniform since the
reference transform is bounded above and below on either
branch. Translations by $O(\log H)$ and $O(\log J)$,
fixed polynomials and modular conjugations cost only powers
of $HJ$.

To change the scalar to the continuous one, use Poisson
summation on the product of the two terms, the second at
$-s$, times $m(s)$. At mesh $2a$ the nonzero harmonics
occur at $2\ell T_*$, $\ell\ne0$, with a phase of modulus
one for either offset. Shift the contour in the decaying
direction a distance $\lambda=3.12<\pi$, strictly within the
strip of analyticity of $m$. After removing the modulation
the shifted Gaussian integral is bounded by $C(HJ)^C$.
Consequently the error is at most
$$
 C(HJ)^C\sum_{\ell\ne0}
       \exp(-\lambda(2|\ell|T_*-|p-q|))
                  \le C'(HJ)^C\exp(-0.98\lambda(H+J)).
$$
Normalizing the lattice sum costs $O(\exp(-2\pi T_*))$
times a polynomial in $HJ$, by Poisson summation for $m$
itself. Since $H,J\le T$ and $0.98\lambda>3$, we get
the required error $C\exp(-3(H+J))$ even including the
allowed polynomial coefficient sums. Each scale pays for
its own coefficients, independently of $T$.

The cited recursion now gives
$|b|\le C\exp(-\pi T/4)=C D^{1/16}$. Pass to the infimum
and rearrange, obtaining (18).


## From the supporting estimate to the bias law

At fixed $a$ the lower bound is immediate from (8)
and the absorption following it. For the upper bound
increase $v_1$ to $v_1+s$ with $s>0$ small, keeping
all later sites. The derivative at zero of the product
of the $\tanh(v_j/2)$ is strictly positive. Adjust the
first two combined masses by opposite amounts $O_a(s)$
to keep the mean of $\operatorname{sech}(v/2)$ fixed.
They remain positive since the two original masses
are positive and the two locations distinct. In the
[atomic cost bound](../clocks/susceptibility.tex#L688)
the sine term is $O_a(s^2)$ and the transform changes by
$O_a(s\min(y^2,1))$. For the latter, the finitely many
affected kernels have bounded location derivatives on
the compact range in question, are even in $y$ and take
value one at $y=0$. The transform ratio stays bounded
above and below. The [parity construction](../clocks/susceptibility.tex#L711)
therefore gives $G(b,t)\le C_a h^2$ on choosing $s=O_a(h)$.

For the uniform assertion take finite extensions approaching
the infimum, removing regularization before passage to the
infimum. If $G<u^2$, (2) gives for any $\alpha>0$
$$
                         G\ge c_\alpha h^2 u^{7/4+\alpha}.
$$
Also (18) at the given coherence gives $G\ge c|b|^{16}-u^2$.
If $h^8\ge K u$ with $K$ sufficiently large, this gives
$G\ge c' h^{16}$, matching the upper bound to constant
factors. Otherwise $u+h^8\le(1+K)u$. Use the first bound
with $\alpha=\eta$ when $G<u^2$. When $G\ge u^2$ use
$h^2\le K^{1/4}u^{1/4}$ in this same range. Both give
$G\ge c_\eta h^2(u+h^8)^{7/4+\eta}$.
Together with the cited uniform upper bound this proves
(1), since $|t-t_*|\asymp Z u$ on either side by
[the lattice series](sech.tex#L368).
