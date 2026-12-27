# The sharp transition in stability of a squashing memory

**Eidetic Arithmetic research programme — Jason Gray and Nick Etz.**

## What is determined by near equality

Use the [dephased Bell pair, bias interval and lattice spacing](Memory-Law.md#the-dimension-law).
Take $0<t<1$, $t\ne 2/\pi$, and let $B(t)$ be the maximum
absolute bias at unchanged cost, zero on the centered branch
$t>2/\pi$. Write $f(t)=E_{\rm sq}(\rho_{0,t})$ and use nats.
The [fixed-coherence rigidity theorem](../arithmetic/thermal-rigidity.tex#L134)
classifies all optimal normal extensions, up to an isometry on
the conditioning memory.

* For $t<2/\pi$ take the two canonical extensions at biases
  $\pm B(t)$ in proportions $(1\pm b/B(t))/2$. Keep the choice
  in orthogonal memory sectors. In each sector append an
  arbitrary independent state to the memory.
* For $t>2/\pi$ use the single canonical extension at bias zero
  and append an arbitrary independent state.

The [least mixed spectrum](squashing-audit.tex#L667) is attained
by using pure appended states. The classification includes all
off-diagonal blocks of the extension. The isometry acts on the
memory alone, with the two input labels held fixed.

**Theorem.** Put $L=\log(1/\varepsilon)$ and $z=\pi^2/a$.
Fix $0<\delta<1/2$. Uniformly for sufficiently large $L$:

* If
$$
                      z\le(1/2-\delta)L,                   \tag{1}
$$
  every normal extension of $\rho_{b,t}$ of cost at most
  $f(t)+\varepsilon$ is within $C_\delta\varepsilon^{c_\delta}$
  in trace norm, after a memory isometry, of a model on the
  list at the same $t$. Its bias can be prescribed as the
  nearest point to $b$ in $[-B(t),B(t)]$. In particular
$$
       (|b|-B(t))_+\le C_\delta\varepsilon^{c_\delta}.       \tag{2}
$$
* If $z\ge(1/2+\delta)L$, for **every** bias in that interval
  there are extensions of cost at most $f(t)+\varepsilon$ whose
  trace norm distance to **every** exact optimizer at this $t$
  is at least $2-C_\delta\varepsilon^{c_\delta}$, even allowing
  separate embeddings in a common memory and any model bias.

Here $c_\delta>0$. The constants do not involve the memory
dimension or entropy. We also give a uniform entropy consequence.
Thus the dividing constant in $aL$ is $2\pi^2$. This does not
decide the finer transition when $z/L\to1/2$. At the critical
point itself there is [no normal optimizer](../clocks/normal-squashing.tex#L83).

We give an independent proof of the fixed-parameter statement
along the way. Three steps allow the parameters to move.
[Use the long interval of modular times](../clocks/magnetic.tex#L242)
to resolve exactly one lattice period. Reset each extracted
bit to its thermal law, so right multiplication has cost one.
Finally [order the frequency windows](../clocks/magnetic.tex#L510)
to compare the two parity expectations to **relative** precision
on the scale of the shrinking bias interval.

## The canonical extension

Use the [normal model](../clocks/normal-squashing.tex#L263) on the
space of finite occupation sets. Each positive frequency
$\omega=2a(j+\beta)>0$, $j\ge0$, has a bit with probability
$(1+e^\omega)^{-1}$ of occupation. On the centered branch include
the frequency-zero bit with equal probabilities. The state
$\Gamma$ is the product of these laws. Put $\Pi=(-1)^{\#\text{occupied}}$.
The reflection $W$ is the sum of the signed bit flips with
coefficients $\sqrt{w_\omega}$, where $w_\omega$ is the combined
mass of the two frequencies $\pm\omega$ in $\nu_a$ from
[the frequency calculation](Memory-Law.md#the-two-estimates-on-a-nearly-optimal-memory).
Use the single mass for frequency zero. A sign is the parity
of earlier occupations. Order the positive sites increasingly.
On the centered branch we let the sign of the zero flip count
**all** positive occupations, and the positive flips ignore the
zero bit. This amounts to moving the zero bit to the other end,
implemented by multiplying a basis vector by the parity of its
positive occupations when the zero bit is occupied. The sum
converges in operator norm by anticommutation.

Allow a spectator state $\sigma$ with a commuting sign $J_0$
on the shifted branch, and use $J_0=I$ on the centered branch.
Set

$$
 R_*=\Gamma\otimes\sigma,\qquad P_*=\Pi\otimes J_0,\qquad
                        V_*=W\otimes I .
$$

In the positive space of $P_*$ take $A_*=R_*|_+$,
$B_*=(V_*R_*V_*)|_+$. For positive trace-class $A,B$ of total
trace one write

$$
       \Omega(A,B)=\begin{pmatrix}
          A&\sqrt A\sqrt B\\ \sqrt B\sqrt A&B
       \end{pmatrix}                                      \tag{3}
$$

using the labels $00,11$. This is positive by its column
factorization. The canonical state is $\Omega(A_*,B_*)$.
Its bias is $B(t)\operatorname{tr}\sigma J_0$ on the shifted
branch and zero otherwise. The two signs of the spectator simply
choose the two parity splittings. In the negative sector the
splitting interchanges the two labels, with the memory spaces
identified by $W$. This proves the equivalence with the list
above. These constructions attain $f(t)$ by
[the parity splitting and its entropy identity](../clocks/normal-squashing.tex#L331).

## The off-diagonal block

For now assume $a\le\kappa L$ with $\kappa>0$ sufficiently
small in terms of $\delta$. Use finite systems and purify the extension as
$|00\rangle v_0+|11\rangle v_1$. Regard $v_i$ as matrices
$T_i$ from the conjugate of the purifying space to the memory.
Let $A=T_0T_0^\dagger$, $B=T_1T_1^\dagger$, and write
$T_0=\sqrt A U_0$, $T_1=\sqrt B U_1$ by polar decomposition, padding both spaces by zeros to a common
dimension and extending the partial isometries to unitaries.
Let $m_E=2\operatorname{tr}\sqrt A\sqrt B$ and define $m_F$
by the analogous reductions on the other side. Put $D=U_0U_1^\dagger$.
Expanding the Hilbert–Schmidt square gives

$$
 \|A^{1/4}(I-D)B^{1/4}\|_2^2=(m_E+m_F)/2-t.                \tag{4}
$$

Indeed $m_F/2=\operatorname{tr}\sqrt A D\sqrt B D^\dagger$
and $2\Re\operatorname{tr}T_0 T_1^\dagger=t$.

By the [supporting inequality with remainder](sech.tex#L211)
applied separately to both sides, each gain defect and each
transform remainder is at most $2\varepsilon$, while (4) is at
most $\varepsilon/f'(t)$. The slope $aP_a/4$ (writing $P_a$ for the lattice sum) is bounded below
by $c e^{-a}$ by the lattice sum. Schatten Hölder with exponents
$4,2,4$ now bounds
$\|\sqrt A(I-D)\sqrt B\|_1$ by the square root of (4).
Thus the extension is within $C e^{-cL}$ of $\Omega(A,B)$.
In particular the phases in (3) are forced.

Work on $\mathcal H=E\oplus E$ with $R=A\oplus B$, $P$ the sign
of the two blocks and $V$ the exchange. Then $PR=RP$, $PV=-VP$.
For technical convenience mix $R$ with an arbitrarily small
proportion of the normalized identity. We can ensure the estimates
above with twice the defect allowances and a change in (3) below
$e^{-L}$ by square-root continuity. This makes $R$ faithful.
In particular the estimates on the
[modular orbit](Memory-Law.md#resolving-the-lattice-frequencies-uniformly)
apply with absolute constants. They use (3) of that proof for this
one block, which the two individual defect estimates supply.

## Resolving individual annihilation operators

Write $V(u)=R^{iu}VR^{-iu}$ and $\|X\|_R=\|X\sqrt R\|_2$.
Use $\nu,\nu_a$ for the actual and target symmetric log-ratio
laws of [the frequency calculation](Memory-Law.md#the-two-estimates-on-a-nearly-optimal-memory).
The following bounds use $C,c>0$ that may change and may
depend on $\delta$. We write $\mathcal P(L)$ for polynomial
bounds. We keep the precision in the time parameter for later use.

### The length of the time interval

For $a\le1$ put $s=L/2-\pi|u-v|$. Then
$$
 \|\sqrt R(\{V(u),V(v)\}-2\widehat\nu(u-v)I)\sqrt R\|_1
                         \le \mathcal P(L)e^{-s/3}.         \tag{5}
$$
This is the [sandwich estimate](../clocks/magnetic.tex#L242)
with the lattice in place of the continuous target.
Here are the details of the change. Let $H,H_a,W_a,q$ be as in
[the uniform scalar comparison](Memory-Law.md#resolving-the-lattice-frequencies-uniformly).
There $W_a\in[e^{-1},e]$, $q\le e\cosh(w/2)$ and
$H-H_a=-u'W_a(w/2)(q-1)$ for $w>0$, $u'=1/\sinh(w/2)$.
Thus Cauchy–Schwarz against the transform remainder gives
$$
 \int_{-w}^w |H-H_a|\,dx\le C e^{-L/2+w/4},\qquad
 \nu\{|x|\ge w\}\le C(e^{-w/2}+e^{-L/2+w/4}),\quad w\ge1.
$$
For the second bound use monotonicity on $[w-1,w]$ and
$1-H_a(w)=O(e^{-w/2})$. These are exactly the two scalar
inputs used in [the proof](../clocks/magnetic.tex#L273).
In particular the two-copy relative entropy loss is at most
twice the individual gain defect. The raw resolvent error
is $O(\sqrt L e^{-s})$ and one right multiplication cut at
$4s/3$ costs at most $\mathcal P(L)e^{-s/3}$ for $s\ge1$.
No assumption on the mean of the individual block is required.

For a Gaussian $G(x)=e^{-d(x-y)^2+\lambda x+ihx}$ with $d>0$
fixed, $\lambda$ real bounded, we also have
$$
 \left|\int G\,d(\nu-\nu_a)\right|
     \le C(1+|h|)e^{C|y|}e^{-L/2+\pi|h|}.
$$
Indeed $H'=K*\nu$ for $K(x)=\tfrac12\operatorname{sech}^2(x/2)$.
Use the [inverse convolution](../clocks/magnetic.tex#L217)
$\psi(x)=(4\pi)^{-1}\int_{-\pi}^\pi G(x+iv)\,dv$,
so $K*\psi=G$. Integrate by parts against $H-H_a$ on the
line. The derivative has a Gaussian bound centered at $y$
times $C(1+|h|)e^{C|y|+\pi|h|}$, which gives the claim on
summing over unit intervals.

In the eigenbasis of $R$ write $X(g)_{kl}=g(\log(r_k/r_l))V_{kl}$.
For filters $g,h$ that are superpositions of the preceding
Gaussians of total absolute coefficient at most $\mathcal P(L)$,
centers of absolute value at most $Y$ and modulation frequencies
of absolute value at most $T\le L/(4\pi)$, put
$$
 E_T=\exp(-(L/2-2\pi T)/6).
$$
Take the widths from a fixed finite set. Then
$$
 \left\|\{X(g),X(h)\}-2\int g(x)h(-x)d\nu_a(x)\, I\right\|_R
                           \le \mathcal P(L)e^{CY} E_T .
$$
Indeed integrating (5) costs at most $\mathcal P(L)e^{CY}E_T^2$
in the sandwich norm by Gaussian tails in time, and replacing
the resulting scalar costs at most $\mathcal P(L)e^{CY}E_T^6$
by the scalar estimate on products. For the difference $D$
use $\|D\|_R^2\le\|\sqrt R D\sqrt R\|_1
\|R^{-1/2}D\sqrt R\|_{\rm op}$. The last factor is at most
$\mathcal P(L)e^{CY}$ by Fourier inversion, since conjugation
multiplies filters by $e^{-x/2}$. This also bounds the cost of
any fixed number of left or right multiplications by these
operators, with possibly different $C$ and polynomial.
This is [the filtered estimate](../clocks/magnetic.tex#L353).

For $1<a\le\kappa L$ we only need $T\le\pi/2$.
Use the [shorter interval](Memory-Law.md#passing-from-scalar-to-operator-relations)
with $|u-v|\le c_*L$ and exponential error in $\|\cdot\|_R$
and in the difference of the Fourier transforms. Gaussian
tails give both filtered estimates with $E_T,E_T^6$ replaced
by $e^{-cL}$ for an absolute $c>0$.

### Filters with exact zeros

Choose $\theta>0$ sufficiently small, and take $\kappa$ smaller
still. Keep all positive frequencies $\omega_j\le\theta L$,
in increasing order, and keep zero when present. There are
$O(L^2)$ retained modes. For a retained positive frequency put

$$
  g_\omega(x)=w_\omega^{-1/2}
       e^{-(x-\omega)^2/2}\operatorname{sinc}
                     \left(\frac{\pi(x-\omega)}{2a}\right),
 \qquad T_j=X(g_{\omega_j}),\qquad r_j'=e^{-\omega_j/2},
$$

where $\operatorname{sinc} z=\sin z/z$ with value one at zero.
Use the same function at zero for $T_0^{\rm z}$ if needed.
Write $T_j^\dagger=X(g_{\omega_j}(-\,\cdot\,))$.
These operators are odd under $P$. For them we have

$$
 \begin{aligned}
 \|\{T_j,T_k\}\|_R+
   \|\{T_j,T_k^\dagger\}-\delta_{jk}I\|_R&\le Ce^{-cL},\\
 \|T_j\sqrt R-r_j'\sqrt R T_j\|_2&\le Ce^{-cL}.             \tag{6}
 \end{aligned}
$$

The adjoint-adjoint anticommutators obey the same estimate.
The frequency-zero operator $T_0^{\rm z}$ is Hermitian, approximately squares to one,
approximately commutes with $\sqrt R$ in Hilbert–Schmidt norm,
and approximately anticommutes with the others, with the same
error bounds.

Indeed each kernel vanishes at all other lattice sites.
The sinc function centered at $\omega$ averages $e^{iu(x-\omega)}$
over $|u|\le\pi/(2a)$, so $2\pi T=z\le(1/2-\delta)L$ when
$a\le1$. The lattice sum satisfies $P_a\le C(1+1/a)$, so
$w_\omega^{-1/2}\le C\sqrt{1+L}e^{\theta L/4}$. Absorb this
factor along with the center loss $e^{C\theta L}$ by choosing
$\theta$ small. The scalar for half the anticommutator is
$\int g(x)h(-x)d\nu_a(x)$, which gives $1/2$ for a matched
positive and negative site and one at the zero site paired
with itself. The squared error in the second line of (6) is
at most $2\int|(1-r_j'e^{x/2})g_{\omega_j}(x)|^2d\nu(x)$.
This vanishes under $\nu_a$, so the scalar comparison applies.
Likewise at zero. A fixed number of further multiplications
by the operator and conjugate bounds is harmless on taking
$\theta$ small enough. Products of growing length require a
different argument.

## Extracting all the bits

At each positive mode write $H=T_j^\dagger T_j$ and $T_j=U_j\sqrt H$
in polar form. Put $Q=\mathbf1_{[1/2,\infty)}(H)$, $F=U_j Q$,
$Q'=FF^\dagger$, $r=r_j'$ and $p_d=r^{2d}/(1+r^2)$.
Use the four contractions in the following table. Rows are
indexed by the replacement bit $d=0,1$, columns by the extracted
bit $b=0,1$.
$$
 (K_{j,db})_{d,b}=\begin{pmatrix}
          \sqrt{p_0}(I-Q)&\sqrt{p_0}F\\
          \sqrt{p_1}F^\dagger&\sqrt{p_1}(I-Q')
                       \end{pmatrix}.
$$
Their parities are $d+b$ modulo two. They form one isometric
column when stacked vertically. They also satisfy the exact
dual identity
$$
 \sum_{d,b} r^{2(b-d)}K_{j,db}K_{j,db}^\dagger
  =p_0(I-Q)+p_1 Q'+p_0 Q+p_1(I-Q')=I.
$$

Up to error $Ce^{-cL}$ in both $\|D\sqrt R\|_2$ and
$\|\sqrt R D\|_2$, we can replace $Q,Q',F,F^\dagger$ by
$H,T_jT_j^\dagger,T_j,T_j^\dagger$ respectively.
Indeed (6) gives $\|H-H^2\|_R\le Ce^{-cL}$ by reduction of
four letters, and likewise for $T_jT_j^\dagger$. On $x\ge0$,
$|\mathbf1_{[1/2,\infty)}(x)-x|\le2|x-x^2|$ and
$|\mathbf1_{[1/2,\infty)}(x)-\sqrt x|^2\le C|x-x^2|$.
Apply the second inequality to the two polar squares for the
two norm directions. It follows from (6) and its adjoint that
$$
  \|K_{j,db}\sqrt R-r^{b-d}\sqrt R K_{j,db}\|_2
                           \le Ce^{-cL}.                   \tag{7}
$$
For example $T_j^\dagger T_j\sqrt R\approx rT_j^\dagger\sqrt R T_j
\approx\sqrt R T_j^\dagger T_j$. Inverse factors are harmless
here since $r^{-1}\le e^{\theta L/2}$.

If the zero site is present replace $T_0^{\rm z}$ by an odd
Hermitian unitary $Z_0$ with the same exponential precision
on both sides. Take a unitary polar completion of its off-diagonal
block, possible since the two parity spaces have equal dimension.
The error bound follows by applying $(|x|-1)^2\le(x^2-1)^2$.
In particular $[Z_0,\sqrt R]$ is exponentially small in
Hilbert–Schmidt norm.

For a finite column of operators $D=(D_l)$ on $\mathcal H$ use
$\|D\|_R^2=\sum_l\|D_l\|_R^2$ and the operator norm of the
column. Appending a mode on the **right** does not increase
this operator norm and gives
$$
 \|(D_l K_{j,db})_{l,d,b}\|_R
             \le\|D\|_R+Ce^{-cL}\|D\|_{\rm op}.             \tag{8}
$$
Commute $\sqrt R$ to the left of the last factor by (7).
The dual identity gives the first term exactly. Thus the
additive errors are summed only over the $O(L^2)$ modes.
Resetting every bit to the vacuum would incur a factor
$\sqrt{1+r^2}$ per step in this argument, with product as
large as $\exp(\Theta(L))$ in the transition regime.

For $m$ positive retained modes extract them by the isometry
$$
 U_{\rm ext}v=\sum_{b,d\in\{0,1\}^m}(-1)^{\sum_{i<j}d_i b_j}
       |b\rangle |d\rangle\otimes
              K_{m,d_m b_m}\cdots K_{1,d_1 b_1}v.          \tag{9}
$$
On the extracted bits let $c_j$ lower bit $j$ with the sign of
earlier occupations. Then
$$
 \|(U_{\rm ext}T_j-c_jU_{\rm ext})\sqrt R\|_2+
 \|(U_{\rm ext}T_j^\dagger-c_j^\dagger U_{\rm ext})\sqrt R\|_2
                               \le Ce^{-cL}.              \tag{10}
$$
To verify this, move $T_j$ or $T_j^\dagger$ left across the
factors of earlier bits. Crossing $K_{i,d_i b_i}$ costs the
sign $(-1)^{d_i+b_i}$. At its own bit the column identities
for each $d$ are
$$
       (K_{j,d0},K_{j,d1})^{\mathsf T} T_j
                 \approx (K_{j,d1},0)^{\mathsf T},\qquad
       (K_{j,d0},K_{j,d1})^{\mathsf T} T_j^\dagger
                 \approx (0,K_{j,d0})^{\mathsf T}.
$$
Changing bit $b_j$ in the phase in (9) cancels precisely the
extra signs from earlier $d_i$. Each local error is exponentially
small in $\|\cdot\|_R$. Replace the one column by the indicated
polynomials in $T_i,T_i^\dagger$ using the fixed right-multiplier
bound for $T_j,T_j^\dagger$, then apply (6). Its operator norm
is at most a polynomial times $e^{C\theta L}$. All bits to its
left form an isometry. Bits to its right cost only (8), with
any accumulated signs unitary on the output. Sum the errors.

Let $\Pi_b,\Pi_d$ denote the two bit parities. Moving $T_0^{\rm z}$
through every bit gives $\Pi_b\otimes\Pi_d\otimes Z_0$ on
the output with the same error. Finally
$U_{\rm ext}P=(\Pi_b\otimes\Pi_d\otimes P)U_{\rm ext}$ exactly.
We use residual parity $\Pi_d\otimes P$, and residual reflection
$\Pi_d\otimes Z_0$ when there is a zero bit.

## Recovering the state from the extracted matrices

Put $S=U_{\rm ext}\sqrt R U_{\rm ext}^\dagger$. By (6), (10)
and the adjoint of the second approximation in (10),

$$
                   \|c_j S-r_j' S c_j\|_2\le Ce^{-cL}.
                                                               \tag{11}
$$

This forces $S$ close in Hilbert–Schmidt norm to the square
root of a product, without dividing by the smallest occupation
probability. Indeed in the two by two blocks of bit $j$ the
lowering operator has upper right block the unitary sign of the
preceding bits. The top left block of (11) bounds
$\|S_{10}\|_2$, and $S$ is Hermitian. Deleting all entries
off the diagonal of the extracted bits thus costs at most
$C\sqrt m\,e^{-cL}$ in Hilbert–Schmidt norm, since each deleted
entry differs in at least one bit. In the top right block of
(11) project onto entries diagonal on all other bits. The signs
cancel, so the diagonal list at bit one differs from $r_j'$
times the list at bit zero by at most $Ce^{-cL}$.
For the diagonal list these are distances, up to factors at
most one, to the subspaces with bit factor $(1,r_j')$.
Their orthogonal projections commute, so squared distances to
their intersection are bounded by the sum of squared distances.

Consequently $S$ is within $Ce^{-c'L}$ of
$\sqrt{\Gamma_m}\otimes H$, where $\Gamma_m$ is the product
of the retained positive occupation laws. The coefficient
$H$ is positive by contraction with the nonnegative diagonal
of $\sqrt{\Gamma_m}$, commutes with residual parity and may
be normalized in Hilbert–Schmidt norm at the same error.
On the centered branch $S$ also approximately commutes with
$\Pi_b\otimes(\Pi_d\otimes Z_0)$ by the zero relation in (10). Identify the
residual space with one qubit times a multiplicity space by
the two anticommuting residual reflections acting as the usual
Pauli $Z,X$. In these coordinates $H$ is block diagonal with
blocks exponentially close in Hilbert–Schmidt norm. Thus we
can include the maximally mixed zero bit in $\Gamma_m$,
leaving a positive residual square root with no further parity
factor.

Embed the extracted positive bits into the full occupation
space by the vacuum on omitted sites. Write $U$ for the
resulting isometry, including the zero-bit identification
when needed. The discarded mass of the lattice and the sum
of the omitted occupation probabilities are both $O(e^{-cL})$.
Indeed the geometric tails above $\theta L$ cost at most
$C(1+1/a)e^{-\theta L/2}/P_a$ for the lattice and
$C(1+1/a)e^{-\theta L}$ for the occupations. Take $\kappa<\theta/2$. Passing to the full
product square root therefore costs $O(e^{-c'L})$.
With the residual density $\sigma$ given by the square of
the final coefficient, we have

$$
 UP=P_*U,\qquad
 \|U\sqrt R U^\dagger-\sqrt{R_*}\|_2\le Ce^{-cL},\qquad
 \|(UV-V_*U)\sqrt R\|_2\le Ce^{-cL}.                       \tag{12}
$$

For the last estimate, approximate $V$ by the sum of
$\sqrt{w_\omega}(T_j+T_j^\dagger)$ over the retained positive
sites, including $\sqrt{w_0}T_0^{\rm z}$ when present.
The squared weighted norm of the difference is the integral
of the squared scalar multiplier error against $\nu$, since
the multiplier is even and real. By the Fourier comparison
used for (6) it equals the omitted lattice mass up to an
exponentially small error. There are only polynomially many
products of kernels to compare. Apply (10). The corresponding
tail of the signed flip series has operator norm the square
root of the omitted mass. The zero flip uses the full parity
of positive bits, agreeing with the finite one on the vacuum
embedding. This proves (12).

In these estimates choose $\theta$ small compared with the
exponents available in the filtered bounds, then decrease
$\kappa$ for the tails. The fixed number of local multiplications,
square roots and possible factors $1/r$ only uses a fixed
multiple of $\theta$ in the exponent losses before the tail
estimates. The additive errors in (8) occur with multipliers
at most polynomial times $e^{C\theta L}$ from a **single**
local error. No loss of exponent is iterated per bit.

### One isometry on the actual memory

Let $U_+,U_-$ be the restrictions of $U$ on the two copies
of $E$. From (12) we get
$\|U_+\sqrt A U_+^\dagger-\sqrt{A_*}\|_2\le Ce^{-cL}$,
and the analogous approximation for $U_-\sqrt B U_-^\dagger$
in the negative space. Also

$$
                    \|(U_+-V_* U_-)\sqrt B\|_2\le Ce^{-cL}.
$$

By the triangle inequality and the adjoint estimate with the
same two isometries, $U_+\sqrt B U_+^\dagger$ is within
$2Ce^{-cL}$ of $V_*U_-\sqrt B U_-^\dagger V_*$.
Thus the same memory isometry $U_+$ works for **both** square
roots. Factoring the two columns in (3) and applying
Hilbert–Schmidt Cauchy–Schwarz gives trace norm error $Ce^{-cL}$
for the whole extension, including the error from (4).

Taking the input marginal already proves (2). There is one
more issue on the shifted branch. Write $b'=\operatorname{tr}P_*R_*$.
To set the nearest permitted bias by changing just the spectator
sign probabilities costs at most $|b-b'|/B(t)$ in trace norm,
since the two sectors form an orthogonal direct sum. If necessary
we add an empty sector. The [product at the crossing](Memory-Law.md#crossing-the-critical-point-at-controlled-dimension)
satisfies $B(t)\asymp e^{-z/8}$, so an absolute error bound alone
need not suffice.

## Recovering the two sector weights

We prove on the shifted branch that
$$
              |b-b'|\le C e^{-z/8-cL}.                    \tag{13}
$$
The arbitrarily small regularization of $R$ is harmless.
By (12) we need only treat $z\ge\gamma L$ for a sufficiently
small fixed $\gamma>0$. We compare the **signed** trace recurrences
of [the magnetic estimate](../clocks/magnetic.tex#L510) for
the actual and model states. We will stop slightly before
using a full period, when the product of contractions is
already almost $e^{-z/8}$.

Write $d(x)=\tanh(x/2)$. Take the [batches of real even filters](../clocks/magnetic.tex#L588)
$g_j=e^{-x^2}\cosh(x/2)p_j(hx)$, where the $p_j$ are cosine
polynomials. For fixed small $\xi>0$, positive $\eta$ as small
as needed and a fixed step $H$, take all batches up to time
$$
                 T_*=(1-\xi)z/(2\pi).
$$
The batch with time $T_j=kH$ uses frequencies at most $T_j$,
has at most $A H$ filters, and has
$\sum -\log r_j\ge(\pi/4-\xi)H$ with $r_j=\|d g_j\|_{L^2(\nu_a)}$.
The filters are orthonormal in $L^2(\nu_a)$, the $r_j$ lie in
a fixed compact interval $J\subset(0,1)$, and they obey
[the two local estimates](../clocks/magnetic.tex#L438) with
error at most $\eta$ in $L^2(\nu_a)$. The constants $J,A$ may
depend on $\xi$ and are chosen before $\eta$.

Here is why the change from the continuous to the lattice
measure in these assertions is valid. Start with the cited
construction with half the losses $\xi,\eta$. For products of
any two underlying filters $g_i,dg_i$ and $g_j,dg_j$, with
an extra multiplier $e^{\lambda x}$ for $|\lambda|\le 1$,
the unnormalized integrand after including $\operatorname{sech}(x/2)$
is a sum of Gaussians times exponentials, except possibly
for one remaining factor $\operatorname{sech}(x/2)$ in the
product of two $d g$ filters. Shift the Fourier contour by
one unit up or down. Poisson summation at mesh $2a$ then
bounds the difference from the integral by
$\mathcal P(L)\exp(-\pi/a+2T_*)$, exponentially small in $L$.
Indeed all other factors have bounded integrals on these
contours apart from the cosine modulations and polynomial
coefficient sums. The law normalization differs from its
integral normalization by $O(e^{-z})$ by Poisson summation.
Make the filters exactly orthonormal in the discrete law by
Gram–Schmidt in time order. This changes each coefficient
list by exponentially little. For each column the previous
Gram matrix is exponentially close to the identity in row
sum norm, so projection onto that span has exponentially small
coefficient sum and the residual norm is exponentially close
to one. This uses no later frequencies. The norm comparisons
also cover the squares in the local estimates, proving all
assertions.

Set
$$
 B_j=X(g_j),\quad D_j=X(dg_j/r_j),\qquad
 \widetilde Q_j=\widetilde D_j\widetilde B_j
$$
where the tildes clip the Hermitian matrices $B_j,iD_j$ into
$[-1,1]$ before undoing the factor $i$. Use a star for the
analogous filters of $V_*$ on the model, defined by its
signed flips at each lattice site. There clipping is redundant
by the exact anticommutation relations. The KMS identity
$[R,B_j]=r_j\{R,D_j\}$ is exact entrywise, as is its model
counterpart. All the estimates in [the change-of-state lemma](../clocks/magnetic.tex#L438)
hold here with error $\mathcal P(L)E_{T_j}$. Indeed its
hypotheses are precisely the two local estimates, the
filtered anticommutators just proved with $Y=0$, and
polynomial bounds for the filters and their conjugates.
In particular
$$
 \|D\widetilde Q_j\|_R\le(1+C_J\eta)\|D\|_R
                  +\mathcal P(L) E_{T_j}\|D\|_{\rm op}.     \tag{14}
$$
The coefficient $C_J$ depends only on $J$. Clipping of the
raw factors changes them by at most $\mathcal P(L) E_{T_j}$
in weighted norm, since their Hermitian squares differ from
identity by that much.

We will need one further estimate, uniformly for all the
selected packets:
$$
 \|(U\widetilde Q_j-Q_{j,*}U)\sqrt R\|_2\le Ce^{-c_1 L}
                                                               \tag{15}
$$
where $c_1>0$ can be fixed before $\xi,\eta$. To see this,
expand $X(g)$ for $g=g_j,dg_j/r_j$ in the resolved
operators $T_i,T_i^\dagger$ with coefficients
$\sqrt{w_{\omega_i}}\,g(\pm\omega_i)$, respectively.
The multiplier agrees at all retained sites. The squared
weighted error is at most twice the integral of its squared
scalar error against $\nu$. Under $\nu_a$ the omitted tail
is exponentially small. The same scalar comparison as in (6)
applies to the products since all times are at most $\pi/(2a)$
and all centers at most $\theta L$. Apply (10) and the analogous
exact expansion on the model, whose omitted tail has operator
norm bounded by the sum of the absolute omitted coefficients
with Gaussian decay. This intertwines each raw factor. For
the product, use the polynomial right-multiplier bound for a
single raw factor and then clip. The exponents depend only
on the original slack $\delta$ and the choices $\theta,\kappa$,
since (1) gives $E_{T_j}\le e^{-\delta L/6}$. Polynomial
constants can depend on the packet parameters.

For a word $Q$ of the first $j-1$ clipped pairs, in any order,
write $F(Q)=\operatorname{tr}RPQ$. The [ordered trace calculation](../clocks/magnetic.tex#L540)
**before taking absolute values** gives
$$
 F(Q)=\tfrac{r_j}2\big(F(\widetilde Q_j Q)+F(Q\widetilde Q_j)\big)
   + O\left(\mathcal P(L)(1+C_J\eta)^n E_{T_j}\right),
$$
where $n$ is the total number of packets. This follows by
multiplying the KMS identity by $B_j P Q$ on the left and
taking the trace. Move $B_j$ past earlier pairs using the
filtered anticommutators and (14). No commutation among
different $D_i$ is required. For the model the same formula
holds exactly by the signed flips. At the final words of
length $n$ the difference of the two traces is at most
$$
          \mathcal P(L)(1+C_J\eta)^n e^{-c_2 L},
$$
by (12), (15) and telescoping. In detail each local
intertwining difference has operator norm at most two.
Propagate it through the suffix by (14), and use contractions
on the left. Parity is intertwined exactly. We may fix
$c_2>0$ before choosing the packet parameters.

Put $\lambda=\pi/4-\xi$ and $a_j=\prod_{i\le j}r_i$.
Then $a_{j-1}\le e^{\lambda H-\lambda T_j}$ and
$a_n\le e^{\lambda H-\lambda T_*}$. Subtract the recurrences
and iterate. The error in $b-b'$ is bounded by
$$
 \mathcal P(L)(1+C_J\eta)^n
            \left(a_n e^{-c_2 L}+\sum_{j=1}^n a_{j-1} E_{T_j}\right).
$$
Since $\lambda<\pi/3$, the sum is at most
$n e^{\lambda H-\lambda T_*} e^{-\delta L/6}$.
Now $\lambda T_*\ge z/8-O(\xi L)$ and $n\le A L$.
First make $\xi$ small relative to $\min(c_2,\delta/6)$,
then $\eta$ small with $J,A$ fixed. This proves (13)
and thus the assertion about prescribed model bias.

## Wide lattices and normal states

It remains to treat $a>\kappa L$. On the centered branch
$1-t=O(e^{-a})$ by the lattice sum. Any extension is within
$O(e^{-a/2})$ of the balanced pure Bell pair times a memory
state, by projecting a purification onto that pair and
normalizing. The same is true of the centered canonical model.
Attach the memory state as spectator and embed the original
memory with the canonical memory factor prepared in its
corresponding pure direction. More explicitly, the probability
of all positive occupations being empty is $1-O(e^{-2a})$,
and the zero flip has squared coefficient $1-O(e^{-a})$.
Thus in the canonical positive space the all-empty vector
has memory probability $1-O(e^{-a})$. The Bell and vacuum
projections commute and both succeed with probability
$1-O(e^{-a})$, giving the stated comparison. The physical
constraint also gives $|b|=O(e^{-a/2})$.

On the shifted branch $t=O(e^{-a/2})$ and $1-B(t)=O(e^{-a})$.
Convexity gives $f(t)\le t\log2$. Thus the sum of the two
conditional label entropies on $E,F$ is exponentially small
in $L$ by [the purification formula](../clocks/normal-squashing.tex#L151).
Each is nonnegative. In either memory there are orthogonal
projections guessing the label with exponentially small error.
Indeed for subnormalized reductions $A,B$ use the sign of
$A-B$. The success probability is $\operatorname{tr}Y$ where
$Y=(A+B+|A-B|)/2$ dominates both. The conditional entropy
is at least $-\log\operatorname{tr}Y$ by operator monotonicity
of log and nonnegativity of relative entropy of $A+B$ against
$Y/\operatorname{tr}Y$.

Project both memories onto the correct guessing spaces,
controlled by the input labels. The loss is at most the
sum of the two errors. Normalize and trace out $F$. The
result has orthogonal memory sectors with arbitrary conditional
states and no off-diagonal block. Its trace norm distance
from the given extension is exponentially small by the
pure-state overlap formula. Adjust the two probabilities
to the required sign probabilities at the nearest allowed
bias. This costs exponentially little since $1-B(t)=O(e^{-a})$.
Use the two conditional states as spectators. In the positive
sign model the label zero and the empty occupation vector
have joint probability $1-O(e^{-a})$. In the negative sign
model the corresponding label one and the reflected vacuum
have the same joint probability. Embedding the guessing
spaces with those fixed canonical vectors proves the result.

For a normal extension with a possibly infinite-dimensional
memory, project the memory onto increasing finite-dimensional
subspaces and map the discarded part to an erasure flag.
The input is unchanged and these extensions converge in trace
norm upon adjoining the flag. The [uniform conditional continuity
bound](../clocks/normal-squashing.tex#L151) gives convergence of
the costs. Choose errors in the approximation small compared
with $\varepsilon$ and apply the finite proof with twice its
allowance (using $\delta/2$ in place of $\delta$).
Extend the resulting isometry on the kept subspace to the
original memory using extra empty spectator dimensions.
The two embeddings change the original state by a vanishing
amount because the discarded probability tends to zero.
This proves the quantitative theorem.

## Passing to an exact optimizer

At fixed noncritical $t$ let the error tend to zero for an
exact optimizer. Diagonalize the appended states within each
of the at most two signs, ordering probabilities decreasingly
and padding with zeros. The resulting sequences of spectator
states are tight. Indeed a sum of the largest $k$ eigenvalues
of the canonical memory is at most the sum of the largest $k$
spectator weights including their sign probabilities. Each
spectator weight is merely split among a probability spectrum.
The actual memory is fixed up to isometry, and the trace
distance to these models tends to zero. Its leading eigenvalue
sums approach one as $k$ grows. Thus after taking a subsequence
the spectator lists converge in $\ell^1$, and so the model
states converge in trace norm on a common space.

Write the original memory marginal as $\sum_i p_i |v_i\rangle
\langle v_i|$ on its support. For the isometries $U_n$ just
obtained and each $p_i>0$,

$$
 p_i |U_n v_i\rangle\langle U_n v_i|
                        \le U_n \tau U_n^\dagger .
$$

The right sides converge in trace norm. Consequently the vectors
on the left are uniformly approximable by finite-dimensional
projections for each fixed $i$. A diagonal subsequence converges
on this eigenbasis and hence strongly on the support, with
isometric limit. Approximation by finite-rank states then
gives trace-norm convergence of the embedded extensions to the
same exact model. This proves the classification without an
entropy assumption.

## Uniform stability of the minimum entropy

For a plateau bias write $\tau_*$ for the
[least mixed memory](squashing-audit.tex#L667) and $\tau$ for
the memory of an extension under (1) of excess at most
$\varepsilon$. Put $p_D(\tau)=1-\sum_{j\le D}\lambda_j(\tau)$
in decreasing eigenvalue order. Then
$$
 p_D(\tau)\ge p_D(\tau_*)-C_\delta\varepsilon^{c_\delta}
       \quad(D\ge1),\qquad
 S(\tau)\ge S(\tau_*)-C_\delta\varepsilon^{c_\delta}.       \tag{16}
$$
For the first inequality trace out the label pair, use the
leading-sum variational principle and the majorization theorem.
For the second, the [mass transfer argument](squashing-audit.tex#L1453)
bounds the entropy loss by
$p+2p\log(\operatorname{tr}\sqrt{\tau_*}/p)$
for $0\le p\le C_\delta\varepsilon^{c_\delta}$, with value
zero at $p=0$. Here $\operatorname{tr}\sqrt{\tau_*}
\le\sqrt2\operatorname{tr}\sqrt{\Gamma}$ by subadditivity
of the trace of the square root on the two label blocks
and the at most two spectator weights. The [thermal sum](Memory-Law.md#compression-with-linear-loss-in-the-discarded-mass)
gives $\log\operatorname{tr}\sqrt{\Gamma}=O(1+z)$.
This absorbs the factor after decreasing the exponent.
The bounds hold for either memory of a purification.

## Failure beyond the dividing constant

Assume $z\ge(1/2+\delta)L$. Put $z_0=(L+3\log L)/2-16$
and take the two **uncompressed** normal endpoint models
at $z_0$ in the [interpolation across the critical point](Memory-Law.md#crossing-the-critical-point-at-controlled-dimension).
The mixture with a memory flag has exactly the desired
input for any permitted bias. Indeed $t$ lies between the
two endpoint coherences and the shifted endpoint has weight
at least $1/3$ if a nonzero bias is required. Its available
bias exceeds $3B(t)$ in that case. The cost is at most
$f(t)+O(z_0 e^{-2z_0})\le f(t)+\varepsilon$.

We compare the ranks needed for almost all the mass of this
mixture and for appreciable mass of any exact model at the
target parameter. If $I=-\log\Gamma(S)$ is the information
of a random thermal occupation pattern, then for $|s|\le1/2$
$$
 \log\mathbb E e^{s I}
 =\log\operatorname{tr}\Gamma^{1-s}
 =\frac z{24}\left(\frac1{1-s}-(1-s)\right)+O(1).
$$
The same [integral comparison](Memory-Law.md#compression-with-linear-loss-in-the-discarded-mass)
works on either side of one by monotonicity of each summand
before subtraction. Exponential Markov bounds at small fixed
$s$ of either sign imply
$$
          \Pr\{|I-z/12|\ge u z\}\le C_u e^{-c_u z}
$$
for every fixed $u>0$. Thus in the two endpoints all but
$C_\delta e^{-c_\delta L}$ mass lies on at most
$\exp((1/2+\delta/4)L/12)$ patterns, choosing $u$ sufficiently
small. Spanning these patterns and their reflections and
including the flags gives a memory projection of rank at most
$\exp((1/2+\delta/3)L/12)$ capturing that mass for large $L$.

On the target lattice the mass of patterns with
$I<(1/2+2\delta/3)L/12$ is at most $C_\delta e^{-c_\delta L}$
by the same estimate. The sum of the largest twice the above
rank many probabilities is therefore at most
$C_\delta e^{-c_\delta L}$, by bounding each remaining term
by $\exp(-(1/2+2\delta/3)L/12)$. Appending any independent
spectator only splits probabilities. For a rank-$k$ memory
projection the two label blocks test a projection of rank
at most $2k$ on the full product, using the reflection for
the second one. Thus **any** projection of the displayed rank
captures exponentially small mass for every target model,
regardless of the model bias or the memory isometries.
The two-outcome test on the memory proves the asserted
trace norm bound. One may also erase the tail of the mixture
at arbitrarily high precision to make the example finite
using [the compression estimate](Memory-Law.md#compression-with-linear-loss-in-the-discarded-mass).

The [finite checks](normal_rigidity_check.py) test the polar
identity, both column identities, the signs and the recovery
of the joint state on small occupation systems.
