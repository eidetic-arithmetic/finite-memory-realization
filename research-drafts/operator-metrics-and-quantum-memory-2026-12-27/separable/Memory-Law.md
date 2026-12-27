# The memory needed to squash a dephased Bell pair

**Eidetic Arithmetic research programme — Jason Gray and Nick Etz.**

## The dimension law

Use natural logarithms. In the basis $|00\rangle,|11\rangle$ put

$$
 \rho_{b,t}=\tfrac12\begin{pmatrix}1+b&t\\ t&1-b\end{pmatrix},
 \qquad 0\le t\le1,\quad b^2+t^2\le1.
$$

Let $f(t)=E_{\rm sq}(\rho_{0,t})$. We treat every balanced
pair, and every bias for which the cost stays $f(t)$.
By the [exact curve](sech.tex#L88) and the
[parity theorem](../clocks/normal-squashing.tex#L124), the parameters
and biases are as follows. Write $t_*=2/\pi$.

* For $0<t<1$ other than $t_*$ let $\beta=1/2$ below $t_*$
  and $\beta=0$ above it. Choose the unique $a>0$ for which

$$
 P=\sum_{j\in\mathbb Z}\operatorname{sech}(a(j+\beta)),\qquad
 t=P^{-1}\sum_{j\in\mathbb Z}\operatorname{sech}^2(a(j+\beta)).
$$

* Below $t_*$ allow $|b|\le B(t)=\prod_{j\ge0}\tanh(a(j+1/2))$.
  At and above $t_*$ take $b=0$. Set $a=0$ at $t_*$ and
  $a=\infty$ at $0,1$. At zero allow every bias.

Let $D$ be the least dimension of a quantum memory in an extension
of the given state with $\tfrac12 I(A:B\mid E)\le f(t)+\varepsilon$.
Also let $D_{\rm flag}$ be the least possible maximum quantum
dimension across branches if a finite classical flag of arbitrary
size is free. In particular $D_{\rm flag}\le D$.

**Theorem.** With $L=\log(1/\varepsilon)$, uniformly in all the
parameters above, for sufficiently small $\varepsilon>0$,

$$
 \boxed{\quad\log(1+D_{\rm flag})\asymp\log(1+D)
       \asymp 1+\min\{L,\sqrt{L/a}\}.\quad}                 \tag{1}
$$

The constants in $\asymp$ are absolute, including when $a$ varies
with the error. Interpret the square root by continuity at zero
and infinity. Thus at every fixed interior noncritical coherence
the exact order of log dimension is $\sqrt{\log(1/\varepsilon)}$.
Equivalently the smallest excess over the optimum for dimension
$D$ is $\exp[-\Theta_t((\log D)^2)]$, even with free flags.
At the critical point log dimension has order $\log(1/\varepsilon)$.
The estimates below also give

$$
 \log D\le
 \left(\frac1{24}+\frac1{2\sqrt3}\right)L+O(\log L)
                 \quad\text{uniformly},                    \tag{2}
$$

and $\log D\le\pi\sqrt{L/(6a)}+O_t(1)$ for fixed $0<a<\infty$.
These last constants are upper bounds.

The [critical proof](../arithmetic/clifford-memory.tex#L430)
constructs generators with bounded change of state from separated
times. For the lattice the correlations recur at a period, and
the same averaging cannot produce arbitrarily many such generators.
In fact there are [finite-entropy optimizers](../clocks/normal-squashing.tex#L263)
at fixed noncritical $t$, so a decaying upper bound on the largest
memory eigenvalue would be false. Instead we allow the cost per
generator to grow with its frequency, then bound **rank** by
averaging a Gram matrix over the finite Clifford group.

## The two estimates on a nearly optimal memory

The endpoints $0,1$ take at most two dimensions. Assume $0<t<1$.
We give the uniformity details for the lower bound. Throughout,
$c,C$ are positive absolute constants that can change. We may
assume $a\le c_0 L$ with a sufficiently small absolute $c_0>0$,
since otherwise the lower bound follows from $D_{\rm flag}\ge1$.

Use the [flag reduction](../arithmetic/clifford-memory.tex#L145).
In each branch $i$ purify as $|00\rangle v_0+|11\rangle v_1$
with the two amplitudes included in the vectors on $E_i F_i$.
The purity computation and the overlap inequality there use
no prescribed branch probabilities. For $Z=E_i,F_i$, take the
direct sum of the two reduced operators of the vectors on $Z$.
Call it $R_{i,Z}$, with trace one. Use
$R=\bigoplus_{i,Z}(p_i/2) R_{i,Z}$ with branch weights $p_i$,
the swap $V$ of the two summands in each block, and the sign
$J$ of those summands. Thus $JR=RJ$ and $JV=-VJ$. Write
$\mathcal G=S((R+VRV)/2)-S(R)$ and let $\mu$ be its
[spectral ratio law](../arithmetic/clifford-memory.tex#L111).
Then $\mathcal G=\log2-\tfrac12 I(A:B\mid E)$ and
$\int s\,d\mu\ge t$ by the sum of the branch overlaps.
This uses only the coherence of the input.

Let $\mu_a$ be the optimizing law, with masses
$\operatorname{sech}(a(j+\beta))/P$ at
$\operatorname{sech}(a(j+\beta))$, using the continuous
optimizer at zero spacing. Put $F_\mu(u)=\int (u^2+s^2)^{-1}d\mu(s)$,
$q=F_\mu/F_{\mu_a}$. The [supporting line with remainder](sech.tex#L189)
has positive slope, and
$\mathcal G\le\Psi(\mu)$ by the [reflection bound](../clocks/majorana.tex#L159).
It follows that

$$
 0\le\Psi(\mu)-\mathcal G\le\varepsilon,\qquad
 \int_0^\infty\frac{u}{\sqrt{1+u^2}}(q-1-\log q)\,du
                                  \le2\varepsilon.        \tag{3}
$$

The substitution is $y=(1+u^2)^{-1/2}$. We can assume $R>0$
by mixing each normalized block with an arbitrarily small amount
of its own normalized identity. For fixed parameters the two
defects are continuous by the [variation formula](sech.tex#L190)
and continuity of $\Psi$. Allow twice the bounds in (3).
This changes no block dimensions or weights.

In the eigenbasis of $R$ with eigenvalues $r_i$ let $\nu$ give
mass $(r_i+r_j)|V_{ij}|^2/2$ to $x=\log(r_i/r_j)$. Its image under
$s=\operatorname{sech}(x/2)$ is $\mu$. Write $\nu_a$ for the
symmetric lift of $\mu_a$, with sites $2a(j+\beta)$ and the
weights above. At $a=0$ use density
$(2\pi)^{-1}\operatorname{sech}(x/2)$.

For $V(u)=R^{iu}V R^{-iu}$ and
$\|X\|_R=\|X\sqrt R\|_{\rm HS}$ we claim that

$$
 \left\|\tfrac12\{V(u),V(v)\}
                   -\widehat\nu_a(u-v)I\right\|_R\le C e^{-cL}
              \qquad (|u-v|\le cL).                       \tag{4}
$$

### Resolving the lattice frequencies uniformly

Here is the change in the [frequency proof](../arithmetic/clifford-memory.tex#L223).
For $w>0$ take $u=1/\sinh(w/2)$ and write
$H(w)=\int\tanh((w-x)/2)d\nu(x)$ with $H_a$ defined similarly.
Then

$$
 H(w)=\coth(w/2)-u W_a(w/2)q(u),\qquad
 H_a(w)=\coth(w/2)-u W_a(w/2)
$$

where $W_a(x)=p_a(x-a\beta)/P$ and
$p_a(x)=\sum_j\operatorname{sech}(x-ja)$, by
[periodization](sech.tex#L164). Use $W_0=1$.
Each summand has logarithmic derivative bounded by one in
absolute value. Periodicity and $W_a(0)=1$ give
$e^{-a}\le W_a\le e^a$. Also
$q\le e^a\cosh(w/2)$ since $F_\mu\le u^{-2}$.
With $T=L/4$, (3) and $(q-1)^2\le2(q+1)(q-1-\log q)$ give

$$
 \int_0^T |H-H_a|\,dw
   \le C e^a\sqrt{\varepsilon}
                    \left(\int_0^T (1+q)\,dw\right)^{1/2}
   \le C e^{-L/3}
$$

for sufficiently small $c_0$, using
$u\,|du|/\sqrt{1+u^2}=u^2 dw/2$.
For $1\le w\le T$, average over $[w-1,w]$ and use monotonicity
to get $1-H(w)\le C(e^{a-w/2}+e^{-L/3})$. Consequently

$$
    \nu\{|x|\ge w\}\le C(e^{a-w/2}+e^{-L/3}).              \tag{5}
$$

Indeed $\nu$ is symmetric and $\nu\{x\ge w\}\le 1-H(w)$.
The same bound holds for $\nu_a$. Now $H'=K*\nu$ with
$K(x)=\tfrac12\operatorname{sech}^2(x/2)$, and similarly for
$H_a'$. Both derivatives have integrals outside $[-T,T]$
at most $C(e^{a-T/2}+e^{-L/3})$. Integrate by parts on
$[-T,T]$, using oddness, then divide by
$\widehat K(\xi)=2\pi\xi/\sinh(\pi\xi)$ to obtain

$$
        |\widehat\nu(\xi)-\widehat\nu_a(\xi)|
                  \le Ce^{-cL}\qquad (|\xi|\le cL).
$$

### Passing from scalar to operator relations

Apply the [two-site mixing proof](../arithmetic/clifford-memory.tex#L350).
We detail which parameters are uniform. For $A=R\otimes R$
the reflections $W_\pm=(V\otimes I\pm J\otimes V)/\sqrt2$
have law $\nu$ and anticommute. With $B=(A+W_+AW_+)/2$,
dephasing $A,B$ by $W_-$ loses at most $2(\Psi(\mu)-\mathcal G)$
in relative entropy by the calculation there. The
[resolvent estimate](../arithmetic/clifford-memory.tex#L280)
uses $B\ge A/2$ and that loss alone, giving an error
$O(e^{-\gamma L})$ for an absolute $\gamma>0$ on a time
interval $[-cL,cL]$.

If $\|D\|_{\rm op}\le C$, $\|D\|_A\le Ce^{-\gamma L}$,
right multiplication by either reflection or its modular
translate costs only a decrease of the exponent. Cut off
log eigenvalue differences smoothly at $w=\eta L$ as in
[the multiplier estimate](../arithmetic/clifford-memory.tex#L389).
The error after multiplication is bounded by

$$
 C\left(e^{2w-\gamma L}+(e^{a-w/2}+e^{-L/3})^{1/2}\right)
$$

by (5). First choose $\eta<\min(1/4,\gamma/4)$ and then
$c_0<\eta/4$. This argument is used just twice, so the new
exponents and the final $c_0$ are absolute. In detail, write
$X=B^{iu}A^{-iu}$ and $Y=B_0^{iu}A_0^{-iu}$ for the analogous
dephased pair. The first use bounds the difference of
$X^\dagger W_+X$ and $Y^\dagger W_+Y$ in $\|\cdot\|_A$.
The second bounds its anticommutator with $W_-$.
The latter conjugate anticommutes exactly with $W_-$.
The former is the modular translate of $W_+$ and its
anticommutator equals
$(\{V(u),V\}\otimes I-I\otimes\{V(u),V\})/2$.
Thus the variance under $R$ is exponentially small.
Using the scalar mean $\widehat\nu(u)$ of $\{V(u),V\}/2$
and shifting both times proves (4).

## Sampling one period

Let $N$ be even, $B=aN$, $s=1+B$. We show that if

$$
                         N(1+aN)\le c_1 L                \tag{6}
$$

for a sufficiently small absolute $c_1$, there are $N$
Hermitian matrices $A_j$ preserving the original blocks, with

$$
 \|A_j\|_{\rm op}+\|R^{-1/2} A_j\sqrt R\|_{\rm op}
                         \le \exp(Cs),\qquad
 \|\{A_i,A_j\}-2\delta_{ij}I\|_R\le C e^{-cL}.             \tag{7}
$$

Here and below one may decrease $c_1$. The symbol $B$ in this
section is a scalar. Smooth each $V(u)$ in the time parameter
with a centered normal of variance $1/s$. For an observation
at $u_j$ call the result $Y_j$. Its operator norm is at most
one. In the eigenbasis of $R$, the entries of
$R^{-1/2}Y_j\sqrt R$ are those of $V(u_j)$ multiplied by

$$
 e^{-x^2/(2s)-x/2}=e^{s/8}e^{-(x+s/2)^2/(2s)}.
$$

The last Gaussian multiplier has operator norm at most one
as an average of modular conjugations with coefficients of
modulus one. If all the observation times are in an interval
of length at most $cL/2$ from (4), integration of (4) gives

$$
 \|\{Y_i,Y_j\}/2-G_{ij}I\|_R\le C e^{-c'L},\qquad
 G_{ij}=\int e^{i(u_i-u_j)x}e^{-x^2/s}\,d\nu_a(x).
$$

The contribution outside the time range is $O(e^{-c''L^2})$.
We choose $u_j$ so that the real positive Gram matrix $G$
has inverse square root with absolute row sums at most
$\exp(Cs)$. Then $A_i=\sum_j(G^{-1/2})_{ij}Y_j$ satisfy (7)
since $s\le c_1 L$.

### When the period is short

Fix a small absolute $\delta>0$ specified below. If $B\ge\delta$,
take $u_j=j\pi/(aN)$ for $0\le j<N$. The time spread is at
most $\pi N/\delta$. The shifted Fourier basis with columns
$N^{-1/2}e^{2\pi i j(l+\beta)/N}$ diagonalizes $G$ with eigenvalues
$F((l+\beta)/N)$ for $0\le l<N$, where

$$
 F(y)=\frac{N}{P}\sum_{k\in\mathbb Z}
    \operatorname{sech}(B(k+y))\exp(-4B^2(k+y)^2/s).
$$

This follows by grouping the lattice sites modulo $N$.
Uniformly in $a$ we have $P\le C(1+1/a)$ and
$P\ge c e^{-a/2}/a$ by summing the nearest sites or comparing
the decreasing tail to an integral. Thus $N/P$ lies between
$c_\delta$ and $\exp(C_\delta s)$. A nearest summand gives
$F\ge \exp(-C_\delta s)$, and differentiating twice gives
$\|F\|_{C^2}\le \exp(C_\delta s)$ from exponential decay and
$B\ge\delta$. Hence $F^{-1/2}$ has absolutely summable Fourier
coefficients with sum at most $\exp(C_\delta s)$ by two
integrations by parts. Each Fourier character on the sampled
eigenvalues acts in the original basis as a cyclic shift
with phases. The absolute row sum bound follows without
a factor growing with $N$.

### When the period is long

Take $u_j=jh$ with $h$ a large absolute constant and
$\delta=\pi/(2h)$. Suppose $0\le B<\delta$.
For $a>0$, Poisson summation of
$\operatorname{sech}(x/2)e^{-x^2/s}$ on the lattice of step
$2a$ bounds $|G_{ij}|$ by

$$
 \frac C{aP}\sum_{k\in\mathbb Z}
         (1+|(i-j)h-k\pi/a|^2)^{-1}.
$$

Indeed two derivatives have uniformly bounded integrals for
$1\le s\le2$. Here $aP\asymp1$. For a fixed row the absolute
sum off the diagonal is $O(h^{-2})$. The term $k=0$ gives
the convergent inverse-square sum and the remaining terms
give $O(Na^2)$ since $Nh<\pi/(2a)$. At $a=0$ only the integral
estimate is needed. The diagonal is bounded below absolutely
by restricting to $|x|\le1$. Choose $h$ so the row sum off
the diagonal is at most half the diagonal. Expanding the inverse
square root about the diagonal in absolute row sum norm gives a
uniform bound. Both choices of times fit the interval used above
by reducing $c_1$. This proves (7).

## Word errors and the rank of a block

Let $N$ satisfy (6), and decompose $R$ in a block-respecting
orthonormal eigenbasis. Think of an eigenvector $v$ as sampled
with its eigenvalue as probability. For a subset $S$ of the
generators let $A_S$ be the word in increasing order. The
empty word is $I$. Define the $2^N$ by $2^N$ positive matrix

$$
                    G_v(S,T)=\langle A_Sv,A_Tv\rangle .
$$

Its rank is at most the dimension of the block containing $v$,
regardless of the eigenvalue of $v$. On the formal word space
use unitaries

$$
       U_i e_S=(-1)^{|\{j\in S:j<i\}|} e_{S\triangle\{i\}}.
$$

They are anticommuting reflections. For any $i,S,T$ the
difference of the two entries of $U_i^\dagger G_v U_i$ and
$G_v$ has expected absolute value at most
$\exp(CN s-cL)$ for $L$ sufficiently large. Indeed the first
entry is the signed word for the two subsets after toggling
$i$. Restore $A_i A_S$ and $A_i A_T$ with their signs by the
adjacent exchanges and square removals from the Clifford
relations, then cancel the middle square. Either direction
of a rewrite is allowed. This takes $O(N)$ steps on words of
length at most $2N+2$. Each insertion of a relation error $E$
between words $X,Y$ costs at most

$$
 \sum_v r_v|\langle v,XEYv\rangle|
    \le\|XEY\|_R
    \le\|X\|_{\rm op}\,\|E\|_R\,\|R^{-1/2}Y\sqrt R\|_{\rm op}.
$$

Use (7). The constant in the exponent absorbs the number of
steps. No inverse of the smallest eigenvalue occurs.

For each $v$ average the conjugates of $G_v$ by the $2^N$
increasing words in the $U_i$ to get $\bar G_v$.
Signs cancel in conjugation, so this average commutes with
every $U_i$. By telescoping at most $N$ conjugations and using
that the $U_i$ are signed permutations, we have

$$
       \mathbb E_v\|\bar G_v-G_v\|_{\rm op}
                    \le N\,4^N\exp(CN s-cL).
$$

We used the sum of absolute matrix entries to bound the norm.
Decrease $c_1$ so this is at most $e^{-c'L}$.
Except for eigenvectors of total weight at most
$4e^{-c'L}$, the norm difference is below $1/4$.
For such a vector the empty-word entry of $G_v$ is one,
so $\bar G_v$ has an eigenvalue at least $3/4$.
Its eigenspace is invariant under the $U_i$ and has dimension
at least $2^{N/2}$. Indeed the commuting reflections
$i U_{2j-1}U_{2j}$ have a common eigenvector there and applying
$U_{2j-1}$ flips just the corresponding sign. By the eigenvalue
perturbation inequality $G_v$ has rank at least $2^{N/2}$.

The $E_i$ blocks alone have weight $1/2$ and dimension at most
$2D_{\rm flag}$ for an optimal flagged realization. In fact the
argument bounds the total probability of all branches with
memory dimension below $2^{N/2-1}$ by $8e^{-c'L}$.
Choosing the largest even $N$ below a small absolute multiple
of $\min(L,\sqrt{L/a})$ ensures (6). When this number is bounded
use $\log(1+D_{\rm flag})\ge\log 2$. This proves the lower
bound in (1) for all regimes.

## Compression with linear loss in the discarded mass

For the upper bound we sharpen the
[compression of the normal optimizer](../clocks/normal-squashing.tex#L588).
If a projection on the memory captures all but $\eta$ of
its mass, keep its range and replace the complement by one
erasure flag. This channel preserves the input state exactly
and increases $\tfrac12 I(A:B\mid E)$ by at most

$$
                     h_2(\eta)+\eta\log2,                   \tag{8}
$$

where $h_2$ is binary entropy in nats. Indeed first pinch by
the projection and its complement. Each of the four entropies
in the expression increases by between zero and $h_2(\eta)$.
The lower bound follows by concavity under the random sign
unitary. For the upper bound store the pinching outcome
coherently and use the entropy triangle inequality before
discarding that register. The pinched conditional information
is the average over the two outcomes. Only the bad branch
changes on erasure, by at most $2\log2$ before halving.
All entropies used here are finite for these normal optimizers.

For $0<a<\infty$, use the
[normal construction](../clocks/normal-squashing.tex#L263).
The diagonal probabilities of $R$ are those of independent
occupations with $q_j=1/(1+\exp(2a(j+\beta)))$, $j\ge0$.
The relevant atoms of the spectral law are indexed by the
distinct nonnegative lattice sites, with opposite weights
combined. For the balanced state a rank $r$ coordinate projection
carrying $1-\eta$ of $R$ gives a projection of rank at most $2r$
for the actual memory by spanning its range and its image under
the reflection. For the [bias interval](../clocks/normal-squashing.tex#L331)
first include both values of the extra bit. Take the span of
the even part of this range and the reflected odd part, in
the even space. This carries $1-\eta$ or more of the sum
of the two subnormalized states there, with rank at most $2r$.
Thus $D\le 2r+1$ whenever (8) is at most $\varepsilon$.

For $0<\alpha<1$ write $A=\pi^2/(24a)$. We have

$$
 \log\operatorname{tr} R^\alpha
  =\sum_{j\ge0}\big[\phi(\alpha a(j+\beta))-
                              \alpha\phi(a(j+\beta))\big]
  = A(1/\alpha-\alpha)+O(1),\qquad
      \phi(x)=\log(1+e^{-2x}).
$$

Both sum errors are uniformly bounded by monotonicity and
$\phi(0)=\log 2$. The integral of $\phi$ on the half-line
is $\pi^2/24$ by the alternating series. Put $M=\operatorname{tr}R^\alpha$
and keep eigenvalues at least $(\eta/M)^{1/(1-\alpha)}$.
The discarded mass is at most $\eta$ and the number kept
is at most $M^{1/(1-\alpha)}\eta^{-\alpha/(1-\alpha)}$.
Take $\eta=\varepsilon/(10L)$ for sufficiently large $L$ and
$L'=\log(1/\eta)$. With $v=\alpha/(1-\alpha)=\sqrt{A/L'}$
this gives

$$
       \log D\le 2A+2\sqrt{A L'}+O(1+v).                 \tag{9}
$$

In particular this proves the stated constant for fixed
noncritical coherence.

## Crossing the critical point at controlled dimension

For uniformity set $Q=(L+3\log L)/2$. If $z=\pi^2/a\le Q$
then (9) with $A=z/24$ proves both upper bounds (1) and (2).
Indeed $z=O(L)$ and the worst leading coefficient in (9)
is $1/24+1/(2\sqrt3)<1/3$.

For $z>Q$ or at the critical point, use two lattice problems
with a common parameter $z_0=Q-16$ and opposite offsets.
Denote their coherences by $t_-<t_*<t_+$. By the
[Poisson formulas and their asymptotics](sech.tex#L368),
for $z\to\infty$ on the two branches,

$$
 t_\pm(z)-t_*=\pm(8/\pi)(z-1)e^{-z}+O(ze^{-2z}),
 \qquad f'(t_\pm(z))-\pi/4=\pm\pi e^{-z}+O(e^{-2z}).
$$

At the two endpoints for $z_0$, mix the optimal extensions
with a classical flag, in proportions $\lambda=(t_+-t)/(t_+-t_-)$
and $1-\lambda$. The chord lies at most
$(t_+-t_-)(f'(t_+)-f'(t_-))=O(z_0 e^{-2z_0})=o(\varepsilon)$
above $f(t)$ by convexity. For $b=0$ use balanced endpoints.
If $b\ne0$, then $t<t_*$, so $\lambda\ge1/3$ for large $L$.
The [elliptic product](sech.tex#L409) gives
$B(t_-(z))=(1-r(z)^2)^{1/8}$, where
$r(z)=f'(t_-(z))/f'(t_+(z))$.
Thus $B(t_-(z))\sim16^{1/8}e^{-z/8}$. Uniformly for $z>Q$
its ratio to $B(t_-)$ is at most $(1+o(1))e^{-2}<1/3$.
Use bias $b/\lambda$ at the lower endpoint and zero at the
upper one. The mixture is exactly $\rho_{b,t}$.

Give each endpoint error allowance $\varepsilon/2$ in (9)
and include the flag in the dimension. This adds only a
constant to the log dimension bound for the larger memory.
Here $1/a\ge Q/\pi^2$, so the right hand scale of (1)
is comparable to $L$. This proves (1) and (2).

The [finite checks](memory_law_check.py) evaluate the shifted
Fourier diagonalization, the inverse square roots and the
interpolating bias, check integer group averages and test
occupation probabilities before and after truncation.
