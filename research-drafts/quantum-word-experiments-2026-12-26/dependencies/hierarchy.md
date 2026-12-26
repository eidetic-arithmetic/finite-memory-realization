# Every finite quantum threshold in one 65-dimensional positive family

For any relative tolerance $\eta>0$ there are one fixed alphabet, one fixed stationary density, and a family of stationary **positive-map** instruments on $M_{65}(\mathbb C)$ polynomial of degree at most two in a scalar $t\in[0,1]$. All coefficients are rational. The laws are one-dependent, with full support, and their conditional symbol probabilities on every history are within relative $\eta$ of uniform. The alphabet size can be independent of $\eta$. Use the widths of many-cuts.tex. Put $q=1/2$.

* At $t=q^{m-1}$ for **every** integer $m\ge2$ one has $w_m^{\rm cp}\le1500$ and $u_{m+1}^{\rm cp}=\infty$, even for equal prescribed lengths. Thus, simultaneously for unrestricted and prescribed slots, the first infinite width is exactly $m+1$. At all slots the positive-map width stays at most 65.
* At every other $t$, there is a stationary finite CP instrument, rational if $t$ is rational. This includes the accumulation point $0$.
* The fixed binary code in static.tex §7 transfers the slot and stationary conclusions to binary laws in one fixed enlarged positive dimension and with one fixed finite dependence range. Their conditional bias can be arbitrarily small. The stationary buffer initialization can depend on $t$. See the last section.

The auxiliary note uniform.md gives the absolute size bound 1500. The simpler finiteness proof below is independent of the stationary construction for other parameters. The binary code multiplies the absolute bound by a fixed constant. The key is a multiquadratic form that becomes a polynomial SOS as soon as any one vector variable is fixed. Each phase must be split by at least one cut to expose the obstruction. A contracting counter selects how many phases need to be split.

## A form whose every one-variable contraction is SOS

Use cyclic indices in $\{1,2,3\}$ and $c=1/16$. For $x_h\in\mathbb R^3$, $1\le h\le n$, put
\[
 d_i=\prod_{h=1}^n x_{h,i},\quad e_{a,i}=x_{a,i-1}\prod_{h\ne a} x_{h,i},
 \qquad E_a=\sum_i e_{a,i}^2,\quad
 B=\sum_i d_i^2-2\sum_{i<j}d_i d_j.
\]
Set $F_1=0$ and for $n\ge2$
\[
 F_n=c^{n-2}(B+E_1)+c\sum_{a=2}^n E_a . \tag{1}
\]
Write $\mathcal B$ for the real Choi map of static.tex §3. Its output has diagonal $W_{ii}+W_{i-1,i-1}$ and off-diagonal $-W_{ij}$. It is positive, and has trace $2\operatorname{tr}W$.
For each $a$,
\[
 B+E_a=z^\top \mathcal B(x_a x_a^\top)z,\qquad z_i=\prod_{h\ne a} x_{h,i}.
\]
For $n\ge3$ the weight of each $E_a$ is at least $c^{n-2}$. Thus, after fixing any $x_a$, (1) is a PSD quadratic form in $z$ plus nonnegative multiples of monomial squares. This gives a uniform finite polynomial SOS in the remaining variables, with coefficients depending on the one fixed vector through a matrix square root. For $n=2$ use nonnegativity from $B+E_1$ and the fact that either contraction is a nonnegative quadratic form.

No $F_n$, $n\ge2$, is a sum of real polynomial squares. In such a representation the amplitudes can be taken homogeneous of total degree $n$, by highest and lowest degrees. Each vanishes when any one variable group is zero. Every monomial uses exactly one coordinate per group. Therefore the square of a monomial receives its coefficient only from its own Gram norm. The only possible monomials are $d_i,e_{a,i}$. For $n\ge3$, to contribute to $d_i d_j$ a pair must be complementary choices of $i,j$ in all groups. An exceptional monomial has no allowed complement, since its exceptional coordinate is the cyclic predecessor, and the reverse direction is absent. The normalized coefficient vectors of $d_1,d_2,d_3$ would be three unit vectors with pairwise inner product $-1$. For $n=2$ the one extra complementary pair for each $i,j$ has norms $1,\sqrt c$. The three unit vectors therefore have pairwise inner product at most $-1+\sqrt c=-3/4$, making the squared norm of their sum negative.

## A single positive realization of all the forms

Use the rational dense rotation $\omega$ of static.tex §4 on $\mathbb T^3$, with circle entries $(2+i)/(2-i),(3+2i)/(3-2i),(4+i)/(4-i)$. Let
\[
 z_\theta=(\sin\theta_1,\sin\theta_2,\sin\theta_3,\cos\theta_1,\cos\theta_2,\cos\theta_3)^\top,\quad
 R_\theta=z_\theta z_\theta^\top/3,\qquad x(\theta)=\sin\theta/\sqrt3 .
\]
Use the following diagonal matrix blocks, discarding off-block entries before each operation. The **active** blocks are $X$ of order 6, $Y$ on $\mathbb C^3\otimes\mathbb C^6$, three $B_i$ and three $C_i$ of order 6 each, a counter $Q$ of order 2, and one scalar blank. The two remaining blocks are scalar flags $L,U$. The total order is $6+18+36+2+1+2=65$. Mass $\tau$ is trace.

The seed is the trace-one column with $X=R_0$, $Q=(1,1)^\top(1,1)$, all else zero, and the entire column divided by 3. Starting from the seed (or arbitrary phase in place of zero), call an operation $S$ a switch to a fresh phase, $G$ a rotation of the current phase. A tuple state $W(\theta_1,\ldots,\theta_n)$ is obtained by setting the initial phase to $\theta_1$, then switching and rotating by the respective angles. The actual rotation letter applies $\omega$. The following five maps are unscaled.

* $J$ resets every input to the seed at its trace.
* $G$ acts by the orthogonal rotation sending $z_\theta$ to $z_{\theta+\omega}$ on all order-six registers, including the second component of $Y$. It preserves $Q$, blank and flags.
* $S$ preserves flags. On active inputs put $K=\sum_i |i\rangle\langle i,i|$ from $\mathbb C^3\otimes\mathbb C^6$ to $\mathbb C^3$, with the second index using the first three coordinates. Set $X'=0$ and
\[
\begin{split}
 Y'&=(\tfrac13\mathcal B(\operatorname{Re} X_{[3]})+c K Y K^*)\otimes R_0,\\
 C_i'&=(\tfrac c3 X_{ii}+(C_i)_{ii})R_0,\\
 B_i'&=((B_i)_{ii}+(C_i)_{i-1,i-1})R_0,\\
 Q'&=\operatorname{diag}(1,q)Q\operatorname{diag}(1,q).
\end{split} \tag{2}
\]
Fill the blank to keep trace. On Hermitian inputs the real part extends complex-linearly by $(X+X^\top)/2$. The first-stage trace cost is at most $(2+c)\operatorname{tr}X/3$, $K$ is a contraction, and the two readings of each $C_i$ are orthogonal projections. Thus (2) preserves positivity on all inputs.
* $C$ preserves flags, and sends the active input to $U$ with mass
\[
 \tfrac1{96}\left(\langle p,Yp\rangle+\sum_i[(B_i)_{ii}+(C_i)_{i-1,i-1}]\right)
       +\tfrac14 v_t^\top Qv_t,\qquad
 p=\sum_i |i,i\rangle,\quad v_t=(-t,1)^\top, \tag{3}
\]
and to $L$ with the remaining mass. The effect on each active block is at most half the identity, by $\|p\|^2=3$ and $\|v_t\|^2\le2$.
* $D$ is identity apart from scaling $U$ by a rational $1<r<\min(2,1+\eta)$.

The high mass of (3) on $W(\theta_1,\ldots,\theta_n)$ is
\[
 f_n(\theta_1,\ldots,\theta_n)=\frac{1}{864}F_n(x(\theta_1),\ldots,x(\theta_n))
              +\frac1{12}(q^{n-1}-t)^2. \tag{4}
\]
For the computation use mass 3 before normalization. $Q=(1,q^{n-1})^\top(1,q^{n-1})$. For $n\ge2$, $Y=A_n\otimes R_{\theta_n}$, with $A_2=\mathcal B(x_1x_1^\top)/3$ and $A_{n+1}=c\,\operatorname{diag}(x_n) A_n\operatorname{diag}(x_n)$. Its terminal reading against $p$ gives $c^{n-2}(B+E_1)/3$. The $C_i$ have masses $(c/3)\prod_{h<n}x_{h,i}^2$, the $B_i$ have masses $(c/3)\sum_{a=2}^{n-1}x_{a,i-1}^2\prod_{h<n,h\ne a}x_{h,i}^2$, all multiplying $R_{\theta_n}$. Their combined terminal readings give $(c/3)\sum_{a=2}^n E_a$. At $n=1$ only the counter contributes.

## Fixed alphabet and one-dependence

Take a rational trace-one basis $W_i$ of the real span of all tuple states and both flags, from those states themselves. Choose angles from the rational dense orbit, possible by continuity at each finite $n$ and finite dimensionality. Include the two flags. Effectively, start with the seed and flags, and close their rational span under $G,S$ until stable, retaining independent reached columns. Extend the dual functionals $\ell_i$ rationally to all Hermitian matrices so that $\sum_i \ell_i=\tau$, for example by correcting one extension. The span is invariant under the five ordinary maps. Write $N$ for its dimension, $e=\sum_i W_i/N$, and $T_*$ for the sum of the five unscaled maps. Choose a fixed sufficiently large integer $b>5$. Divide each ordinary map by $b$, and split the following into $b-5$ identical additional letters
\[
 \sum_i W_i g_i,\qquad g_i=\tau/N-\ell_i T_*/b . \tag{5}
\]
Uniformly over $0\le t\le1$, $1\le r\le2$, choose $b$ so that $g_i(Z)\ge 1/(2N)$ whenever $Z$ is Hermitian with trace one and trace norm at most 3. This is possible by compactness and will also serve the lifted constructions. In particular the residuals are positive maps on the full space. The total trace is preserved on the full space by the extension identity. On the indicated span the sum equals $e\tau$, giving stationarity from $e$ and one-dependence. Ordinary masses relative to uniform are in $[1,r]$ and residual masses are in $[1-(r-1)/(b-5),1]$. The alphabet and basis are fixed across $m,t,\eta$. The only parameter dependence is polynomial of degree at most two in $t$.


## The upper bound at $m$ slots

In this section fix $t=q^{m-1}$, $m\ge2$. A **separated SOS** on $p$ slots is a finite sum of squared absolute values of finite sums of products of one function per slot. All functions may be arbitrary. Sums and products preserve this class. A separated SOS has finite CP width by preparing its list of first factors, applying diagonal matrices of the intervening factors, and contracting by the final row in each amplitude, all on outer products. Direct sum over amplitudes. In particular finite product partitions, with a different formula on each product cell, cost finite width by multiplying by slot indicators.

A useful fact is that a finite bounded multilinear expression in slot features which is uniformly positive on the product of their ranges is a finite sum of products of nonnegative functions. Pass to the compact closures, partition each into sufficiently small boxes and use the nonnegative multilinear interpolation weights. Uniform positivity makes every vertex evaluation positive if the boxes are sufficiently small. The assertion also holds on any product restriction with the stated hypotheses.

Consider words with arbitrary resets. Among the unscaled operations only $J$ and the residuals are designated resets. Each has a fixed finite sum of positive preparations times positive functionals using (5) and the seed. Every word containing any reset can be written as a sum of a bounded number of terms
\[
    a(w)\,T_{\rm tail}W\,g T_{\rm head},\qquad a(w)\ge0, \tag{6}
\]
where head precedes its first reset and tail follows its last, and $W,g$ range over a fixed finite set. Indeed expand the first and last resets, leaving the arbitrary middle word between a fixed reading and preparation as one nonnegative scalar. A single reset is expanded just once. Head and tail involve only $G,S,C,D$. Include ordinary word scalings separately. The initial state is a finite mixture of the same preparations and the terminal reading is $\tau$.

Expand (6) slot by slot. This is a finite sum over patterns of slots containing resets and choices of reset terms. Each term is a product of one-slot nonnegative weights and scalar expressions
\[
       g\, T_{v_p}\cdots T_{v_1} W,\qquad p\le m, \tag{7}
\]
where each fragment $v_j$ is a word without resets depending only on its own distinct slot. Empty fragments are allowed. Each $W$ is a flag or a fixed tuple, each $g$ is $\tau$ or a strictly positive $g_i$ up to constants. It suffices to give a separated SOS for (7), since two adjacent expressions may use different fragments of the same slot and their product remains a separated SOS.

From a flag (7) is immediate. On a tuple, if no $C$ occurs, all maps preserve trace on active states and have uniformly bounded norms there, so strict positivity and the box argument suffice. Otherwise partition by the first fragment with a $C$. Use only the prefix up to that $C$ to form the current tuple, whose length is $n=n_0+\#S$ starting from the fixed tuple of length $n_0$. The reading is
\[
      g(L)(1-f_n)+g(U)\,r^{\#D\ {\rm after\ first}\ C}\, f_n.
\]
The power of $r$ is a product of one-slot factors. Both $f_n$ and $1-f_n$ are bounded multilinear expressions in the pre-test fragment maps restricted to active inputs, since $G,S,D$ there preserve trace. The low reading is at least $1/2$. Partition each slot by its pre-test switch count truncated at $m+1$, so that each product cell knows whether $n=m$. Across all $n\ne m$ the high reading has the uniform lower bound
\[
                    \frac1{12} q^{2(m-1)}(1-q)^2>0.
\]
Apply the box argument to both readings where positive margins were specified. This step treats all unbounded run lengths.

It remains to read $f_m$ on a product cell where exactly $m$ phases have been formed. At most $p-1$ phases can involve contributions from more than one slot. Indeed each such phase crosses a word boundary during that phase and two distinct phases cannot use the same boundary. Earlier coordinates of $W$ are constants, and the current one adds a fixed angle to its increments. The fixed switch counts determine the phase at each boundary, so one may choose a single phase index $a$ avoiding all boundaries throughout the cell. Its vector $x_a$ is constant or depends on just one slot. By the one-variable contraction property of (1), $F_m$ is an SOS of polynomials in the other vectors, whose coefficients are arbitrary functions of this one slot. Each of the other sine vectors is a finite sum of products of single-slot functions by angle addition. Substitution gives a separated SOS for $f_m$ as required. Hence $w_m^{\rm cp}<\infty$.

## Why the next equal-length experiment is unbounded

For $m+1$ successive slots choose lists of the following words, with all displayed exponents except $h$ independently variable in finite lists and the two exponents in an interior slot varying as a pair
\[
 JG^{i_1},\qquad
 G^{j_a} S G^{i_{a+1}}\quad(1\le a<m),\qquad
 G^{j_m} C D^h .
\]
Make all words of the same length $L$ by adding copies of $D$ during the active period, after $J$ or before the switches or test. They leave all active states fixed. Even any prescribed array of lengths larger than the respective maxima is available by this padding. Multiply the table by $b^{(m+1)L}r^{-h}$ for equal lengths. It becomes $f_m+r^{-h}(1-f_m)$ at $\theta_a=(i_a+j_a)\omega$. First let $h$ tend to infinity with padding, then use density independently on all $2m$ angles. The bounded-grid compactness lemma of date.tex §3 would give a common finite CP factorization of
\[
 f_m(u_1+v_1,\ldots,u_m+v_m)
\quad\hbox{with slots}\quad
 u_1,\ (v_1,u_2),\ldots,(v_{m-1},u_m),\ v_m . \tag{8}
\]
All scalings are common or factor by slot.

The proof of date.tex §3 applies verbatim to products of tori of different dimensions and any trigonometric polynomial in their coordinates. Replace one slot at a time by a semialgebraic family solving the finite basis of linear pairing constraints. The positive square roots of Choi matrices then give Kraus families analytic on dense open subsets of their slot tori. In (8), the substitutions $u_a\mapsto u_a+s_a,\ v_a\mapsto v_a-s_a$ preserve all sums. The projection of this $m$-torus product of shifts to **each individual slot** is open and onto, including every interior pair. Thus the shifted origin can be put into all the dense open subsets at once. Pulling back the products of Kraus entries yields an analytic SOS of (8) near zero. Set all $v_a=0$. The leading nonzero term is $3^{-m} F_m(u_1,\ldots,u_m)/864$, since the counter vanishes at the selected length. The leading term of a sum of real analytic squares is a sum of polynomial squares, contradicting (1). This proves $u_{m+1}^{\rm cp}=\infty$ even at equal lengths. Larger equal-length widths are unbounded too by summing away extra exterior blocks of the same length.


There is already a classical obstruction at two slots on the triggered laws. Put only the first phase across a cut and let the remaining phases use fixed independent angles, by the same density argument. Take all vectors supported on their first coordinate, with angles $(\alpha+\beta,0,0)$ at the first phase and $(\pi/2,0,0)$ thereafter. Equation (1) becomes the positive multiple $c^{m-2}3^{-m}\sin^2(\alpha+\beta)$. Choosing $\beta_j=-\alpha_j$ for arbitrarily many distinct points in a short interval gives a matrix zero on the diagonal and positive elsewhere. Every nonnegative factorization requires distinct row supports, so $u_2^{\rm cl}=\infty$ even at equal lengths. The same argument works after adding the matching parameter at a match.

## Stationary CP existence at all other parameters

Suppose $t\in[0,1]$ is outside $\{q^{m-1}:m\ge2\}$. The following proof can be omitted for the hierarchy alone. It also shows how a counter decaying more slowly than the active obstruction can compensate a fixed non-CP map. Maintain a finite classical label $\min(n,N_*)$ of the current number of phases, with a sufficiently large cutoff $N_*\ge3$ specified below. Use two direct-sum parts during every active period, an oscillator of mass 1 and an additional register of mass 2, before division by 3.

**Oscillator.** Keep $X,Y,B_i,C_i$ as before with two blanks instead of one. Replace the Choi output in (2) by
\[
                  \tfrac13 \left(X_{[3]}+\operatorname{diag}(X_{i-1,i-1})\right).
\]
This is CP, has the same trace and agrees with the original after changing the signs of the off-diagonal entries in the first factor of $Y$. This sign change commutes with the following diagonal multiplications in the tuple recurrence. Write $\widetilde Y$ for the new block. One special blank of mass $s$ makes its combined mass at $n\ge2$ equal to
\[
                 b_n=\operatorname{tr}\widetilde Y+s=\tfrac23 c^{n-2}.
\]
Indeed at the first switch allocate to $\widetilde Y$ and this blank together $(2/3)\operatorname{tr}X$. At each following switch allocate them $c(\operatorname{tr}\widetilde Y+s)$. The difference from the new $\widetilde Y$ mass is a nonnegative functional, by the contraction of $K$. The same formulas can be added on arbitrary input blocks. All unallocated mass goes to the ordinary blank. The first-switch charge including the $C_i$ is at most $(2+c)\operatorname{tr}X/3$. Thus these are CP switches preserving total oscillator mass.

On labels $n<N_*$ send all oscillator mass to $L$ at a test. At $n\ge N_*$ use the oscillator term of (3), replacing $\langle p,Yp\rangle$ by
\[
           \operatorname{tr}\big[(I+2\Pi-pp^*)\widetilde Y\big]+s,
         \qquad \Pi=\sum_i |i,i\rangle\langle i,i|.
\]
This is a positive effect after the factor $1/96$, since $I+2\Pi-pp^*$ has spectrum in $[0,3]$. The sign change applied to $pp^*$ gives $2\Pi-pp^*$. Hence the extra high mass under this replacement is exactly $b_n/96=c^{n-2}/144$ before the common division by 3.

**Register before the cutoff.** It pays the entire high mass for $n<N_*$. For each $n$ in this range there is a finite Fourier unit column $V(\theta_1,\ldots,\theta_n)$ of characters with indices in $\{0,\ldots,L-1\}^{3n}$ divided by $L^{3n/2}$, and a positive contraction $E_n$ for which
\[
              V^* E_n V=\tfrac32 f_n .
\]
Indeed the right side is at most $3/4$ and strictly positive for every $n\ge2$ here. For $n=1$ it is constant. For a strictly interior polynomial $g$, divide its Fourier coefficient of frequency $d$ by $\prod_j(1-|d_j|/L)$ on the fixed support for sufficiently large $L$. The resulting polynomial converges uniformly to $g$ and remains between zero and one. Take the compression of multiplication by this polynomial on the character box with sign convention $E_{a,b}=\widehat{g_{\rm adjusted}}(b-a)$. Counting pairs gives $V^*EV=g$. Take a single $L$ large enough for the finite list. A new phase appends a fresh phase-zero column by tensor product. $G$ rotates only the current coordinates by a diagonal unitary. At a test the mass-two register then contributes exactly $3f_n$ before normalization.

**Register at and after the cutoff.** Discard the preceding register on entry and initialize three classical indicators $a,b,d$ to one. At each further switch their survival factors are $q,q^2,c$ respectively, with $d\le b$ always. For example a common uniform draw at each switch with these three thresholds gives rational transitions. Rotations do nothing. Let $\lambda=q^{N_*-1}$, $\mu=c^{N_*-2}/144$. Use the high probability
\[
                 \tfrac12\left[\tfrac14
                         (t^2-2t\lambda a+\lambda^2 b)-\mu d\right]. \tag{9}
\]
Its expected high mass on a register of mass 2 is exactly the original counter contribution $(t-q^{n-1})^2/4$ less $b_n/96$. For $t>0$ choose $N_*$ so large that $(t^2-2t\lambda)/4\ge\mu$. For $t=0$ require $\lambda^2/4\ge\mu$, possible because $q^2>c$, and use $d\le b$. The upper bound by one holds on every indicated classical state since $t,\lambda\le1$. Restrict the state list to $d\le b$. This proves the CP test, including the complement.

**Other letters and stationarity.** Define a linear decoding $\pi$ on the whole hidden Hermitian space after dropping cross-block entries. It preserves trace, reads flags directly, changes signs on the off-diagonal first-factor blocks of $\widetilde Y$ and sends both oscillator blanks to the original blank. On one unit of prefix-register mass it places $Q_n/2$ in $Q$ and the rest in the blank, where $Q_n=(1,q^{n-1})^\top(1,q^{n-1})$. On one unit of tail-register mass it places
\[
                 \tfrac12\begin{pmatrix}1&\lambda a\\
                                         \lambda a&\lambda^2 b\end{pmatrix}
\]
in $Q$ and again the rest in the blank. The expectations reconstruct the original counter. On every hidden density the trace norm of the decoding is at most 3. The sign change is twice a trace-preserving pinching minus the identity. The counter estimate follows by summing the absolute entries including the blank. Thus (5) applies with the very same $b$ to give positive effects $g_i\pi$ on the full hidden cone.

Encode each fixed $W_i$ and the seed using its chosen tuple or flag, and the corresponding oscillator and register. For a tuple at or beyond the cutoff use the indicated distribution of indicators. Use these preparations in $J$ and (5). The hidden $D$ acts just as before. The ordinary maps have unscaled total trace $5\operatorname{tr}+(r-1)\operatorname{tr}_U$ on all inputs. Since $\pi$ preserves trace and flags, the full sum is trace preserving by (5). On the encoded tuples all updates project correctly, with the maps sending encoded columns into nonnegative mixtures of encoded columns. In particular this assertion for $C$ uses the combined reading of both summands, not either separately.

The closed convex hull of encoded tuples and flags is compact, and the aggregate CP map preserves it. A fixed state in this hull exists by Cesàro averaging and must project to $e$ because the aggregate there decodes to $e\tau$. This gives the required stationary law. The reset $J/b$ makes this fixed state unique since removing it leaves a positive map of trace contraction $1-1/b$ on Hermitian matrices. For rational $t$, all maps are rational in real and imaginary parts, including the adjusted Fourier coefficients, the character outer products at rational phases, and the tail-register probabilities. Solving the unique rational stationary system gives a rational density.

## Binary transfer

Apply static.tex §7 at a fixed sufficiently small source tolerance, with an alphabet and a code length $L$ independent of the selected parameter and of the eventual requested bit bias. The one-register construction there works for ordinary positive and CP maps, keeps a fixed finite dependence range, and the cylinder identity is
\[
           Y[11c_{i_1}11\cdots c_{i_s}11]
                =2^{-2}(b\,2^{-L})^s P[i_1\cdots i_s].
\]
For $u_{m+1}$ encode the chosen source words by $c_i11$, with the initial $11$ on the first slot. Make the interior source slots one letter longer than the two exterior ones using pre-test padding by $D$. Both exterior binary slots can now be padded to the common interior length by summing missing bits on the left of the first and right of the last. Stationarity and consistency preserve the table and taking sums preserves factor width.

For $w_m$ use the register proof of the code in static.tex §7. A bit word sums over buffer paths. On one such path, its source register experiences a prescribed source word, possibly with extra resets to $e$ at mass and unchanged carries. Treat each extra reset in (6) just like $J$, with the finite mixture defining $e$. Scalar routing weights are nonnegative. For each fixed choice of the finitely many buffer states at the slot boundaries the sums over internal paths are independent across slots, hence they are sums of CP factors within each slot. The initialization with retained indices consists of finitely many fixed preparations, obtained by fixed source operations on $e$. These operations can be prepended inside the first slot. Take a direct sum over the *current* buffer state at each cut. For each input and output buffer pair, add the CP factors over the internal paths with those endpoints. By uniform.md this costs only a fixed multiplicative constant independent of the number of slots. This proves the binary upper bound and completes the transfer.

## Scope

These examples separate the slot thresholds in the stationary-process problem. Their phases are successive independent stages, and (8) translates neighboring pairs of phase variables. No implication is claimed for the stricter class of kernels $h(\theta_1+\cdots+\theta_k)$ of one common sum in date.tex.
