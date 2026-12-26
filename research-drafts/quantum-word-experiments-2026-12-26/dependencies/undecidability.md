# Undecidability at any prescribed first unresolved slot

The preceding hierarchy survives a second independent matching parameter. For each desired tolerance there is **one polynomial family** of rational positive presentations of order 68 with two parameters $t,z\in[0,1]$, rational coefficients of total degree at most two, constant initial state, a fixed alphabet, one-dependence and every conditional symbol probability within the given relative tolerance of uniform. Here "rational" refers to rational parameters. Let $E$ be the compact matching set of realization.tex §2 and static.tex §4. Then

* If $(t,z)\notin\{2^{1-m}:m\ge2\}\times E$, a finite stationary CP instrument exists, rational on rational inputs.
* At $t=2^{1-m}$, for every $z$ one has $w_m^{\rm cp}\le1500$. For $z\in E$, even equal-length $u_{m+1}^{\rm cp}$ is infinite.

Hence for **every** $m\ge2$, at fixed $t=2^{1-m}$ and the dyadic inputs $z=B^{-l}$ of realization.tex §2, finiteness of $w_{m+1}^{\rm cp}$, finiteness of $u_{m+1}^{\rm cp}$ even at equal lengths, and existence of finite CP generators with or without dates are all r.e.-complete on this promise family. Every preceding slot width is uniformly bounded, independently even of $m$. The size 68 and the numerical bound 1500 also stay fixed for all desired source tolerances. The code transfer gives the analogous binary promise with fixed enlarged order, fixed numerical bound and fixed dependence range for each chosen tolerance.

## Modifications of the positive family

Use the parameters, tiles and nine seed pairs of static.tex §4. In this note write $(v,w)$ for fractions, $z$ for the matching parameter, $L_z(w)=a+z(d+ew)$, and retain $q=1/2$ for the counter of hierarchy.md. Choose rational $0<\chi<1$ sufficiently small for the tolerance. Adjoin a single active order-three block
\[
            A=\ell\ell^\top,\qquad \ell=(1,\chi v,\chi w)^\top
\]
to each mass-three tuple, normalizing by $d_{v,w}=3+\operatorname{tr}A=4+\chi^2(v^2+w^2)$. Use nine seed resets $J_i$ with these normalized tuples at phase zero. Tiles perform the affine substitutions on this block by congruence, and act by identity on **all** other blocks. A tile can act at every active stage. Other than resets, all previously named operations preserve this block until $C$, and the switch fills its blank as before on the old active blocks. Modify the test $C$ by adding the high effect
\[
       \alpha b_z^\top A b_z,\qquad
       b_z=(-a-zd,\chi^{-1},-ze\chi^{-1})^\top
\]
on the new block and sending the remaining trace to low. Fix rational $\alpha>0$ sufficiently small that $\alpha\|b_z\|^2\le1/16$ for all $z$. The new high mass on a mass-$d_{v,w}$ tuple is
\[
        F_n/288+M_n+\alpha(v-L_z(w))^2 . \tag{D}
\]
Here $M_n=(q^{n-1}-t)^2/4$ and $F_n$ uses the sine vectors from hierarchy.md.

For the reset construction (5) take a finite rational basis from the tuple states at the nine seed fractions, with arbitrary phases from the rational orbit, plus the flags. Their span contains all tuples at all fractions. For a fixed angle list multiply normalized states by $d_{v,w}$, then interpolate the six monomials through degree two on the seed grid. The arbitrary angle lists follow by density. This basis can be found effectively by closing the rational span of the seed inputs and both flags under $G,S$ until the span stabilizes, retaining independent reached columns. Extend the dual basis with sum equal to trace. Define $T_*$ using **all** the ordinary letters. Choose the alphabet size $b$ larger than twice their number and so large that each $g_i$ in (5) is strictly positive on every trace-one Hermitian matrix of trace norm at most **5**, uniformly over both parameters and $1\le r\le2$. This is effective by the same finite operator norm bounds, or real quantifier elimination. Use the same normalization and residual splitting with the new count of ordinary letters. The mass ratio of any tile on a normalized tuple lies between $4/(4+2\chi^2)$ and its reciprocal. Thus small $\chi$ and $r$ near one give the desired tolerance on reachable convex mixtures, including for the residual letters since $b$ exceeds twice the ordinary count. One-dependence and stationarity follow from the aggregate reset.

## All lower and upper slot tests

At $t=2^{1-m}$ with $z\in E$, choose a fixed seed and successive finite tile words giving mismatch tending to zero as in static.tex §6. Insert one such tile word just after this seed reset in the first slot of the lower-bound experiment of hierarchy.md. Pad as before. The unnormalized mass before the test has denominator the **initial seed** normalization $d_{\rm seed}$, since tile masses telescope. The low contribution is bounded by $(4+2\chi^2)/d_{\rm seed}$. Divide out the common scalings and send the high amplification length to infinity, then the mismatch to zero. Equation (D) gives the same nonzero scalar multiple of $F_m$. All equal-length and binary padding arguments are unchanged.

For the upper bound at $m$ slots use uniform.md. Adjoin the new physical block to each of the six labels and carry it by its CP congruences. At a test read its high and low effects directly in addition to the previous readings. Every new preparation, including all auxiliary terms, is now divided by $d_{\rm seed}$ or by the corresponding basis normalization in place of 3. There is no renormalization while a period runs. The old active components keep the same scalar multiple and the added block alone accounts for the changing mass. The same physical projection is used with identity on the fraction block. The bound becomes $1406+6\cdot3=1424$.

A shorter proof if only finiteness matters uses the segment argument of hierarchy.md. Active products are uniformly bounded because tile products are bounded affine substitutions on the square with fixed scaling $\chi$, acting on a separate block. The terminal high reading (D) retains its off-length margin and the new term is itself a separated square, by composition of the affine substitutions across slots. All strictly positive effects still have a common margin since the trace changes only by a bounded telescoping ratio.

## The stationary CP cases

For $t$ outside the dyadic trigger set use directly the stationary construction of hierarchy.md with the independent added order-three block, just as in the last paragraph for the slot factors. On arbitrary hidden Hermitian matrices the ordinary trace readings still equal the original trace readings after projection, since all the mass-changing tile operations act exactly on this unmodified block. Consequently the residuals normalize on the full space. The compact normalized convex hull argument now uses positive multiples of encoded tuples since mass may change. The unique stationary state is rational on rational parameters.

It remains to treat $t=2^{1-m}$ and $z\notin E$. Use the Bernstein replacement of static.tex §5 on the fractions. Explicitly, take singleton seed images for words shorter than a large length $l$, and all length-$l$ images of the square. These rectangles cover all reachable fractions, transition into each other under every tile, meet the compact orbit closure, and their non-singleton diameters shrink uniformly as $l$ grows. The mismatch therefore has a positive lower bound on this union for large $l$. On each rectangle take tensor Bernstein coefficients $A_s$ of $\ell\ell^\top$ at one sufficiently large common degree. They have entries in $[0,1]$, $(A_s)_{11}=1$, and $d_s=3+\operatorname{tr}A_s\in[4,4+2\chi^2]$. The scalar readings $u_s=b_z^\top A_s b_z$ satisfy $0<\alpha u_s<1/4$ by uniform convergence of the polynomial Bernstein coefficients to the corresponding grid evaluations. For the upper bound before approximation, $\alpha\|b_z\|^2\operatorname{tr}A\le3/16$. Seed matrices are available on singleton rectangles. Each tile congruence with its matrix $T$ has stochastic coefficients $p(s'|s)$ satisfying
\[
                    T A_s T^\top=\sum_{s'} p(s'|s)A_{s'}.
\]
This follows by the independent Bernoulli resampling of static.tex §5 for the affine map from each rectangle into its target, including degenerate components. The coefficient matrices themselves need not be PSD.

Use the same oscillator and auxiliary-register architecture as the stationary construction in hierarchy.md, carrying a classical label $s$ on both direct summands. On normalized active inputs at label $s$, the hidden oscillator has mass $1/3$ and the hidden extra register has mass $2/3$, as before. For every label the tile moves to $s'$ with **weight** $p(s'|s)d_{s'}/d_s$, preserving both other registers. These are CP operations. All preceding rotations and switches keep the label.

Choose the same sufficiently large cutoff $N_*$ as in hierarchy.md. For $n<N_*$ the prefix Fourier register alone supplies the high effect. Replace its target polynomial by
\[
              \frac{3}{2d_s}\left[F_n/288+M_n+\alpha u_s\right].
\]
This is strictly positive even at the triggered length, and less than one because $F_n/288\le1/2$, $M_n\le1/4$ and $\alpha u_s<1/4$. Thus the same finite character-box argument works simultaneously for the finite collection of $s,n$. For $n\ge N_*$ multiply the shifted oscillator effect of hierarchy.md by $3/d_s$ and replace the tail-register probability (9) by
\[
      \frac{3}{2d_s}\left[\tfrac14(t^2-2t\lambda a'+\lambda^2 b')
                                    -\mu d'+\alpha u_s\right]
\]
where $a',b',d'$ are the three indicator states. The cutoff argument from (9) gives positivity, and $d_s\ge4$, $\alpha u_s<1/4$ give the upper bound by one. Use complements into the low flag. The total normalized high readout is exactly $(F_n/288+M_n+\alpha u_s)/d_s$.

For a hidden active input $Z$ at label $s$ use the decoding
\[
          \pi_s(Z)=(3/d_s)\pi_{\rm old}(Z)
                         \ \oplus\ (\operatorname{tr}Z) A_s/d_s ,
\]
with identity on flags. This preserves trace on the entire hidden space, and its trace norm on densities is at most $(3\cdot3+9)/4<5$ since the sum of absolute entries of $A_s$ is bounded by 9. The weights on a tile give its correct trace on **every** input by summing $\sum_{s'}p(s'|s)d_{s'}=3+\operatorname{tr}(T A_s T^\top)$. All other ordinary operations preserve trace except the identical scaling on high. Consequently the residuals with $g_i\pi$ are CP and the aggregate preserves trace on the full hidden space. Every prepared tuple at seed fractions is available by the singleton rectangles, including basis states with any fixed phase history. The cone generated by the represented columns and flags is invariant, and the maps on it project to the original operations. These decoded columns are in the original real span by interpolation of the Bernstein coefficients, which are linear combinations of evaluations on each rectangle. Thus the aggregate projects to the stationary reset. Cesàro averaging on the closed normalized hull gives a stationary CP model. A dedicated constant-probability seed reset gives uniqueness and hence rationality as in hierarchy.md.

Combining this with realization.tex §2, where $B^{-l}\notin E$ holds exactly on the halting inputs of a fixed universal machine, proves the decisions stated above. As usual this is r.e.-completeness on the specified dyadic promise. No decision claim for unrestricted arbitrary analytic kernels follows.
