# Full Schatten grids and linear dimension reduction

**Jason Gray and Nick Etz** · Research note with AI assistance from Codex and GPT-6 Luna readers.

The [tensor-line barrier](schatten-energy.tex#L464-L535) supplies small matrices for pure tensor directions. Here is a criterion for the **whole** grid, with every chord retained. It relates a positive logarithmic power on these grids to a positive polynomial power for arbitrary linear subspaces. The reverse implication for unrestricted metrics would need a further argument.

## The criterion

Fix $1\le p<\infty$. Work over real vector spaces in complex Schatten class, as allowed for arbitrary metric maps. Let $l_p(r,D)$ be the worst least side for a real-linear embedding of an $r$-dimensional subspace of $S_p$ into finite $S_p^d$ with distortion at most $D$. In an Auerbach basis use the grid
$$
 G_r=[-1,1]^r\cap r^{-40}\mathbb Z^r,\qquad N_r=(2r^{40}+1)^r .
$$
Write $g_p(r,D)$ for the worst least side for the metric on this grid over those subspaces and bases. Use a common rescaling so distances or norms lie between their original values and $D$ times these values. Fixed-dimensional values at distortion greater than one are finite. For the linear assertion, compress finite-dimensional subspaces to finite matrices with arbitrarily small uniform error on the unit sphere. The Auerbach norms lie between $\|\cdot\|_\infty$ and $\|\cdot\|_1$, so are totally bounded for uniform approximation on a fixed cube. A finite net of realized norms followed by compression gives a common finite side. This argument makes no assertion of an effective modulus.

**Theorem.** For all sufficiently large $r$ and $1\le D\le r$,
$$
 g_p(r,D)\le l_p(r,D),\qquad
 l_p(r,(1+C/r)D)\le r^7 g_p(r,D) . \tag{1}
$$
The second estimate is read when the right side is finite. The constant can be absolute. A nonlinear grid map into matrices of side $d$ gives a linear map into a block diagonal sum of at most $r^7$ copies of the same target. The side multiplier is independent of $p$.

Consequently the following sets of positive exponents have the same infimum (and the same membership away from the boundary).

- Exponents $\alpha$ for which $l_p(r,r^\alpha)$ admits a computable upper bound in $r$.
- Exponents $\alpha$ for which $g_p(r,(\log N_r)^\alpha)$ admits a computable upper bound in $r$.

Only sufficiently large integers matter. In particular a positive power with **no** computable bound on full grids exists if and only if such a power exists for linear subspaces. All computability assertions here concern bounds on side length. They do not require an algorithm to compute $p$, the Auerbach basis or the embedding.

## One derivative distribution for the entire unit sphere

We adapt the [grid smoothing proof](schatten-products.tex#L205-L278). The use of all distances allows uniform bounds without lattice-aligned directions. Let $X$ be the given norm on $\mathbb R^r$, pick a noncontracting $D$-Lipschitz grid map $F$ into $S_p^d$ and translate it to vanish at zero. Round to the nearest grid point inside the cube, obtaining $f$, and extend by zero outside. Write $h=r^{-40}$. Then $\|f\|_\infty\le Dr$ and inside the cube
$$
 \|x-y\|_X-rh\le\|f(x)-f(y)\|_p
        \le D(\|x-y\|_X+rh).
$$

Convolve with a product of fixed smooth one-dimensional probability kernels supported after scaling on $[-b,b]$, $b=r^{-9}$, to obtain $G$. On the cube of radius $3/4$ about zero the uniform error is at most $Dr(b+h)$. For $\|u\|_X=1$ the second directional derivative is bounded by $CDr^3 b^{-2}$, by $\|u\|_1\le r$ and the $L^1$ derivative bounds of the product kernel. Let $Q=[-1/2,1/2]^r$. For $x\in Q$ take a secant of length $s=r^{-30}$, applying the rounded upper bound **inside** the convolution. Then
$$
 \|G'(x)u\|_p\le D(1+rh/s)+CDr^3 b^{-2}s
 \le D(1+O(r^{-9}))=:U .
$$
All constants are independent of $u$. For the lower estimate take $t=r^{-3}$ and the concentric cube $Q'$ of side $1-2t$. For $x\in Q'$,
$$
 \int_0^1\|G'(x+\theta tu)u\|_p\,d\theta
 \ge 1-\frac{rh+2Dr(b+h)}{t}.
$$
Integrating in $x$ and using $Q'+\theta tu\subset Q$ gives, for uniform $x\in Q$,
$$
 \mathbb E\|G'(x)u\|_p\ge 1-O(r^{-2}).
$$
Here $|Q'|\ge1-2rt$ and $D\le r$.

Take $m=r^7$ independent samples. A norm net on the unit sphere of mesh $r^{-3}$ has size at most $(1+2r^3)^r$ by the volume argument. Hoeffding and a union bound give simultaneous lower bounds $1-O(r^{-2})-1/r$ for the sample mean of the norms there, with failure probability at most
$$
 (1+2r^3)^r\exp(-2m/(r^2 U^2))<1.
$$
Fix a successful sample. Each derivative has operator norm at most $U$, so passing to the sphere loses at most $Ur^{-3}$. The linear map
$$
 v\longmapsto m^{-1/p}\operatorname{diag}
       (G'(x_1)v,\ldots,G'(x_m)v)
$$
has norm at most $U$ and on the unit sphere has norm at least the arithmetic mean just bounded, by the power-mean inequality. Rescaling proves (1). Its first inequality is restriction. $\square$

## Consequences and limit of this reduction

For $\beta>\alpha>0$, $(1+C/r)(\log N_r)^\alpha\le r^\beta$ eventually. Thus a computable grid bound at $\alpha<1$ gives a computable linear bound at every larger $\beta$. Conversely a linear bound at $\alpha$ immediately gives a grid bound at that exponent. Exponents at least one are harmless, since using an orthonormal row in an Auerbach basis costs at most $r$ in distortion (the Euclidean norm differs from the given norm by factors at most $\sqrt r$ in each direction). This proves the stated equivalence. The grid cardinalities are explicit computable integers, so a failure for grids also rules out any computable upper bound for the unrestricted metric problem at the same exponent.

More generally, if the linear side is computably bounded at $r^\alpha$, **every** $n$-point subset of affine dimension at most $(\log n)^a$ has computably bounded side at $(\log n)^\beta$ for $\beta>a\alpha$. Use a computable envelope on all dimensions up to $(\log n)^a$ (one may round $a$ slightly upwards to a rational while preserving strict inequality). Fixed small dimensions can be absorbed at any fixed excess above one. This includes arbitrary additional chords on an exponential grid of rank $r$. A single tensor-line test cannot establish the required polynomial linear gap by the barrier theorem.

The [later graph-energy bound](schatten-energy.tex#L39-L65) gives the unrestricted computable range above $|1/2-1/p|$ for $1<p<\infty$, with the [earlier upper estimate](schatten-audit.tex#L1839-L1858) above $3/4$ at $p=1$. The [subpower lower bound](schatten-products.tex#L87-L108) does not give any fixed positive exponent. Neither (1) nor the tensor-line obstruction settles whether the full-grid threshold is positive or excludes a harder family of larger affine dimension.
