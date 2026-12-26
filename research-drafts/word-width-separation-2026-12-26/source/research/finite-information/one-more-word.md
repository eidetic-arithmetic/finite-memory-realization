# An exponential price for one more word

## Result

Use the [word widths](../realization-limits/many-cuts.tex#L69-L109). A slot supplies a whole word. The classical factors are nonnegative. The quantum factors are PSD states, completely positive maps and PSD effects, with no normalization required. Width counts coordinates or matrix order. For $w$ the lists are arbitrary and for $u$ the words within each list have equal length.

**Theorem.** Fix $0<\eta<1$. For all sufficiently large even $t$ and **every** $2\le m\le 2^t$ there is a stationary one-dependent hidden Markov law on 14 letters with
$$
  w_j^{\rm cl}\le C m t^2\quad (2\le j\le m),
  \qquad u_{m+1}^{\rm cp}>2^{2t}.
$$
Every word has positive probability. After every history each next letter has probability in $[(1-\eta)/14,(1+\eta)/14]$. The marginal is uniform. In the lower test all $m+1$ slots can even have the **same** length $O_\eta(t)$. The source itself has at most $m\,2^{O(t)}$ classical states. Constants are independent of $m$. Thus even at the top of this range the ratio of the two width bounds is exponential in $t$.

We use OpenAI 126 with a fixed enlarged local alphabet. Its size affects the constants, including the number of bits per cell, never the 14 letters of the source. We use the **union** from the [matching experiment](HANDOFF.md#the-experiment-i-would-do-next). Even though it involves every phase, the upper test can follow just one pair, and the lower test can erase all untouched phases in each repair term.

## The table and its two prices

Use [OpenAI 126's cell construction](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Exponential-PSD-rank-of-positively-shifted-matching-matrices-October-5-2026/build/source/sections/matching.tex#L41-L102) on $t$ cells, each of fixed even size $k$ chosen below. There is one charge and the auxiliary degree is 100. The row alphabet of a cell consists of the subsets of its prescribed weight, and the column alphabet gives ordered terminals and an internal pairing. All cell choices on each side are independent inputs. A row is an odd cut and a column specifies a perfect matching. Label its $B=kt/2$ pairs by auxiliary edges and by the cell and local index of each internal pair, using a fixed ordering within the cell. A given label sees at most two specified cells on each side, regardless of their contents.

Take $m$ copies with independent inputs. In phase $h$ write $E_{hp}$ for the crossing bit of pair $p$, $H_h=\sum_p E_{hp}$ and $U_p=\max_h E_{hp}$. Put
$$
           S_\rho=\sum_p U_p-1+\rho,\qquad 0<\rho\le1 .
$$
Every $H_h$ is odd. For **any** whole phase $a$ we have the nonnegative formulas
$$
 S_\rho=(H_a-1+\rho)+\sum_p(1-E_{ap})U_p,\qquad
 B-S_\rho=(1-\rho)+\sum_p(1-U_p).                         \tag{1}
$$
In particular $0\le S_\rho\le B$.

Serialize an odd phase as row then column, an even phase as column then row. Use a fixed surjection of $b$ bits onto each local alphabet, taking a common $b$ for both sides and all cells. One side has $s=bt$ bits. Put a cut in the **middle** of every phase, so that every slot contains only row data or only column data. Each slot sees one or two sides. Use one encoding for each input on the lower test.

## Lower bound on the panel

For $1/2\le\rho\le3/4$ this $(m+1)$-slot table has CP width greater than $2^{2t}$. Here are the details, including the uniformity in $m$.

Suppose otherwise. In each row slot the matrix function of its $j=1$ or $2$ independent row inputs is a state, effect or Choi matrix. Realify it, compress to the span of its ranges and use [maximum determinant normalization](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Exponential-PSD-rank-of-positively-shifted-matching-matrices-October-5-2026/build/source/sections/matching.tex#L13-L39). Its order is $R\le2^{4t+1}$, its trace is at most $R$ and a convex combination is $I$. A zero slot is impossible. This coordinate change will be undone before contraction.

Use $L=2^{99}$, $\tau=1/1000$, $\lambda^\tau\ge2^{64}L^8$, then choose $k$ large enough for the [local variance hypothesis](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Exponential-PSD-rank-of-positively-shifted-matching-matrices-October-5-2026/build/source/sections/matching.tex#L41-L55). Apply [Fourier smoothing](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Exponential-PSD-rank-of-positively-shifted-matching-matrices-October-5-2026/build/source/sections/fourier-smoothing.tex#L42-L104) to $N=jt$ cells with trace bound $R$. For the chosen columns the restricted average is a sum of matrix squares with
$$
 \sum_{q,p}\lambda^{\operatorname{dist}(q,p)}
               \|\widehat H_{q,p}\|_F^2\le L^N R^{3/2}2^{N/2}.
$$
The choices **can all be made at once** since each column side serves just one row slot. The intervening column slots accept the chosen sides independently.

Discard frequencies at distance greater than $\lfloor\tau t\rfloor$ from their branch center. Cauchy–Schwarz over at most $L^N$ characters per branch bounds the squared Frobenius error of the entire stack uniformly by
$$
                 e^2=L^{2N}R^{3/2}2^{N/2}\lambda^{-\tau t}.
$$
The original stack has operator norm at most $\sqrt R$. Multiply each truncated branch by its center character, preserving its square. Each entry now has block degree at most $\lfloor\tau t\rfloor$ in each phase. Apply the tensor product of the $j$ [parity functionals](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Exponential-PSD-rank-of-positively-shifted-matching-matrices-October-5-2026/build/source/sections/parity.tex#L131-L150). It is positive on these squares by tensoring their moment matrices, and has sup dual norm at most $L^N$. Testing on real unit vectors, the signed average $G$ of the original normalized matrix satisfies
$$
       G\succeq -L^N(2\sqrt R\,e+e^2)I\ \succeq\ -2^{-10t}I
$$
for large $t$. Indeed $e^2\le 2^{-57t+3/2} L^{-4t}$.

Add $\delta I$, $\delta=2^{-10t}$, and undo the normalization and compression. This is a signed average of actual matrices plus $\delta$ times an ordinary convex average of them. Both averages use real coefficients so the result is in the image of realification. Restore the complex matrices. Every corrected factor is PSD, hence the contraction with the fixed column factors is nonnegative.

Expand in the corrections. In an untouched phase every internal crossing is zero under the restriction. Each terminal disagreement is its own square of degree at most two, hence has nonnegative functional value. Their sum has value zero, so every crossing has value zero. Since
$$
                         U_p=1-\prod_h(1-E_{hp}),
$$
the product functional simply deletes the untouched phases from each union. This holds also with arbitrary joint row values in repaired slots, by first fixing those values. The uncorrected term is $\rho-1\le-1/4$. Each remaining term before its weight has absolute value at most $B+1$. The aggregate error is at most
$$
                 (B+1)((1+\delta)^m-1)=o(1).
$$
This contradicts nonnegativity. In particular there is no factor $m$ lost in the exponent from grouping across the cuts.

## One stationary source

Take $\rho=1/2$ in the actual source and $D=2ms$. The alphabet consists of signed letters $J,0,1,N,C$ and four flags $F_{\sigma,o}$ with $\sigma,o=\pm1$. Work with unscaled updates, dividing each by 14 for probabilities. The linear state is mass $a$, a signed vector $y$ indexed by binary prefixes of length at most $D$, and a flag difference $z$. Start at $(1,0,0)$. Unless explicitly set, the new $y,z$ are zero. All nonflags preserve mass.

* $J_\sigma$ sets $y'=\sigma a\,e_{\varnothing}$.
* A signed bit appends that bit linearly to $y$, dropping overflow, and multiplies by its sign. $N_\sigma$ sets $y'=\sigma y$.
* $C_\sigma$ sets $z'=\sigma\sum_{|v|=D} y_v(2S_\rho(v)/B-1)$.
* $F_{\sigma,o}$ sets $a'=a+\sigma\eta z,\ z'=o(z+\sigma\eta a)$.

The cone $\|y\|_1+|z|\le a$ is preserved. In flag coordinates $f_\pm=(a\pm z)/2$ a flag multiplies $f_\pm$ by $1\pm\sigma\eta$ then swaps the entries if $o=-1$. Every scaled letter mass lies in the required interval times $a$. Their sum as maps sends every state to $(a,0,0)$. This proves consistency, stationarity and independence across a gap of one omitted letter. The starting marginal is uniform.

For a smaller hidden Markov realization merge prefixes of equal length with the same completed union of crossing labels and the same current partial phase. At phase completion update the union and clear the phase. This quotient has at most $(D+1)2^{B+2s}$ payload coordinates and preserves the formulas. At mass one the cone section is the convex hull of the signed coordinate vertices of the payload and flag. Decompose each scaled letter image at every vertex into nonnegative multiples of vertices. These columns give a finite nonnegative instrument with stochastic sum. Any stationary distribution of the sum projects to the reset state by the sum formula and therefore gives exactly the required law.

## All words through m slots

Fix $j\le m$ slots. We give a nonnegative weighted path calculation. Its boundary states number $O_k(D B)$, irrespective of the lengths or number of preparations in the slots. Each slot acts by the matrix of paths through **its own word**, with a boundary operation at the end. The initial vector and final functional can be absorbed into the outer slots. Include the scalar $14^{-|w|}$ per word. These matrices need only reproduce the word experiment. The preceding section gives the physical instrument.

Outside a preparation use two flag states with masses $f_+,f_-$. A flag acts as above. A bit, pad or read outside a preparation restores the equal split of the incoming mass. A preparation consumes either flag state and starts the following calculation with its mass.

From a $J$ take the maximal subsequent run of bits and pads. A **success** means that it has exactly $D$ bits and the next letter is a read. Every other outcome is an **abort**, including the end of the entire experiment. The physical rule on abort is the continuation from $(a,0,0)$ at the interrupting letter, consuming that letter once. This also applies to an invalid read. To realize this distinction nonnegatively, start two branches.

1. The abort branch carries just a bit counter capped at $D+1$. It dies at a successful read. Otherwise on interruption it acts on the interrupting letter from the equal flag split, and on termination it pays one.
2. The success branch dies on overflow, interruption other than a successful read, or termination before a read. It tracks the product of the signs including preparation, bits, pads and read. At the successful read it outputs the two weights $S_\rho/B$ and $(B-S_\rho)/B$ to the two flag states, swapping them for negative product. The following paragraph implements these weights without retaining the payload.

The success branch splits at preparation into the two local terms and the two lists of $B$ terms in (1), each scaled by $1/B$. Use as $a$ in (1) the **first phase whose first and last bits are in the same slot**. At most $m-1$ slot boundaries can separate those bits for distinct phases, since their interiors are disjoint. Thus a successful read always has such a phase. Pads and empty words cause no exception. With $i$ bits so far, the next bit belongs to phase $1+\lfloor i/(2s)\rfloor$ at offset $i\bmod 2s$. At each slot end set a split flag if $i\bmod 2s\ne0$, keeping it set through that phase. Clear it just after processing the last bit of the phase. A second bit records whether the first whole phase has already finished. A boundary between phases breaks neither. When a whole phase is first detected, the local term can multiply by $H_a-1+\rho$ using just the current word and entering counter. In particular the local computation may reread the corresponding substring of this slot. The other local term uses $1-\rho$.

For a pair term, retain the chosen label $p$, the union bit so far, and the crossing at the first whole phase once identified. In the current phase keep the partial or complete symbols for the at most four relevant cell positions. The counter locates those bits even if the cut is inside a codeword. Decode the crossing when the phase ends and clear these symbols. All of this uses $O_k(1)$ choices beyond the counter and label. At a successful read pay the indicated zero or one in (1). No guess of the location of the first whole phase is needed.

These rules define finite matrices even on unreachable incoming states, which can be given zero transitions wherever the local rule needs unavailable data. At the final boundary accept both flag states and the abort branch with unit weight, rejecting every pending success branch. For each preparation exactly one of abort and success contributes. The success terms sum to the required split by (1). A new preparation interrupts the old one before opening its own branches. Induction over these runs proves the formula even with many resets and tests inside a word. This gives $O_k(m t^2)$ width.

At $\rho=1$ there is even a stationary classical instrument of this size. At each preparation sample $p$ uniformly, track only its union bit and local symbols as above, with no whole-phase test, then use $U_p$ in place of $S_\rho/B$ in the flag split. For each fixed label this is the preceding signed cone construction on the smaller payload. Use their direct sum of payload coordinates and prepare the uniform mixture. The signed sum still resets and the uniform average is exactly $S_1/B$.

## Equal lengths and positive shift

Use positive signs throughout. Prepare before the first bit, read just after the last, then repeat $F_{+,+}$ a total of
$$
 \ell=\left\lceil\frac{\log(1+4B)}
                        {\log((1+\eta)/(1-\eta))}\right\rceil
$$
times. Pad by positive $N$ inside the preparation to give all slots length $\max(2s,s+1+\ell)$. In the last slot place pads before the read. With $A_\pm=(1\pm\eta)^\ell$ the unscaled mass is
$$
 A_-+(A_+-A_-)S_{1/2}/B
   =\frac{A_+-A_-}{B}\,S_{\,1/2+B/(A_+/A_--1)} .
$$
The shift is in $[1/2,3/4]$. The scaled word probabilities differ from this table by a common positive factor. This proves the lower bound and completes the theorem.

The [precision theorem](precision-at-one-more-word.md#the-precision-scale) shows why the separation needs high accuracy. Even after the scalar rescaling of this last panel, an arbitrary perturbation can incur the product of the parity functional norms.
