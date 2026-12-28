# One strategy, four regions and the local order of Nash selection

Jason Gray and Nick Etz · Research manuscript with assistance from OpenAI Codex, GPT-6 Luna, GPT-6.3 Astra and GPT-6.2 Sol.

**Contributions relative to the private series.** Sections 1 and 3 reconstruct the inverse, selection and computability theorems. The [proof audit](verification.md) supplies details of their analytic and recursion-theoretic inputs. Section 2 adds a divisibility obstruction to the alphabet bounds, resolving an infinite family of off-centre interval minima. Section 4 reconstructs the inactive projection also recorded independently in the guide at 3e07c1480. Section 5 gives a sharp rank bound for how many blocks must be retained even with overlapping faces. It uses inactive projection to extend the finite local matching theorem to Nash segments without a gap at zero activity. Section 6 gives a bounded versus unbounded projection dichotomy for one dominant player and extends matching to part of the endpoint case. The matching data are intrinsic. We give no algorithm extracting them from a table.

## 1. Four images of one correlation

Fix finite questions and answers, a rational law $\mu$ and rational vector payments $f$. Apply
$$
 M(p)=\sum_{xyab}\mu(x,y)p(ab\mid xy)f(x,y,a,b)
$$
to the convex hull of deterministic local tables, the closure of finite-dimensional tensor tables, commuting tables and nonsignalling tables. Denote the images by $P,K,L,N$. Tensor play uses a bipartite state and local measurements. Commuting play uses one Hilbert space, a vector state and measurements commuting across parties. Nonsignalling fixes each marginal independently of the other question. Synchrony means agreement on identical questions with probability one. A price may change the strategy. The coordinates of a point cannot change it.

**Theorem 1 ([three](payoff-regions.tex#L80) and [four](four-regions.tex#L78) regions).** The exact conditions are nonempty compact convex sets $P\subseteq K\subseteq L\subseteq N$ with common affine hull, rational polytopes at both ends, an enumerable dense set of rational points for $K$, and an effectively open complement for $L$ in a rational box. One symmetric deterministic table paying only vertices of $N$ on independent uniform questions suffices. Every point has a synchronous witness in its model. In rational coordinates on the hull there is a common $\gamma>0$ such that for $C=P,K,L$ and every $\|\theta\|_1=1$,
$$
 h_C(\theta)-\theta\cdot M(p)\ge
 \gamma\sum_x\Pr_p(a\ne b\mid x,x)
$$
in that model. For three images delete the conditions involving $N$ and allow arbitrary rational payments.

**Proof from the analytic inputs.** Local deterministic tables span the nonsignalling affine space by single changes of default answers for marginal directions and double differences for zero-marginal rectangles in each cell. Rational linear images give the endpoint assertions. Rational finite states and effects are dense by mixing toward positive definite data before rational approximation preserving sums. Enumerate all dimensions. For commuting play, compactness and the limiting positive functional representation for the moment hierarchy ensure that strict rational support bounds hold at finite stages. Enumerate them by real quantifier elimination and use separation.

Work in the common rational hull, taking a one-answer rule in dimension zero. In the [joint prefix theorem](joint-prefix.tex#L42) lower $E$ and upper $F$ in the cube satisfy $E\subseteq F$, with $E$ possibly empty. Lift by $J(x)=(\tfrac14\mathbf1+\rho x,\tfrac34-\rho\sum x_i)$, $\rho=1/(4d)$. Accept a prefix below a strict coordinatewise majorant from $J(E)$ and reject if no weak majorant in $J(F)$ exists. Density and finite covers give the two searches. Choose digit expansions with nonzero tails. The weighted estimate and simultaneous witness construction use a common partition for all tracks at each level. For the resulting vector $G$ write $c=\sum J_i$, $Z=(c-\sum G_i)/\rho$, $R_i=(G_i-1/4)/\rho$ for $i\le d$. The all-ones price gives $Z\ge0$. Applying the positive bound at $(\theta,0)+t\mathbf1$, $t=\max(0,-\min_i\theta_i)\le1$, cancels $tc$ and gives $\theta R\le h_U(\theta)+tZ$ for the respective $U=E,F$. One zero-cost table supplies the vector. For empty $E$ use the positive lower bound on the matrix cost instead.

At an outer face use the [positive square readout](four-regions.tex#L170) and [barycentric charts](four-regions.tex#L277). Transfer mass only from a coordinate bounded below to nonnegative coordinates. In a chart $o+\epsilon V u$ use the lower enumeration filtered in the open patch and the upper preimage in the closed patch, as in the chart construction. Retain charts whose interiors meet the upper body and distinguish empty lower patches by finite choices. These are existence quantifiers. The positive readout has the same support bound with cost $Z$ and nonnegative cell entries. The radial deduction and pivot reserve keep every cell in $N$.

Measure from rational $b\in\operatorname{ri}P$ with support reserve $r>0$, put $h=h_{C-b}(\theta)$ and $v=o-b$. Use vertex labels for $P$, chart labels gated by model availability and outer vertex labels gated by the finite-field test. With $q$ questions per side let $m,w$ be mean and joint participation for a label, $\Delta=2q^2(m-w)$, and $D$ its summed within-label diagonal disagreement. Unavailable labels contribute at most $(M_0\sqrt\eta+\epsilon\operatorname{poly}(k))m$ by selective play, with test value at most $\eta$ and exponentially small chart scale $\epsilon$ in $k$. Available charts with $\theta v<r/2$ use $r/2$ in place of $M_0\sqrt\eta$. Both have uniform slack. Otherwise choose $c_1\theta v\ge\|V^t\theta\|_1$ with fixed large $c_1$. For an ordinary strategy the price of the corrected readout $VY-c_1v Z$ is at most $(h-\theta v)/\epsilon$. The [matched-label estimate](payoff-regions.tex#L245) therefore bounds the actual contribution by
$$
 hw+\epsilon J_k(\Delta+\sqrt{\Delta D})-\epsilon HrD/2 .
$$
Here $J_k$ is polynomial independently of $H$. Take $Hr/2\ge1+J_k^2/4$, then $\epsilon(J_k+1)\le r/(4q^2)$ using the polynomial question bound. The cross term costs at most $\Delta+J_k^2 D/4$ before scaling. Vertex labels of $P$ cost at most $hw$. Sum using $\sum m=1$ and $\Delta+D\le3q^2m$. This gives the margin. In reverse hold the label fixed and tensor the successful gate with the vector witness. Synchronous mixtures and closure suffice. Outer vertices use perfect synchronous nonsignalling strategies.

Finally implement each rational lottery by [cyclic conversion](regions-audit.tex#L970). Constant Fourier modes give its exact mean. The other modes have arbitrarily small operator norm and cost at most that norm times a fixed multiple of the summed answer variances, controlled by diagonal disagreement of the averaged strategy. Reserve half the margin before conversion. Ignoring the added questions retains the witnesses. For three regions choose an enclosing rational polytope in the common hull. $\square$

**Normalization and attainment.** Affine calibration changes support by $h_{AC+b}(\theta)=h_C(A^t\theta)+\theta b$. Absorbing question weights into signed coefficients need not preserve Boolean payments. Exact tensor and commuting maxima for predicates are $(0,0)$ or $0<u\le v\le1$ with $u$ left c.e. and $v$ right c.e. A supported win gives positive classical success. Conversely take $P=[0,p]$, $K=[0,u]$, $L=[0,v]$, $N=[0,1]$ with rational $0<p<u$. The [fixed-predicate theorem](../separable/prescription/games.tex#L42) permits a varying rational law exactly for $\inf_{v>0}u/v>0$. Requiring a synchronous predicate on i.i.d. questions changes the criterion to $\inf u>0$. Synchronous witnesses alone do not impose that rule. [Proposition 1.3](../separable/prescription/games.tex#L121) rules out a uniform bounded-size choice from arbitrary promised one-sided names.

For the constructed tables [normal spatial and finite-dimensional images agree](verification.md#exact-normal-spatial-attainment). At a supporting price synchrony splits each pure maximizing state into finite positive Schmidt eigenspaces, and a point of a $j$-face needs at most $j+1$ such blocks. At rational prices transcendental maxima are impossible at fixed dimension by semialgebraicity. Thus $p=1/4,u=1/\pi,v=1$ gives a computable optimum with no normal spatial maximizer.

## 2. A divisibility cost for answers

Assume independent questions with the same full-support law, all payments in $N$ and synchronous nonsignalling witnesses for its vertices. Fix a vertex and an affine price $0\le g\le1$ on $N$ equal to one there. Let $r=\max_P g$. At question $x$ the two witness marginals agree, say $\mu_x$ of support size $n_x$. Put $p_j=\Pr(n_x=j)$. The [joint demand bound](regions-audit.tex#L1063) gives $r\ge B=\mathbb E_{x,y}1/\min(n_x,n_y)$. We quantify a missing cost for successive sizes.

**Theorem 2.** For every $k\ge2$, writing $l=k+1$ and $\delta=1/(8l^3)$,
$$
 r\ \ge\ B+\frac{\delta^2}4\min(p_k,p_l)^2 .
$$

**Proof.** Use the classical independent product of the witness marginals. In each cell all edges of the witness support pay price one by full support. Its product mass is at least $\sum_a\mu_x(a)^2$ because each row's neighbors carry at least its mass. The column version holds too. Hence on equal sizes $j$ the excess over $1/j$ is at least $\|\mu_x-\mathbf1/j\|_2^2$ on the support.

Call a question of size $j=k,l$ bad if some mass differs from $1/j$ by more than $\delta$. If at least half of either size is bad, the two-bad square of that size already pays the required excess. Otherwise consider good pairs with sizes $k,l$. Exactly $l$ edges would force each column to have a single neighbor. A row with $h$ neighbors would have $|1/k-h/l|\le(l+1)\delta$, impossible since $k\nmid l$ and $(l+1)\delta<1/(kl)$. Hence the product mass is at least
$$
 (l+1)(1/k-\delta)(1/l-\delta)
 \ \ge\ 1/k+1/(2kl).
$$
Indeed $(l+1)(k+l)\delta\le1/2$. Even the ordered good rectangle has probability at least $p_kp_l/4$. All other cells pay at least their baseline. $\square$

**Corollary 2.1.** For every integer $k\ge2$ let
$$
 t=1-1/k,\qquad a=1/(2k^2),\qquad
 b=1/k-t^2/(k(k+1))+\epsilon,\qquad
 0<\epsilon<\delta^2/(16k^2)
$$
with rational $\epsilon$. For $P=K=L=[a,b]$, $N=[0,1]$ the minimum is exactly $k+3$ common answers, even with all the conclusions of Theorem 1.

**Proof.** Suppose $k+2$ answers suffice, padding if necessary. At each question the two endpoint support sets are disjoint because the same diagonal answer cannot pay both endpoints. Write $n_x$ for the upper support size. It is at most $k+1$. For the lower witness let $s$ be the fraction of questions with at least two answers in its support. The lower price $1-z$ has gap $a$ from one. Its product strategy pays one whenever either support size is one. Thus $s\ge\sqrt a$, but more is needed if larger supports occur.

Let $h=\Pr(n_x<k)$, $\beta=p_{k+1}$. On questions outside the exceptional fraction $h$, lower support has size at most two. Therefore
$$
 a\le (1-\beta)^2/2+h^2/2 .
$$
Indeed the loss vanishes if either upper size is $k+1$, and exceeds $1/2$ only if both lower sizes exceed two. Also
$$
 B\ge 1/k-\beta^2/(k(k+1))+(2h-h^2)/(k(k-1)).
$$


Put $b_0=1/k-t^2/(k(k+1))$. The first inequality gives $1/k\le1-\beta+h$. If $\beta>t$, then $h\le1-\beta$, so
$\beta^2-t^2\le h(\beta+t)\le h(2-h)$. For $\beta\le t$ there is no subtraction to pay. In either case
$$
 B-b_0\ge 2h/[k(k^2-1)] .
$$
As $b\ge B$, we obtain $h<1/(4k)$. Also $\beta>t/2$, since otherwise $B-b_0\ge3t^2/(4k(k+1))>\epsilon$. Consequently $p_k=1-h-\beta\ge1/k-2h>1/(2k)$ and $\beta\ge1/(2k)$. Theorem 2 contradicts $b=b_0+\epsilon$. Finally $1/(k+1)<b<1/k$ and $1-a>1/2$, so the [two independent shift tests](regions-audit.tex#L1255) with $k+1$ and two answers give the upper bound. $\square$

The earlier full tail test alone allows the disputed count here. Give the upper support size $k+1$ on a fraction just below $t$ and $k$ elsewhere, using all remaining letters at the lower endpoint. Both tail inequalities then have strict slack. For commuting contact the [fractional packing bound](face-capacity.tex#L85) also uses the tensor price and the common projection support. We do not add these costs on the same letters.

## 3. The strategic experiment and its quantifiers

For each of two players take a chain of four bodies as in Theorem 1, full-dimensional in rational coordinates. Put a rational separately affine report $F=(F_1,F_2)$ on their product. Quotient out equality of **both** reports against every opponent. A Nash profile in a color beats all unilateral deviations in that color. Each player here is a team choosing a point of its body. The two teams choose independently. This follows concretely by [realizing the chains](four-strategic.tex#L95) on separate question pairs and taking expectations of product terms. Letting the teams share a further state would change that identity.

A public family gives the convex hull of the entire report array at every pair of finite lists with a color at each position. A row strategy is reused across all columns and conversely. Convexification uses one random draw for the table. Without convexification the reduced game is fixed up to rational affine isomorphism by the [raw array theorem](colored-selection.tex#L129). Given a family, vary the reduced implementation through **all** finite dimensions. Record the two degrees of choosing any tensor and any commuting Nash profile. This set of ordered pairs is the spectrum. A fixed implementation gives one pair.

Use rational names of maximum error $2^{-n}$ at position $n$. For mass problems $A\le_M B$ means that one ordinary functional converts every solution name of $B$ to one of $A$. The meet is tagged choice, the join simultaneous solution. Write $\mathcal D_Z$ for degrees of nonempty Cantor classes effectively closed relative to $Z$, and $J=0'$. The oracle describing a class is not available for free to a reduction.

**Selection ranges.** The [fixed-price construction](unrestricted-selection.tex#L79) realizes all of $\mathcal D_\varnothing$ with computably compact bodies. The [zero-report construction](zero-selection.tex#L58) even fixes the sole Nash report. In the [colored theorem](colored-selection.tex#L98), one family realizes $\mathcal D_J^2$, in dimensions 15 and 11 with fixed utilities, endpoints and column chain, both reports zero and either component sufficient. Requiring computably compact middle bodies changes the square to $\mathcal D_\varnothing^2$. Requiring uniformly Hausdorff $A$-computable public sets for c.e. $A$ instead restricts each factor to degrees below the problem of producing $A$ together with a binary diagonally avoiding function relative to $A$.

For the upper bounds, one-sided body names give Hausdorff names in $J$ by grid tests. Regret is continuous and computable from these names. Its zero set gives a closed choice problem using a compact coding by fast names. For the sharper public bound take the smaller game below, recover its bodies in the public oracle via fixed outer probes, and use binary diagonal avoidance to choose a path through the resulting nonempty compact tree. For sufficiency the [two contact tests](colored-selection.tex#L518) select the requested problems in different colors. The common base gives the ceiling. The [deviation calculation](colored-selection.tex#L684) forces every equilibrium into the base or the selected faces, so the resulting tagged choice has exactly the requested degree. The array simulation uses [one shared draw](colored-selection.tex#L643) throughout. This use of enumeration programs differs from supplying arbitrary negative names. A [fixed public class admits a common oracle selector](unrestricted-selection.tex#L384), whereas [specified-report selection](target-selection.tex#L305) can have the strong Weihrauch degree of weak König's lemma.

**Fixed family.** Use [rational splitting](fixed-spectrum.tex#L97). Simultaneously realize a dense sequence of extreme public arrays by taking successive extreme completions and compactness. In a simulation of that grid every extreme prefix is deterministic. Normalize the remaining automorphism and probe by finitely many separating opposite entries. This fixes means and a common smaller game $G$ with section and projection in every implementation $H$. Lifted outer vertices are vertices by extremality and separation, giving rational sections, and probing by these vertices gives rational projections. Thus in split coordinates
$$
 U_H((x,s),(y,t))=F(x,y)+B(s,t)
$$
with bilinear residuals. For each finite pair of lists there must exist **one** law of $G$-actions with the given colors and means whose centered bilinear expectations give all residuals. Conversely these tests and the sections imply equality of public families by the two inclusions. Separation by rational prices suffices for each finite test. The [probe criterion](fixed-spectrum.tex#L279) quantifies over all levels. The section lifts equilibria and gives the greatest pair. The reverse inference fails in general. For example the [ordered family](fixed-spectrum.tex#L448) gives exactly $c\le_M t\le_M r$ with $t\in\mathcal D_J$, $c,r\in\mathcal D_\varnothing$ for fixed $r$.

**Decisions.** On promised nonempty $\Pi^0_1(J)$ indices membership is [uniformly $\Sigma^0_4$-complete](spectrum-decision.tex#L89), even for a suitable fixed family. Guess implementation programs and ordinary reductions in both directions. Compactness makes validity of a given reduction $\Pi^0_2(J)$. The [audit](verification.md#selection-and-the-index-boundaries) details the quantifier count and private-column lower bound. A fixed family has decidable membership precisely for the full square. The singleton zero spectrum has $\Sigma^0_3$-complete membership. Semialgebraic bodies over algebraic coefficients in a color of an implementation give a computable solution by real closed field transfer, and the [smaller-game argument](spectrum-decision.tex#L678) gives zero throughout that coordinate. A finite rational Bell table need not present its closed tensor body semialgebraically.

## 4. When an equilibrium projects to every block

Fix a color. A finite nonconstant degree projection forces a weighted deviation inequality on $G$. Indeed a computable solution of $G$ would collapse the projection. A law beating both players' best constant deviations strictly would give an infinite antichain by the [tensor](finite-rigidity.tex#L78) or [commuting](exposed-selection.tex#L71) extension. For commuting play the positive mass of the curved graph may be unknown, so the proof uses a **ratio** of the two readings. With strict gains excluded, separate the compact convex set of expected deviation-gain vectors (as functions of the fixed deviations in their finite-dimensional affine spans) from the open cone where both functions are strictly negative. The separator is a nonnegative combination of evaluations, by duality of the cone of nonnegative affine functions on a compact convex body. Barycenter the evaluations separately. After normalization, for some fixed $x_0,y_0$ and $\lambda\in[0,1]$,
$$
 D_G(x,y)=\lambda(F_1(x_0,y)-F_1(x,y))
      +(1-\lambda)(F_2(x,y_0)-F_2(x,y))\ge0.
$$
Simulation gives the same inequality $D_H\ge0$ with lifted deviations.

For the remainder of Sections 4–5 assume $0<\lambda<1$ and that **three zero corners of $D_G$ force the fourth**. This is exactly the disjoint matched-face condition of [exposed selection](exposed-selection.tex#L223). Nonempty zero neighborhoods on either side are equal or disjoint, and each is an exposed face, possibly the whole body. Denote the rectangles by $X_i\times Y_i$. Neither the certificate nor the rectangles need be computable.

At Nash both deviation gains vanish. Conversely a pair is Nash precisely when $D_H=0$ and the two fixed deviations are best replies, by positivity of both weights. At a solution write $e_i=U_i-F_i(x,y)$ where $(x,y)$ are its projected means. Both $e_i\ge0$ by the sections, and
$$
 D_G(x,y)=\lambda e_1+(1-\lambda)e_2 .
$$
Call a solution inactive if both vanish. Its means solve $G$. Every simulation of a solution lies almost surely on the zero relation. For an inactive solution the means are in a matched rectangle, so both sampled actions lie in these same two faces almost surely. Conversely such concentration implies inactivity. No strategy of an active solution has a positive section term in a convex decomposition. Indeed each summand has zero deficit against the given opponent. Simulate the entire list, replacing the section summand by its deterministic mean (all its reports are preserved). The opposite action is confined to a single face and hence all partner draws to its mate.

Amalgamate finitely many implementations by convexifying their padded bodies with the same mean coordinates and disjoint residual blocks. Add the bilinear residuals. This is the [finite amalgamation](spectrum-decision.tex#L713). The public laws are obtained by independent block simulations, using separate random choices of summand for each list position reused throughout its row or column. Off-block products factor, and the sections give the reverse inclusion. Projections retaining the means and one residual block are feasible because dropped terms become sections. Full spans and separation persist by testing first sections and then each block. Padded equilibria survive, since every deviation from another block earns what its section earns.

**Lemma 4 (simultaneous projection).** Every active solution is a padded solution of a single block. Every inactive solution projects to a solution of **every** block, even if several residuals are nonzero.

**Proof.** For the active assertion decompose both strategies into positive padded terms. Every pair has zero deficit. A cross-block pair has zero deficit already at the means. Once a mean is in a position face, exposedness confines its sampled action to that face and all its zero partners to the opposite face. Thus one cross edge propagates through the complete table and makes the solution inactive. Without such an edge the pair belongs to one block. This is the [matched-face argument](exposed-selection.tex#L293).

For inactivity the grand means belong to $X_i\times Y_i$. Every term mean belongs to the corresponding face by exposedness. On the positive terms of block $j$ paired with one another, the original deficit vanishes, since all terms have nonnegative deficit. On pairs where at least one term becomes a section under projection to $j$, the new deficit is zero by the matched means. Affinity now gives zero deficit on the projected pair. Against every pure block deviation the opponent's projection preserves the payoff exactly, since the discarded residuals never enter that deviation's report. Thus both fixed deviations remain best replies. The characterization above proves the claim. $\square$

In particular inactivity requires no decision procedure. If an open test assigns a nearby inactive solution to a block, the projection into that block is safe. Simply deleting residuals in a game without a matched relation can fail [even for two blocks](exposed-selection.tex#L813).

## 5. Finite matching at zero activity

Fix a realizable family with finite spectrum. Assume the hypotheses of Section 4 in each nonconstant middle color. Constant coordinates can be omitted. Write $K_H^i$ for the compact equilibrium set in color $i$ of implementation $H$, $S_H^i$ for its section solutions, and $T_i=\operatorname{deg}_{M} S_H^i$ for the greatest degree, using $\operatorname{deg}_{M}$ for ordinary Medvedev degree. Here and below identify the two copies of the section by their rational maps.

**Lemma 5 (localization).** At any profile $z$ in either equilibrium set the degrees of
$$
 S_H^i\ \cup\ (K_H^i\cap V)
$$
stabilize as the open neighborhood $V$ of $z$ shrinks. Use the untagged union. The resulting pair $g_H(z)$ occurs in the spectrum, with $T_i$ in an absent color. It is realized by simultaneous restrictions with all active solutions arbitrarily close to $z$.

**Proof.** On each side take a rational open box around the corresponding strategy. Replace the local body by the halfway sum of the body and its section. In each middle color take the convex hull of its own halfway sum and a patch. For tensor use the closure of the dense rational entries inside the box, and for commuting the old body intersected with its closure. Keep the outer bodies. Patches are nested and contain all old points in the open box. These operations preserve the presentations by dense enumeration and compact projection, including empty patches. Halfway bodies preserve full span, so the same coordinates remain reduced. Sections and inclusion preserve the public family.

In a treated color a new equilibrium is old. The fixed deviations tie, so any old improvement would improve halfway toward the corresponding fixed deviation. All retained old solutions survive. An active solution cannot use positive weight on a halfway body, by the section-term argument. It therefore lies in the closed product box. Every other solution projects to a smaller-game solution. If only one color is treated the other coordinate is constant regardless of its new profiles.

Along nested product boxes with closures in previous interiors shrinking to $z$, the solution sets in the treated colors decrease, hence degrees stabilize by finiteness. A coarser cut contains the section and all solutions in its open box. Conversely, for any open neighborhood $V$ inside that box, make a finer stable cut with closed product box inside $V$. From its solution wait for entry into $V$ or exit from the finer closed box. In the first case keep the point, in the second take the section of the means. Strict tests cover the domain and either output works on the overlap. This sandwiches the neighborhood problem between equal degrees. For an absent color take the closed box disjoint from its compact solution set. $\square$

**Theorem 5 (joint matching with segments).** Collect the distinct pairs $g_H(z)$ over all implementations and all their splittings through $G$, omitting the greatest pair. Call a pair free if it occurs somewhere off the section subspace. For each remaining pair list the profiles of $G$ at which it occurs on the section. The spectrum consists exactly of the coordinatewise ambient meets of subsets of these pairs for which the nonfree members have distinct representatives from their lists. The empty subset gives the greatest pair. One may truncate each list arbitrarily to the number of pairs if longer.

**Proof.** There are only finitely many distinct pairs by Lemma 5. For a fixed implementation cover the union of the two equilibrium sets by finitely many stable neighborhoods, avoiding the absent color at a center when necessary. In each color a solution can be routed to a neighborhood by strict membership, giving its tag and the same point. In reverse each tagged problem embeds in the old solutions. Dropping repeated pairs and the greatest pair gives the asserted meet. Distinct nonfree pairs used different section profiles.

Conversely choose witnesses for the selected pairs, using off-section witnesses for the free ones. In the common padded space their centers are distinct by matching and by the disjoint private blocks. Choose disjoint rational open boxes about them, each containing a smaller closed rational box about its center. Make the cuts in Lemma 5 small enough that in either treated color all active solutions of a cut pad inside its smaller box. Amalgamate these cuts. A tagged solution pads to a solution. For the reverse, wait for entry in any larger box or exit from the union of the smaller closed boxes. In a larger box give that tag and project to its block. By Lemma 4 this works on every inactive solution, and an active solution in this box can only come from that block. Outside the smaller boxes any projection works. The reductions require only finitely many rational constants. This realizes both meets at once. Truncation preserves Hall's inequalities since any subcollection involving a truncated list already has enough choices. $\square$

**Corollary 5.1.** For one such color collect its proper local labels $p<T$ in a poset ordered by Medvedev reducibility. The projection consists exactly of the upper sets in reverse inclusion whose minimal nonfree labels (minimal in the whole upper set) admit a matching. If every proper label occurs off section, the projection is distributive, with ambient meets.

Indeed for $d\le T$, $d\le g_H(z)$ in this color means one program solves $d$ on a relative neighborhood of $z$ in the solution set. In reverse use the program inside a small open box and the section reduction outside a still smaller closed box in the stabilized problem. If a finite tagged choice of such $d$ is below the label, run its reduction on a strict-slack name of $z$. The finite prefix deciding the tag works prepended to every sufficiently nearby solution name after deleting its corresponding prefix. Thus one factor is below the label. Consequently $d\mapsto\{p:d\le p\}$ sends the meets in the one-color construction to unions of principal upper sets and reflects order by the finite decomposition. Keep just the minimal generators. This proves the claim using Theorem 5 in one color, with other colors adjusted for nesting as in Lemma 5. If inactive solutions are relatively open, every proper label is active somewhere, since a neighborhood of inactive solutions computes the section by projection. This recovers the [earlier marginal theorem](exposed-selection.tex#L337).

**The exact projection identity without matched faces.** Retain only the interior certificate. Write $z_j$ for projection of an amalgam equilibrium $z$ to block $j$. Decompose both strategies into padded terms indexed by their blocks. Let $d_j$ be the weighted sum of $D_G$ of the term means over pairs both from block $j$, with product weights from the two decompositions. All $d_j$ are nonnegative. Off-block means have zero deficit. Within each block the original deficit is zero termwise. It follows that
$$
 D_G(mz)=\sum_j d_j,\qquad D_j(z_j)=\sum_{k\ne j}d_k .
$$
Here $m$ takes both means. In particular each $d_j$ equals the weighted residual $\lambda B^j_1(s_j,t_j)+(1-\lambda) B^j_2(s_j,t_j)$ by subtracting the two identities for that projection. Since both fixed deviations stay best in every projection, **projection to $j$ succeeds exactly when every other charge is zero**. More generally a subamalgam succeeds precisely when it contains every positively charged block, by the identical expansion. This proves the inactive half of Lemma 4 even for overlapping zero faces. It identifies the unique smallest set of blocks to retain if the empty set denotes the section. Neither finding that set effectively nor extracting an individual active tag follows from the identity. The two-block example cited above has two positive charges.

**Theorem 5.2 (sharp number of necessary blocks).** With an interior certificate let $R$ be the rank of $D_G$ as a matrix in affine coordinates with a constant coordinate adjoined on each side. In every finite amalgamation each equilibrium projects to an equilibrium in a subamalgam on at most $R$ blocks. The projection keeps all means and exactly the residuals in the chosen subset. The bound is independent of the sizes and number of the implementations.

For each positive $d_j$ select a positive term pair within $j$ with strictly positive mean deficit. Between distinct selected pairs the crossed mean deficits are zero, since crossed residuals vanish. Evaluating $D_G$ on these two lists gives a positive diagonal matrix. Its rank is at most $R$ by the affine factorization. Now use the preceding projection identity. In particular, given the equilibrium, choosing a working subset of size at most $R$ reduces to closed choice on the finite list of candidate subsets. Enumerate as forbidden any subset omitting a block with strictly positive residual for either player. Nonnegativity follows from feasible deletion of one's own residual, so this requires no oracle for the certificate. The rank bound can be supplied as a finite constant.

For sharpness take both bodies in every color to be $\operatorname{conv}(0,e_1,\ldots,e_R)$ and both payoffs $-x\cdot y$. The deviations zero give deficit $x\cdot y$. This reference is a smallest game. In the simultaneous simulation of the full vertex table through a smaller game and back, the diagonal values $-1$ force matched unit vertices, the off-diagonal zeros force distinct vertices, and the safe entries against these force the origins. Thus the embedded smaller bodies contain every vertex. For block $j$ add one action on each side, with mean $e_j/2$ and residual coordinate one, adjoining it by convex hull to the sections. Add $st/4$ to each payoff. One common fair bit assigns the two extra actions opposite choices from $0,e_j$, keeping sections fixed. This simulates all arrays, and probing sections then the extra action proves reduction. Mix the extra actions uniformly on each side of the amalgam. All entries pay zero, the global maximum, but each $d_j=1/(4R^2)>0$. Every block is necessary. This generalizes the two-block failure to exact projection cost at every positive rank, without claiming a nontrivial selection degree for these rational examples.

## 6. One dominant player and the cost of projection

Fix a color of the smaller game $G$. Suppose the row has a weakly dominant action and every row that is best against even one column is weakly dominant. This is precisely the three-corner condition for the row-only certificate. Indeed the fixed dominant row has all columns as neighbors. Write $X_*$ for the nonempty exposed face of dominant rows, $Y$ for the column body, and
$$
                 h(x)=\max_{y\in Y}F_2(x,y),\qquad x\in X_* .
$$
For a given equilibrium in a finite amalgamation, its **projection cost** is the fewest residual blocks that can be retained while keeping both means and all retained coordinates and still having an equilibrium in the corresponding subamalgam. Cost zero means the means solve $G$. This is about a specified profile. The sections always provide some equilibria at no cost.

**Theorem 6 (endpoint dichotomy).** The following are equivalent.

1. Projection cost is bounded uniformly over all finite amalgamations through $G$ and all their equilibria in this color.
2. $h$ is affine on $X_*$.
3. One column $y_*$ is best against every row in $X_*$.

In the bounded case the rank of $D_*(x,y)=F_2(x,y_*)-F_2(x,y)$ on the affine spans of $X_*,Y$, with constants adjoined, suffices. In the unbounded case for every $n\ge1$ there is a profile requiring all $n$ blocks, using $n$ copies of a single fixed implementation. The assertions hold with the players reversed as well.

**Proof.** A common optimizer gives affinity. Conversely choose a best column at a relative interior point. The nonnegative affine gap on the face vanishes there and hence everywhere.

In any implementation $H$ through $G$, a row best against one column must have mean in $X_*$. Indeed a simulation against that column has zero expected loss to the fixed dominant row, hence almost surely zero loss, placing every sampled row in $X_*$ up to a null set. Conversely a row with mean there samples only dominant rows against every column by exposedness. Thus it always ties the best row. Restricting to this face of the row body, every column payoff is bounded above by $F_2(x,y_*)$ when (3) holds, by simulation. The section of $y_*$ attains it. Nash is now exactly membership in the row face and zero column loss.

Decompose an equilibrium into padded terms. Every row term is in this face. All term pairs have zero column loss, and off-block pairs have zero $D_*$ at their means. Exactly as in Section 5, a projection succeeds if and only if every dropped block has zero mean charge, now computed with $D_*$. The same diagonal submatrix gives the rank bound. This proves (3) implies (1).

Suppose $h$ is nonaffine. Take a segment in $X_*$ on which this occurs. At some interior point $x$ there is no affine neighborhood on the segment, since local affinity everywhere inside would give affinity by connectedness and continuity. Choose $v$ along it with $x\pm v$ interior to the segment and $v\ne0$. Convexity and the equality case of the midpoint inequality give
$$
            H_n=\tfrac12\big(h(x+v/n)+h(x-v/n)\big)>h(x)
$$
for every $n$. Now fix $n$. Move $x$ slightly along the segment, keeping the notation and the strict inequality by continuity, so that the restriction of $h$ is differentiable at $x$. This is possible since a convex function of one real variable has at most countably many interior points with distinct one-sided derivatives. Choose best columns $y_+,y_-$ at $x+v/n,x-v/n$ respectively.

Use the product of two copies of each body in every color with reports the average of corresponding entries. One fair index on the whole array gives the forward simulation and the diagonal gives the reverse. This is a legal implementation after reduction. Indeed in mean and half-difference coordinates the added report is the bilinear part on the two half-differences. Quotient their common invisible directions by rational linear algebra, preserving all payoffs and means. All presentations follow from products and rational linear images. The chosen strategies need no effective names.

In $n$ disjoint copies of this implementation put equal mass on the padded row $(x+v,x-v)$ in each, and likewise on the column $(y_+,y_-)$ in each. The grand row mean is dominant. Against it with its residuals, a pure padded column $(u_+,u_-)$ of any one block earns
$$
       \tfrac12\big(F_2(x+v/n,u_+)+F_2(x-v/n,u_-)\big).
$$
Indeed the within-block correction is diluted by $1/n$. Its maximum is $H_n$, so the profile is Nash. With $k$ blocks retained the column earns
$$
       (k/n)H_n+(1-k/n)F_2(x,(y_++y_-)/2).
$$
For $0<k<n$ it can still earn $H_n$ in any retained block. For $k=0$ the mean payoff is strictly below $h(x)$. Otherwise both chosen columns optimize at $x$. Their affine functions along the segment then have the same slope by differentiability there. This gives $H_n=h(x)$, a contradiction. Hence even the empty projection fails. This proves the dichotomy. $\square$

Already $X=Y=[-1,1]$, $F=(0,xy)$ has the unbounded behavior. Here $x=1/(4n)$ and $v=1/2$ work. The two endpoint rows and columns are forced by simultaneous attainment of the four signed corner reports, so the reference game is smallest. Its computable solution lifts everywhere. Thus unbounded projection cost can occur even in a singleton spectrum.

**Corollary 6.1.** In Theorem 5 either nonconstant color can instead satisfy the endpoint hypotheses above with affine $h$ and the three-corner condition for $D_*$ on $X_*\times Y$.

**Proof.** In this color the dominant row face in every implementation is exactly the preimage of $X_*$, and on it the fixed column deviation always attains the maximum. Activity can therefore be defined by positive column residual alone. All the termwise arguments of Lemma 4 apply on the restricted face with $D_*$. In particular a section term on either side imposes a single matched rectangle in a simultaneous simulation, excluding activity. The cuts of Lemma 5 are made on the original bodies without having to present the face. Every new equilibrium row lies over $X_*$ by the unchanged dominant section deviation. Its column can still play the section of $y_*$, so the pair was already Nash. Conversely retained old solutions survive. This proves exactly the projection and localization assertions used for matching. $\square$

The unbounded direction concerns projection of profiles. It supplies no separation of Medvedev degrees.

## 7. What the order conclusions require

Every finite spectrum has a least pair by amalgamation, and every spectrum allows [resetting the tensor degree to its greatest value](finite-rigidity.tex#L464) at fixed commuting game. These are weaker statements than closure under tagged choice. With finite profile sets in every implementation in both colors, [finite rigidity](finite-rigidity.tex#L323) gives distributivity and ambient meets and joins. Doubling forces extremality, restrictions isolate profiles, and finitely many distinct weights with the same product degree recover the two reports by rational inversion. For finite report sets alone, the [weighted-product argument](rational-lotteries.tex#L560) gives joins and an internal lattice. Inverting sums of reports from different underlying profiles would be invalid. [Local selection](local-selection.tex#L578) forces principal cross-color implications under the finite-profile hypothesis and rules out a nonlottery order below fifteen elements. [Rational lotteries](rational-lotteries.tex#L343) realize all nonempty upper sets of a finite join semilattice ordered by reverse inclusion as a tensor projection.

With distributive marginal lattices and coordinatewise internal meet closure, write the dual spectrum as pairs of upper sets ordered by inclusion. Unions and the reset $(\varnothing,V)$ are available. For each tensor label $p$ intersect the commuting sets accompanying any tensor set containing $p$, obtaining $F(p)$. Occurrence of every $(\uparrow p,F(p))$ implies intersection closure by taking unions and resets. Conversely modularity applied to an attained $Y=(\uparrow p,V)$, $X$ containing $p$ and $Z=(\varnothing,V)$ gives $Y=(X\wedge Y)\vee Z$. The internal meet retains $p$. Iterate to attain the minimum. At first failure $B=X\wedge Y$, $B\vee Z$, $Y$, $X$, $X\vee Z$ give the [pentagon](exposed-selection.tex#L761). This order test does not realize a pentagon by a game.

The concurrent [point isolation result](exposed-selection.tex#L844) keeps commuting play fixed and realizes $T\wedge[z]$ for any limit-computable tensor solution $z$ under the interior matched-face hypotheses. A convergent computable sequence of interior approximants leaves only its limit available for activity. At two distinct product weights isolate the images of the **same** tuple before invoking finiteness. This restores minimum obligations for individual labels under the [one-sided lifting hypotheses](exposed-selection.tex#L680). A dense set of such points alone supplies no common reduction.

The unrestricted finite classification still requires control of overlapping faces, the remaining endpoint certificates and which incidence data can occur. Even for matched faces, collisions at shared centers cannot be discarded by taking a limit of tags. For infinite spectra [ambient meets](missing-meet.tex#L75), [maximal common lower bounds](internal-meet.tex#L418) and even [minimal elements](no-least.tex#L78) can fail. For alphabets the new obstruction leaves the general unequal-inner-body minimum open. These statements concern the private series through the audit at `f3dccd68a`. The [source genealogy](README.md#does-the-fixed-noncomputable-game-work-and-what-came-first) credits the earlier scalar and joint-maxima results. The threshold parallel-repetition input concerns [empirical probabilities](README.md#which-payoff-vectors-can-look-typical-under-joint-play), a different assertion from one-round image prescription.
