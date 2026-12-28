# One ambient game for a finite spectrum

Jason Gray and Nick Etz · Eidetic Arithmetic · With assistance from OpenAI Codex and independent checks by GPT-6.2 Sol

## A finite system of nested choices

Use the [array and splitting conventions](common-realization.md#3-the-strategic-experiment-and-its-quantifiers). Fix a realizable public family with finite joint spectrum $\Sigma$. Allow arbitrary Nash segments, overlapping zero faces and endpoint certificates.

**Theorem 1.** Choose one reduced implementation $H_j$ of each pair, indexed by $j\in J$. There is one dimension on each side, one rational report, one pair of local bodies and one pair of outer bodies in which the entire spectrum occurs. For masks $I\subseteq L\subseteq J$ vary just the middle bodies. In each middle color take the convex hull of its section, the fixed local polytope and the indicated padded bodies, using $I$ for tensor and $L$ for commuting. Then
$$
             \Sigma=\{(t(I),c(L)): I\subseteq L\subseteq J\},
$$
where $t,c$ are order reversing and the common singleton masks give the prescribed pairs. Each marginal value equals the degree of the ordinary amalgamation on just the indicated blocks, the empty set denoting the smaller game. The dimension on each side is
$$
                 \dim G+\sum_{j\in J}(\dim H_j-\dim G).
$$

This bound uses witnesses. It gives neither an effective dimension estimate from a public index nor a classification of the possible order tables. The difficulty is retaining full dimension in all colors when a block is absent. We first show that every nonconstant finite projection admits a certificate **strict somewhere**.

## When one player is indifferent

Work in one middle color of $G$, with bodies $X,Y$. Suppose $F_1$ is independent of the row, and put $h(x)=\max_{y\in Y}F_2(x,y)$.

**Theorem 2.** If $G$ has no computable equilibrium in this color and $h$ is nonaffine, the degree projection contains an infinite antichain. This holds separately for tensor and commuting play.

**Proof.** Choose two rational interior rows witnessing strict midpoint convexity of $h$, and rational interior columns sufficiently close to their respective maximizers. Continuity and nonaffinity give strictness somewhere, and the strict inequality survives the approximations. Let $(P,Q)$ take the two pairs with equal probabilities, with means $p,q$. Write
$$
 c=\mathbb E F_2(P,Q)-F_2(p,q)>0.
$$
Fix rational $0<t_0<1$ with $F_2(p,q)+ct_0>h(p)$.

Use the two independent draws of the [strict-gain construction](exposed-selection.tex#L127). At $(x,s,a),(y,t,b)$ keep the first report unchanged and add $c(st+ab)$ to the second. Simulate by
$$
 x+s(P-p)+a(P'-p),\qquad y+t(Q-q)+b(Q'-q)
$$
using the same draws on the whole table. Separate affinity and independence give exactly the new reports. Keep zero lifts in all colors. In the chosen color add the row $(p,1,0)$ and the column graph
$$
             (q,t,\eta t^2),\qquad t_0\le t\le r<1.
$$
Take rational $\eta>0$, at most one, sufficiently small that the whole rectangle $t_0\le t\le1$, $0\le b\le\eta$ at $q$ samples into $Y$. This uses the uniform interior slack of the finitely many segments from $q$ to the values of $Q$. In strictly larger colors add the row and this whole rectangle. Take convex hulls throughout.

Include in all colors small full-dimensional rational local boxes with $0<a<s$, $0<b<t$. Choose old coordinates well inside the local interiors, and residuals sufficiently small for all samples to stay local. On the column box ensure $(y-\epsilon q)/(1-\epsilon)$ is local for one rational $0<\epsilon<1$, and $2t<\epsilon t_0$. These choices are independent of $r$. The boxes give full span. The opposite section probes separate means and the two residual probes give reduction. Simulation and zero lifts give both public inclusions. For tensor take a left c.e. $r>t_0$ and enumerate rational graph entries from below. For commuting take a right c.e. $r>t_0$ and use effective closedness and compact projection. All other colors are fixed.

Every row is a best reply. Against a row with $s>0$ each column box point earns residual less than $c\epsilon s t_0$, beaten at the same mean by mixing the graph endpoint with weight $\epsilon$ and the indicated section. On the graph the residual strictly increases with $t$ since $a\ge0$. Thus if $st>0$ at equilibrium the actual column satisfies
$$
                         b/t=\eta r .
$$
The endpoint can mix with sections, so $t$ alone would fail. If $st=0$ both products vanish and the means solve $G$ by section deviations. Conversely the added row against the graph endpoint is Nash by the strict bound at $t_0$ and the comparisons just proved.

Apply the [splitting lemma](exposed-selection.tex#L87) to the nonempty $\Pi^0_1(0')$ coding of old solutions. Its pairwise incomparable c.e. sets $Z_i$ compute no old solution. A positive rational affine rescaling of $\sum_{n\in Z_i}2\cdot3^{-n-1}$ into a closed subinterval of $(t_0,1)$ gives the left c.e. parameters. Reflect this interval for the right c.e. version. These Cantor codes have degree $Z_i$. From $Z_i$ obtain the distinguished solution. A reduction to a different problem $j$ would compute either an old solution or $Z_j$ from $Z_i$, both impossible. This is a pointwise contradiction and uses no uniform zero test. $\square$

The indifferent player cannot be forced to stay out of a box. Monotonicity of both graph coordinates keeps the maximizer fixed against *every* positive signal. See the [rational replay](one_sided_check.py).

## Strictness somewhere

**Lemma.** In a nonconstant finite projection there are fixed deviations and a weight $\lambda\in[0,1]$ for which the [weighted deficit](common-realization.md#4-when-an-equilibrium-projects-to-every-block) on $G$ is nonnegative everywhere and not identically zero.

The smaller game has no computable solution, since it lifts everywhere. Take the existing certificate by the strict alternatives and separation. If its deficit is identically zero with interior weight, then at every equilibrium of every implementation the weighted sum of the two nonnegative residual payoffs is zero. Both vanish and the projected means solve $G$. Section and projection would make the degree constant. With weight one, identity means row indifference everywhere. By Theorem 2 the function $h$ must be affine. A maximizing column at a relative interior row maximizes at every row, since its nonnegative affine gap vanishes there. This gives a column certificate, which one may mix equally with the indifferent row's. If its deficit too were identically zero, every pair in $G$ would solve the game. Rational local pairs exist. Reverse the players for weight zero. $\square$

## Proof of Theorem 1

Use the [ordinary amalgamation](spectrum-decision.tex#L713) through a single $G$, with all blocks at the outer level. On each side choose for each block a small full-dimensional rational box in **that block's own coordinates** strictly inside its local body and hence inside both middle interiors. Pad each separately and convexify with the local section. This is the common local polytope. In the middle colors take the hulls in the statement. Nesting, full span, both presentations and reduction follow as for finite amalgamation. Each body lies between its section and the full amalgamation, so both array inclusions persist.

In a nonconstant color take the lemma's certificate. Its lifted deficit on any block is nonnegative by simulation, and strictly positive on every pair of interior points. Indeed an interior zero would give a nonnegative affine function vanishing at an interior point, first in one variable and then in the other, forcing the function to vanish everywhere including on the section. At equilibrium the weighted deficit is zero, including at an endpoint weight. Decompose both strategies into the hull generators. Every positive term pair has zero deficit. Thus no omitted block has positive box mass on **both** sides. Its bilinear residual contribution vanishes in both reports.

Delete the omitted residuals. This rational map is feasible by replacing discarded terms by their section means. Payoffs are unchanged and every deviation in a retained block or the section has its old payoff. Thus the image solves the indicated subamalgamation. Conversely a padded solution of that subamalgamation survives since deviations in omitted boxes see only means. In a constant color equality of degrees holds by definition, since ordinary amalgamation with the same mask in both colors is another realization. Finally padding from a smaller mask to a larger one preserves equilibria by the same deviation argument. This proves antitonicity and the theorem. $\square$

## An exact bound on changes of a tentative choice

In a nonconstant color with an interior certificate of affine deficit rank $R$, let $d(I)$ denote the corresponding degree in Theorem 1. For any mask $I$, the **Muchnik** degree of $d(I)$ is the tagged choice over $d(B)$ for $B\subseteq I$, $|B|\le R$. This uses Muchnik reducibility in the sense of [pointwise solution](exposed-selection.tex#L640).

In fact from a solution on $I$ one may start with the empty tag and change the proposed tag at most $R$ times. First delete omitted residuals as above. Adjoin each block as soon as either of its residual payoffs is observed strictly positive. With each tag output the projection to that tag, restarting the name at each update. The [exact charge identity and diagonal rank argument](common-realization.md#5-finite-matching-at-zero-activity) show that the last tag is a valid projection, with at most $R$ additions. The tests use the reports alone. In reverse every tagged answer pads uniformly. For a single input the last finite tag can be hard-coded, proving the Muchnik assertion. One cannot infer an ordinary Medvedev reduction from this restart argument.

The bound on additions is sharp for an enumeration starting empty and required to adjoin one block at a time while finding the smallest successful projection, by the rank examples in the same proof. It is not a lower bound on all algorithms solving the tagged problem.

## Convex cuts with overlapping zero sets

Here is a different finite description that works without the three-corner hypothesis. It bounds how many equilibrium profiles are needed to retain a given pair under shrinking restrictions. The tests refer to local programs on the **original** compact solution sets. They do not require deciding membership in a zero face.

Fix one implementation $H$ and a splitting through $G$. Write $X_{ri}$ for its body in color $r=T,C$ on side $i=1,2$, $S_{ri}$ for the whole corresponding section body, and $K_r$ for the compact equilibrium set. In each nonconstant color choose a deficit certificate as above. Allow restrictions on the sides with strictly positive weight only. In a constant color allow no restrictions. The two colors can use different weights.

Call a collection of compact convex sets $R_{ri}$ admissible when
$$
 S_{ri}\subseteq R_{ri}\subseteq X_{ri},\qquad R_{Ti}\subseteq R_{Ci},
 \qquad R_{ri}=X_{ri}\ \text{on unrestricted sides}.
$$
Write $R_r=R_{r1}\times R_{r2}$. No computability is assumed of these sets. For each candidate degree $d$ in the corresponding finite projection, choose a representative mass problem. Let $B_{rd}$ consist of points of $K_r$ at which **no** single program solves $d$ from all names of all solutions in some relative neighborhood. More explicitly, omit a point from $B_{rd}$ if there exist both such a neighborhood and such a program. This is a compact bad set and is independent of the representative.

**Theorem 3.** For every admissible collection the degrees of $K_r\cap V_r$ stabilize as open neighborhoods $V_r$ of $R_r$ shrink. The resulting pair $g(R)$ is in $\Sigma$, and
$$
           d\le_M g_r(R)\quad\Longleftrightarrow\quad
                  B_{rd}\cap R_r=\varnothing.                     \tag{3}
$$
The same result holds using relative neighborhoods of $K_r\cap R_r$ in $K_r$. All solution problems here are untagged.

**Proof.** At each stage choose closed bounded rational polytopes containing the allowed sets strictly in their interiors and approaching them from outside on restricted sides. Use successively smaller neighborhoods with closures inside previous interiors. Such polytopes exist by taking the convex hull of finitely many small rational closed boxes covering a compact convex set by their interiors. On each side choose the commuting polytope first if needed, then the tensor polytope inside its interior if both are needed. If tensor is unrestricted its whole body is already inside any required commuting polytope.

Intersect the old middle bodies with the indicated polytopes. The tensor cut is the closure of enumerated entries in the open polytope. Indeed every boundary point can first be moved toward a section point, then approximated from the enumeration. Commuting intersection preserves effective closedness. For the common local body take the Minkowski combination of the old local body with small positive rational weight and its local section with complementary weight. This fits all the cuts by compactness and strict containment of the sections. It is a full-dimensional rational polytope. Keep the outer bodies. Nesting and reduction persist. Inclusion in the old game and retention of all sections prove equality of public families.

In each changed color a new solution is old. The fixed deviations are available and their weighted deficit is nonnegative, so each positively weighted deviation ties. Any old improving deviation on a cut side still improves when given a sufficiently small positive weight in a mixture with that fixed deviation. The mixture is available by strict containment. Uncut deviations are unchanged. Conversely every retained old solution survives. Hence the two solution sets are exactly the intersections of $K_r$ with the successive product cuts.

These compact intersections decrease to $K_r\cap R_r$, which each contains in its relative interior in $K_r$. By finiteness their degrees stabilize simultaneously. Compactness puts all sufficiently late intersections in any given relative neighborhood of that limit. Sandwiching by inclusions gives both stabilization statements. In particular the stable pair is attained at a finite stage with ordinary legal presentations, without access to a name of $R$.

A reduction on a stable cut works relatively locally at every point of the limit. Conversely if each such point has a local program, take a finite cover of the limit by rational open boxes with valid programs. Some stable cut lies in their union. Wait for strict membership in any box, then run its program. On overlaps every indicated program works. This proves (3). $\square$

### A finite witness for the degree and a dimension bound for failure

Let $F_T\subseteq K_T,F_C\subseteq K_C$ be compact sets of centers, possibly empty. Generate the smallest admissible collection $R(F)$ containing their coordinates in the respective colors. On restricted sides take convex hulls of the section and the projected centers, including also the tensor set when forming the commuting hull. Denote $g(R(F))$ by $g(F)$ and put
$$
                     b=\max_r\sum_{i=1}^2(\dim X_{ri}+1).
$$
Count centers with their colors.

**Theorem 4.** There are two different bounds.

1. For each candidate lower bound $d$ in a projection, $d\le_M g_r(F)$ holds if and only if it holds on every subfamily of at most $b$ centers, including the empty one.
2. Every admissible $R$ has the same pair as a collection generated by at most $|\Sigma|-1$ centers taken from the respective $K_r\cap R_r$. In particular every implementation of a finite spectrum retains its own pair under arbitrarily tight legal cuts around that many profiles and the mandatory bodies. If the centers must instead come from a prescribed generating family $F$, at most $b(|\Sigma|-1)$ suffice for its pair.

**Proof.** Enlarging the sets makes the pair weakly smaller by inclusion. If the bound fails, take a point of $B_{rd}\cap R_r(F)$. Express each of its two coordinates by Carathéodory using at most $\dim X_{ri}+1$ generators. A restricted commuting hull can be flattened first, using the whole tensor body as mandatory when tensor is unrestricted, otherwise using its section and the original tensor centers. Mandatory generators need no centers. Keeping just the indicated centers therefore preserves the failure by (3).

For the second assertion, for each $e\in\Sigma$ with $e\not\le g(R)$ choose one failing coordinate $r$ and one point in $B_{r,e_r}\cap R_r$. Use the point itself as a center of that color. The generated collection is contained in $R$, and its pair is therefore at least $g(R)$. It cannot equal any of the excluded pairs by (3). This forces equality. For prescribed generators use the first assertion for each exclusion. $\square$

Equivalently, in the product order on the finite spectrum, the label of a generated collection is the greatest lower bound of its labels on subfamilies of size at most $b$. This follows by testing the two coordinates of each candidate pair separately. No assertion of closure under arbitrary ambient Medvedev meets is needed. The bounds do not enumerate the possible local bad sets across games.

### Why a neighborhood of the whole hull occurs

For a simple illustration with both actions in $[0,1]$ and both reports $-xy$, add the lifted row $(1/2,1)$ and column $(1/2,1)$ to the zero sections by convex hull in all colors. Use residual $st/4$ in both reports. One fair sign shared throughout the table samples $x\pm s/2$ and $y\mp t/2$, giving exactly these reports. All payoffs are nonpositive. For every $0<w\le1$ the pair $((w/2,w),(1/2,1))$ earns zero and is Nash, with positive residual. Its hull with the sections also contains the solution at $w/2$. Thus even arbitrarily tight convex neighborhoods of the section and this pair need not localize positive residuals to the original point. This example has computable solutions and illustrates the geometric issue alone.
