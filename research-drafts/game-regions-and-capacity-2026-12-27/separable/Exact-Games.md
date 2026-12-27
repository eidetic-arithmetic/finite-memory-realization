# Exact winning probabilities with independent uniform questions

**Eidetic Arithmetic research programme — Jason Gray and Nick Etz.**

## Classification

**Theorem.** For finite two-player games with a deterministic
predicate and independent uniform questions, the possible pairs
of tensor and commuting values are exactly
\[
 (0,0)\quad\text{and}\quad
 (u,v),\qquad 0<u\le v\le1,\quad
 u\text{ left c.e.},\quad v\text{ right c.e.}
\]
Here a left or right computably enumerable real is a limit of a
computable rational sequence increasing or decreasing respectively.
The numbers in the display are the winning probabilities themselves.

For positive $u$ the two question sets can coincide, the predicate
can be symmetric and synchronous, and the two optima can be
approached by synchronous strategies in the respective models.
The optimization allows arbitrary states and measurements.
For $u=v$ one-bit answers suffice. On every range $u\ge\epsilon>0$
a single finite bound on the answer alphabet suffices for all
pairs, depending only on $\epsilon$.

The one-sided restrictions follow from the
[finite dimension and moment bounds](two-values.tex#L614).
If any answer pair wins on a supported question pair, a constant
strategy has positive success. This accounts for the exceptional
zero. The all-reject predicate realizes it. For $(1,1)$ use
agreement. We prove sufficiency for the other pairs.

Two steps are needed beyond the [rational Bell classification](../arithmetic/left-values.tex#L1306).
First we keep a polynomial lower bound on the coefficient left
after the conversion to probabilities, while allowing a long
binary literal in the test. Then we calibrate the rational part
of each answer independently. For the upper endpoint $v=1$,
a choice between two games must withstand question-dependent
decisions to switch.

## A game with a protected fallback

All the games below use independent uniform questions on the
same finite set for both players. We can give each player extra
independent local questions without affecting a value if the
verifier ignores those coordinates. Average the measurement
over the unused questions.

There are symmetric synchronous games $G$ with a perfect
synchronous commuting strategy and tensor value as small as
desired. Start with the fixed separating three-colouring
instance [here](two-values.tex#L154), testing equal answers
on equal questions, different answers on edges and accepting
elsewhere. A perfect trace gives perfect commuting play.
The tensor value is strictly below one by
[the unrestricted-to-tracial rounding](../arithmetic/sorting.tex#L862).
Indeed a sequence approaching one would have vanishing
disagreements and forbidden losses on the finite question set,
and hence tracial matrix colourings with error tending to zero.
Take sufficiently many independent repetitions, requiring all
wins. The [free-game threshold bound](../clocks/interference.tex#L173)
applies to arbitrary joint strategies. Independent tensoring
preserves perfect synchronous commuting play.

**Partial play lemma.** In any finite tensor strategy for a free
game $G$ of tensor value $q$, allow either player to abstain.
Let $\alpha,\beta$ be the respective probabilities of participating
and $S$ the probability that both participate and win. For any
$K\ge1$,
\[
             S\le (\alpha+\beta)(1/K+2Kq).                    \tag{1}
\]
Write $a_x,b_y$ for the individual participation probabilities
on questions $x,y$. If either mean is zero the result holds.
On rows with $a_x>K\alpha$ the total success contribution is
at most $\beta/K$, since a cell contributes at most $b_y$ and
the questions are independent. Similarly the columns with
$b_y>K\beta$ contribute at most $\alpha/K$. On remaining cells
the probability $h_{xy}$ of any participation is at most
$2K(\alpha+\beta)$.

Play independent copies of this strategy on the **same** questions,
using the first participating output locally and arbitrary defaults
at a finite cutoff. On each cell the first trial with any
participation can already be a joint win. If $S_{xy}$ is the
original joint success on that cell, the contribution in the
limit from this event is $S_{xy}/h_{xy}$, interpreted as zero
for $h_{xy}=0$. Every cutoff is a legal finite strategy, so
the mean of these ratios is at most $q$. Multiplication by
the bound on $h_{xy}$ on the remaining cells proves (1).

**Fallback lemma.** Suppose a game $H$ has an answer-independent
set of always-winning cells of conditional density at least
$r>0$ in every row and every column. There is a game with
values
\[
                              (q(H),1).
\]
Take $G$ as above with $1/K+2Kq(G)<r/2$, first choosing $K$.
Ask both games with independent question pairs. An answer
chooses one game and gives its answer. Reject different tags,
and on equal tags use the chosen predicate.

In a tensor strategy let $\alpha,\beta$ count the two probabilities
of choosing $G$. On averaging out the $H$ questions, (1) bounds
the contribution from $G$ by $r(\alpha+\beta)/2$. Complete all
choices of $G$ to arbitrary answers in $H$, retaining the other
outputs. This gives a valid strategy for $H$ after averaging out
the $G$ questions. Its gain over the original $H$ contribution
is at least $r\max(\alpha,\beta)$. Indeed among Alice's switches
the always-winning cells occur with probability at least $r$
by independence and no signalling, and similarly for Bob.
Thus the total is at most $q(H)$. Always choosing $H$ proves
the tensor lower bound, and always choosing $G$ gives perfect
commuting play. Synchronous lower witnesses are preserved.
The size of $G$ depends only on a lower bound for $r$.

In particular, for any rational $0<r<1$ we have a game with
pair $(r,1)$. For $H$ use the answer-independent event that
the difference of two uniform cyclic labels lies in a symmetric
set of density $r$ containing zero. A sufficiently large even
multiple of the denominator permits taking zero, the half-turn
and an appropriate number of opposite pairs.

## Polynomial cost of a supplied literal

The following quantitative observation about
[the prefix construction](../arithmetic/left-values.tex#L1306)
keeps the calibration from depending circularly on a small
scale factor.

Suppose we have **fixed** disjoint c.e. sets on pairs $(z,w)$
of binary strings. Consider any literal $z$ of length $h$
for which the two tests on $w$ are respectively
\[
            0.w<x_z,\qquad 0.w>y_z,\qquad 0<x_z\le y_z<1 .
\]
No uniform test for the validity of $z$ is assumed. There are
symmetric synchronous binary games $G_z$ under independent
uniform questions, with synchronous lower witnesses, having
pairs
\[
      (p_z+\Delta_z x_z,\ p_z+\Delta_z y_z),\qquad
     p_z,\Delta_z\in\mathbb Q,\qquad \Delta_z\ge1/\mathrm{poly}(h+1).
                                                                  \tag{2}
\]
We need only existence, uniformly bounded in the literal length.
Here are details of the constants.

1. Apply [the three-case test](three-tests.tex#L66) once to the
   fixed sets, encoding the two strings by a length header and
   concatenation. Hardwire the literal bits to scalar zero or
   one, using a separate row for each if necessary. The generated
   lists at digit level $n$ have size and generation time
   polynomial in $h+B(n+1)+1$, finitely many bounded templates,
   and inverse polynomial gaps in the same argument. Use one
   fixed interpreter on inputs $z$ and $n+1$. In
   [its initial tableau](../arithmetic/left-values.tex#L717)
   keep the unary track and add a separate literal track with
   an end mark. Prescribe its $h+1$ entries by address masks
   for $j=0,\ldots,h$ and a blank tail. Comparisons with
   $(j+1/2)R/T_0$ use the
   [same half-step separation](../arithmetic/left-values.tex#L644).
   The local alphabet and transition rule are fixed. One can
   take even $T_0$ polynomial in $h+1$ large enough for every
   computation to fit in $T=T_0 2^n$, since any fixed polynomial
   in $n+1$ is bounded by a constant times $2^n$.

2. In the [error accounting](../arithmetic/left-values.tex#L173)
   one may replace $C2^{cn}$ throughout by
   $C(h+1)^D2^{cn}$ for fixed $D,c$. Indeed the bit estimates
   and [spectral cut](../arithmetic/left-values.tex#L379) use
   polynomially many commuting and test relations and fixed
   powers of the inverse gap. The level estimates use a fixed
   two-piece partition. Address translations, spectral separations
   and [tableau propagation](../arithmetic/left-values.tex#L816)
   cost only fixed powers of $T$. Marking the extra initial cells
   uses at most $O(h+1)$ masks, with coefficients of polynomial
   size and common denominator dividing a fixed multiple of
   $T_0$. The linkage uses four parts, and the digit arithmetic
   uses a fixed $B$, chosen sufficiently large once for convergence
   in $n$ as in that proof. The polynomial dependence in $h$
   factors out of each geometric sum. The program, templates
   and polynomial degrees are independent of the literal.

3. The only growing partition in
   [the payment](../arithmetic/left-values.tex#L1031)
   is the root partition into $\ell=2T_0$ conjugates. It only
   needs a quadratic estimate on the sum of expectations.
   To avoid any long successive rounding, name the conjugates
   as projections and impose a binary tree of disjoint sums
   up to the identity. At a node $X=Y+Z$ with $YZ=0$ up to
   the prescribed errors, compress $Z$ into $I-Y$ and round
   to a projection $Z'$ there. The change is $O(\delta)$ in
   weighted norm by the product estimate and spectral rounding.
   Both $Z,Z'$ and $X,Y+Z'$ are pairs of close projections.
   Thus $\varphi(X)=\varphi(Y)+\varphi(Z)+O(\delta^2)$
   by [projection comparison](one-game.tex#L145). Sum these
   estimates without propagating any repair. This costs only
   $O(\ell\delta^2)$, and exact partitions supply all the extra
   nodes. The flux corrections and readout use at most
   polynomially many bounded terms with polynomial multipliers.
   The scalar readouts use a fixed norm bound. All remaining
   partitions that need repair have size bounded independently
   of $h$.

4. The resulting polynomial reward has error at most
   $\mathrm{poly}(h+1)\delta^2$ in both classes. The equations
   have bounded word length and polynomial total size, with
   coefficients of polynomial magnitude and a common denominator
   dividing a fixed multiple of a fixed power of $T_0$. In
   [the conversion to projections](one-game.tex#L652) each
   word needs boundedly many multiplications, with the one
   three-corner partition and fixed-size cell partitions.
   Summing the errors of the rows and readouts costs polynomial
   factors. In [polarization](one-game.tex#L798) the sum of
   squared row coefficients and the number of conflicts are
   polynomial, and the positive coefficient on the sum of
   squared errors can be taken absolute by including disagreement
   separately. Thus the successive integer penalties may be
   polynomial. Forming the scores squares the common denominator
   at most, up to constant factors. The
   [commuting passage](two-values.tex#L515) uses the same
   estimates. We obtain a rational symmetric binary Bell
   functional with suprema $x_z,y_z$, polynomially many questions
   and polynomial coefficient magnitudes and common denominator.

Finally apply [the uniform conversion](one-game.tex#L875).
For $d$ base questions its slope on Bell scores is
$1/(2M(d+1)^2)$, with $M$ chosen larger than the absolute
coefficients and the required diagonal and row bounds.
Those requirements allow a polynomial integer $M$.
The number of copies clears the rational denominators and
cancels in the slope. This proves (2).

## Exact calibration in the interior

First let $0<u\le v<1$. For $m\ge1$ put
$U_m=\lfloor 2^m u\rfloor$, $V_m=\lfloor 2^m v\rfloor$ and use
the targets
\[
 \begin{aligned}
 x_m&=\tfrac14+(2^m u-U_m)/8,\\
 y_m&=b+(2^m v-V_m)/8,\qquad
 b=\begin{cases}1/4&u=v,\\5/8&u<v.\end{cases}
 \end{aligned}                                                    \tag{3}
\]
In the equality case the two targets coincide. Otherwise they
are separated. The literal contains the two $m$-bit integers
and a length header, hence has length $O(m+1)$.

To see that the fixed disjoint sets in (2) exist, use the
given increasing approximations to $u$ and decreasing ones to
$v$ in (3), with arbitrary candidate floors supplied by the
literal. For each pair of strings run the two strict comparisons
in parallel. Enumerate it into the set of the first success
only, breaking ties deterministically. On valid literals the
events are disjoint and this has no effect. This avoids any
assumption that the floor sequences are computable or that the
two tests on invalid literals were already disjoint.

Apply (2) at those literals. Let $(q_m,c_m)$ be the resulting
game pair, and put
\[
             \theta_m=\frac{8}{2^m\Delta_m},\qquad
   a_m=u-\theta_m q_m,\qquad b_m=v-\theta_m c_m.
\]
Now $\theta_m$ tends to zero by the polynomial bound, and
**both remainders are rational**, since the coefficients of
$u,v$ cancel exactly. They tend to $u,v$ respectively. When
$u=v$ they are equal.

Choose rational $0<r<u/2$ and take $m$ sufficiently large.
With $\theta=\theta_m$, $a=a_m$, $b'=b_m$ use the following
rational probabilities.

| Component | Weight |
|---|---:|
| The binary game from (2) | $\theta$ |
| The fallback game of pair $(r,1)$ | $(b'-a)/(1-r)$ |
| Always accept | $(a-rb')/(1-r)$ |
| Always reject | $1-\theta-b'$ |

The weights are nonnegative and sum to one. The always-accept
weight is strictly positive. The pair of this mixture is exactly
$(u,v)$. When $u=v$ omit the zero-weight fallback game.

To implement the mixture, ask each player independent uniform
questions for every nonconstant component and one independent
uniform cyclic label. Select the component by the difference
of the labels. Use symmetric classes of the indicated densities,
placing zero and the half-turn in the always-accept class.
A sufficiently large even multiple of the denominators gives
even class sizes. Each player answers for all nonconstant
components. Conditioning on the two labels, averaging out the
unused questions and taking the selected answer marginal gives
a legitimate strategy for that component. This proves the upper
bounds. Independent tensor products of strategies give the
reverse bounds, also in the commuting model. The resulting
predicate is deterministic and symmetric. Both lower witnesses
are synchronous. When there is just one binary component the
answer remains one bit.

Keep the always-accept cells for the moment. They have a common
positive conditional density on every row and column. To finish
the interior assertion, on identical full questions require
equality of the full answers. This only tightens an unconditional
acceptance and preserves all synchronous lower witnesses.

## A perfect commuting value

Suppose $0<u<1=v$. Choose any rational $u<v'<1$ and apply the
interior construction for $(u,v')$, before the final diagonal
restriction. The game $H$ has a positive density of unconditional
wins on every row and column. Apply the fallback lemma to get
$(u,1)$. In this tagged game identical full questions and equal
answers already win for either tag, since this is true for
$H$ and for the small-value separator. Requiring agreement
on identical questions therefore only tightens the predicate,
again preserving both synchronous lower witnesses.

For $u\ge\epsilon>0$ choose the same rational $0<r<\epsilon/4$
in the interior construction. By taking $m$ large the unconditional
density there is at least $\epsilon/2$ uniformly in the target
pair. Hence both uses of the small-value separator require only
fixed finite answer alphabets depending on $\epsilon$. The extra
labels and literal lengths affect question counts alone. This
completes the classification.
