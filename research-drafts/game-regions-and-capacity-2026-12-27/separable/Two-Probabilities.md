# Moving mass between two questions

**Eidetic Arithmetic research programme — Jason Gray and Nick Etz.**

## A single predicate

**Theorem.** There is a fixed finite symmetric synchronous
deterministic predicate on $Q$ questions with binary answers.
Draw the two questions independently from the same distribution.
Every question has probability $1/Q$ except two, of probabilities
\[
                       (1+s)/Q,\qquad (1-s)/Q .
\]
Write $L(s),q(s),c(s)$ for the classical, tensor and commuting
values. All strategies are allowed in each model.

* At $s=0$ a deterministic classical strategy attains all three
  values. For all sufficiently small $s>0$ we have $L(s)<q(s)$.
* In **every** interval $0<s<\epsilon$ the degree pairs
  $(\deg q(s),\deg c(s))$ at rational biases with $q(s)<c(s)$
  are precisely all pairs of computably enumerable degrees.
  A computable sequence of positive rational biases tending
  to zero realizes the pairs of a universal enumeration with
  every index pair repeated infinitely often. The gap computes
  both values.
* For some rational affine function $P$ and rational $a>0$,
  on the positive side near zero $L(s)=P(s)$ and
  \[
      0\le q(s)-P(s)-a s^2
       \le c(s)-P(s)-a s^2=O_n(s^n)
                         \qquad\text{for every } n.
  \]
  The two quantum values even agree exactly with this quadratic
  on explicit open intervals accumulating at zero.

The small remainders thus carry the entire degree spectrum.
The approximation is a statement about function values, with
no assumption of smoothness on a punctured interval. The fixed
predicate is important here. Allowing rational weights to vary
independently would leave many more parameters.

We use the [two simultaneous tests](two-values.tex#L154) and
[weighted clock](two-values.tex#L321). The new steps are a
selector whose separation cost is paid by the delay, a scalar
condition imposed **after** the projection conversion, and a
conversion of a linear change in marginals into a transfer
between two individual questions.

## A universal schedule

Enumerate ordered pairs $(A_i,B_i)$ of computably enumerable
sets, $i\ge1$, uniformly and with a computable infinite sequence
of repetitions for each pair of indices. Put $r_i=2^{-i}$,
$\rho_i=r_i/8$ and $I_i=[r_i-\rho_i,r_i+\rho_i]$.
Enumerate all $(i,j)$, $j\ge0$, by increasing $i+j$ and then
$i$, starting with stage $d=0$. Use the test in
[the two columns](two-values.tex#L211) for pair $i$ at index $j$.
Its truth bits are
\[
\begin{array}{c|ccc}
           &0&2e+1&2e+2\\ \hline
  *        &0&1_{A_i}(e)&0\\
  \mathrm{co}&1&1&1-1_{B_i}(e).
\end{array}                                                     \tag{1}
\]
They mean arbitrarily good tracial matrices and exact tracial
solutions, respectively. The computable reader code $\theta_d$,
tolerance and weighted localization constants $a_d,C_d$ apply
simultaneously to both columns. The common polynomial system
and idle model are unchanged. In particular this is a single
algorithm on stage numbers with no oracle.

At a test prepare one more positive contraction register $R$,
of deterministic value $r_i$. Use the same binary dyadic
updates as for the code. Increase the delay $m_d$ from test
to payment to ensure
\[
    2^{-m_d}(1+C_d+a_d^{-2}+\rho_i^{-2})\le 2^{-d},
                   \qquad m_d\ge i^2 .
\]
Write $v(d)$ for the strictly increasing computable payment
times. As in [the clock program](one-game.tex#L278) choose the
integer base $b\ge8$ sufficiently large *after* the program is
fixed. The delays use 2 and require no knowledge of $b$.

Use finitely many additional projection letters $D_l$ and fixed
rational $c_l$ such that $Z=\sum_l c_lD_l$ can realize $tI$ for
every rational $t\in[0,1]$ by finite amplification, by
[the cyclic identity](one-game.tex#L541). In the notation of
[the signal equations](one-game.tex#L398), add
\[
                      ZA\Phi=A\Phi R .                           \tag{2}
\]
Here $A$ denotes the signal and $\Phi$ the test flag. Include
the weighted error of $Z-tI$ separately. No other equation
depends on the external number $t$.

For $s'$ equal to either column, define $y_{s'}(t)$ by keeping
the bits in (1) only at stages with $t\in I_i$, and setting all
others to zero. Give the stage $d$ weight
$w_d=(1-1/b)b^{-v(d)}$. Thus $y$ is the sum of the retained
weights with bit one. This function will be an upper bound,
with equality needed only at the centers and off the intervals.

### Uniform soundness

Use a finite tracial algebra with faithful normalized trace
$\tau$ (a matrix algebra for the tensor bound), $S\ge0$ bounded
with $\tau(S^2)=1$, $\varphi(X)=\tau(S^2X)$ and
$\|X\|_\varphi=\|XS\|_2$. Let $\delta^2$ include all the
[weighted errors](one-game.tex#L129), including the new equations,
$\|(Z-tI)S\|_2^2$ and the commutator costs.
At a test time $u$ with $t\notin I_i$,
\[
                |t-r_i|\ |A|_u\le C\delta,\qquad
                 |X|_u=\|XSE_u^{1/2}\|_2.
\]
Indeed insert the test flag on the right at cost $O(\delta)$
by the deterministic register estimate. On $A\Phi$ use
\[
 (t-r_i)A\Phi=(tI-Z)A\Phi+(ZA\Phi-A\Phi R)+A\Phi(R-r_i I).
\]
For the first term move $S$ through $A\Phi$ and use
$\|Z\|\le\sum|c_l|$. For the last use the register estimate for
$R$. This proves $|A|_u^2\le C\rho_i^{-2}\delta^2$.
At a false bit in an included interval use the original reader
estimate $C(1+C_d+a_d^{-2})\delta^2$. Propagating to payment
multiplies these costs by at most $(3/b)^{m_d}$ up to errors
summable with total $O(\delta^2)$, exactly as in
[the payment proof](one-game.tex#L407).

Consequently the [backward correction](two-values.tex#L463)
applies to the retained sequence. Its estimates need only the
false-payment bound, the clock equations and bits in $\{0,1\}$.
The polynomial reward is at most
\[
                           y_{s'}(t)+C\delta^2                    \tag{3}
\]
uniformly in $t\in[0,1]$, in both models. The corrected reward
can tend to zero with vanishing defects at every rational $t$,
by using no signals and $Z=tI$. At $t=r_i$ it can tend to
$y_{s'}(r_i)$ with vanishing defects by using exactly the true
signals of pair $i$. In the [string models](two-values.tex#L493)
use a common extra matrix amplification for the $D_l$. Equation
(2) holds at every test and the flag is zero elsewhere.
These are tracial witnesses in each corresponding class.

## A pencil that varies only in its marginals

First convert the system **without** $Z-tI$ to affine equations
in projections and explicit conflicts, using
[the three corners and two projection readings](one-game.tex#L652).
Include both readings of every $D_l$ just as for the reward
letters. Denote by $B$ the affine expression obtained by replacing
each $D_l$ in $Z$ by
\[
                \frac12\sum_{a<b}(J^+_{ab}(D_l)+J^-_{ab}(D_l)).
\]
In fact $B$ is homogeneous linear in the new projection variables.
We impose the one remaining row $B-tI$ **now**. Its coefficient
of $t$ is the scalar unit, so squaring it will change only the
constant and the one-player terms of the Bell score.

Here are details of the estimate. Write $E$ for the sum of
squared errors in the affine system including both orders of
conflicts and the commutators, excluding this last row. Write
$M$ for the recovered linear reward on projections. The
[weighted recovery](one-game.tex#L731), with
[cyclic zero-state padding](two-values.tex#L515) in a finite von
Neumann algebra, makes the polynomial errors $O(\sqrt E)$.
For each letter, its cell sum in the display above agrees with
the recovered three diagonal copies to $O(\sqrt E)$ in weighted
norm. This is the operator comparison preceding the expectation
estimate in [the readout proof](one-game.tex#L786). Thus on
the padded space the additional polynomial defect for $Z-tI$
has weighted norm at most $\|(B-tI)S\|_2+C\sqrt E$.
The projection expectation errors in the reward are $O(E)$.
Equation (3) gives
\[
             M\le y_{s'}(t)+C\big(E+\|(B-tI)S\|_2^2\big).
                                                                  \tag{4}
\]
Conversely the tracial witnesses give the ideal cell sums and
zero limiting defect in the last row. One can take the tracial
ultraproduct first, apply the exact three-corner construction
and lift projections for matrix approximations as in
[the exact passage](one-game.tex#L708).

### Including a deterministic optimum at zero

Introduce a projection $J$ for the active part. Replace $I$ by
$J$ in the old affine rows, and require $P(I-J)=0$ for each
old projection $P$ by a conflict with the no outcome of $J$.
Keep $B-tI$ as it stands. Keep the homogeneous reward.
The all-zero assignment now has every defect zero at $t=0$.

We check (4) for this changed system, writing $E$ for its new
error sum still excluding $B-tI$. Put $S_J=JSJ$,
$\lambda=\tau(S_J^2)\le1$. Each $P$ is within $O(\sqrt E)$
in weighted norm of a projection $P'$ in $J$. Indeed the two
conflict orders bound the change to $JPJ$, whose idempotence
defect is then $O(\sqrt E)$ by the weighted product estimate.
Round there at $1/2$. The commutators with $S$ remain
$O(\sqrt E)$ by self-adjointness. By the
[projection comparison](one-game.tex#L145),
\[
    \varphi(P)=\tau(S_J^2 P')+O(E).
\]
Here the error in restricting $P'$ to $S_J$ is at most
$\|JS(I-J)\|_2^2$. The old rows with corner unit $J$ and the
conflicts evaluated on $P'$ have $S_J$-weighted norms $O(\sqrt E)$,
by right multiplication by $J$ after the replacement.
The same argument bounds $\|(B(P')-tJ)S_J\|_2$ by
$\|(B(P)-tI)S\|_2+C\sqrt E$, by compressing the latter product
on both sides. The corner commutators are compressions of
$[S,P']$. Apply (4) in this corner, normalizing its trace and
state and multiplying through by $\lambda$. This replaces $y$
by $\lambda y\le y$. If $\lambda=0$ the reward is already $O(E)$.
This proves (4) with the new errors. All lower witnesses use
$J=I$.

### From the scalar row to a linear parameter

Use the [two-player comparison](one-game.tex#L798),
valid for [both models](two-values.tex#L545) by
[Lin's tracial density theorem](https://arxiv.org/abs/2304.01940v3).
Take $M_{\rm av}$ to be the average of the two marginal rewards,
$D$ the total equal-question disagreement, and $\mathcal L_t$
the sum of row and symmetric conflict scores, including $B-tI$.
A conflict with the no outcome uses that sign of the measurement,
whose disagreement and commutator cost are unchanged.
The row polarization constants are uniform because $t$ multiplies
the unit and cancels in the vector difference.
Consequently for fixed sufficiently large positive integers
$k,l$ the symmetric score
\[
             F(t)=M_{\rm av}-k\mathcal L_t-lD+kt^2
\]
is bounded above on all strategies by $kt^2+y_{s'}(t)-D$.
In the special row the two-player product expands as
\[
     L_{B-tI}=L_B-t(\langle B\rangle_A+\langle B\rangle_B)+t^2 .
\]
Thus $F(t)=F_0+tF_1$ with rational coefficients and $F_1$
depending only on marginals. It has score zero on the all-zero
deterministic assignment for every $t$. If $f_{s'}(t)$ is its
supremum in the indicated model, then
\[
   kt^2\le f_{s'}(t)\le kt^2+y_{s'}(t),\qquad
                f_{s'}(r_i)=kr_i^2+y_{s'}(r_i).                \tag{5}
\]
The lower bound for irrational $t$ follows from continuity
of the supremum of a uniformly bounded family of affine functions
with bounded slopes. All lower bounds come from synchronous
tables or their limits.

For $t\in I_i$ the upper remainder is at most $b^{-i^2}$, since
all its payments take place at distinct times at least $i^2$.
Hence $y_{s'}(t)=O_n(t^n)$ as $t\downarrow0$ for **every** $n$.
The classical supremum is the maximum of finitely many affine
functions. Any one through the origin has slope at most zero
by (5), and the others start strictly below zero. The all-zero
assignment therefore attains the classical supremum zero for
all sufficiently small positive $t$. In particular we have the
classical lower witness as well as the upper bound needed below.

## Two individual questions suffice

In sign notation let $a_i,b_i,c_{ij}$ denote the respective
one-player means and product means. Write the pencil as
\[
  C(t)+\sum_i (u_i+t v_i)(a_i+b_i)+\sum_{i,j}m_{ij}c_{ij},
                      \qquad m_{ij}=m_{ji},
\]
with $C$ rational affine. We give the conversion explicitly
because substituting copies with different weights into an
unweighted rounding argument can lose the exact maximizers.

Choose an integer $R_0>0$ clearing the denominators of $v_i$.
Write $v_i=\sigma_i h_i/R_0$ where $\sigma_i\in\{-1,0,1\}$
and $h_i$ is a positive integer, taking $h_i=1$ if $v_i=0$.
Use $n_i=N h_i$ copies of ordinary question $i$, a set of $N$
auxiliary questions and two single questions $U,W$. Thus
$Q=\sum n_i+N+2$. Give all weights one before division by $Q$
except $U,W$ of weights $1+s,1-s$ respectively. Set
\[
 H=N^2/D_0,\qquad s=\frac{H}{N R_0}t,\qquad
 M_i=n_i^2/H=D_0 h_i^2 .
\]
Choose the integer $D_0$ sufficiently large that
\[
  |m_{ij}|\le D_0 h_i h_j\quad(i\ne j),\qquad
  |u_i|<D_0 h_i/2,\qquad
  2(M_i-m_{ii})>4\sum_{j\ne i}|m_{ij}|.
\]
Take $N$ a sufficiently large common multiple so that
$H m_{ij}/n_i$ and $H u_i/n_i$ are integers for all relevant
indices. Restrict the conversion to $0\le t\le\min(1,NR_0/(2H))$,
so $0\le s\le 1/2$. This contains all sufficiently late centers.

Use the following fixed symmetric rules, always transposing
graphs and the role of the tested answer in the reverse order.

1. Within each ordinary class, within the auxiliary class and
   on each singleton diagonal require equal signs.
2. Between distinct ordinary classes use a biregular graph with
   $H|m_{ij}|$ edges. On its edges require product sign
   $\operatorname{sgn}(m_{ij})$. Such a graph exists because
   the two degrees are integers and the density is at most one.
   For example order the edges by rows, giving successive rows
   consecutive blocks of column numbers cyclically.
3. Between every copy of $i$ and $U$ require the ordinary sign
   $\sigma_i$ when nonzero, ignoring the other answer. For
   $\sigma_i=0$ omit this test. Between each copy of $i$ and
   $|d_i|$ auxiliary questions require ordinary sign
   $\operatorname{sgn}(d_i)$, where
   \[
                     d_i=Hu_i/n_i-\sigma_i .
   \]
   Here $|d_i|\le N$ and the same subset can be used for every
   copy. Again ignore the auxiliary answer.
4. Accept all untested pairs.

The total coefficient on the ordinary sign in one direction,
before normalization and the factor $1/2$, is precisely
\[
          n_i(d_i+(1+s)\sigma_i)=H(u_i+t v_i).                 \tag{6}
\]
This identity is why a single varying question can implement
all the slopes. The other singleton balances the mass.

All auxiliary and singleton measurements can be constant signs.
This maximizes their equality tests and affects nothing else.
Average each ordinary measurement over its copies to obtain a
valid base strategy. Write $\bar D_i=(1-\bar c_{ii})/2$.
Subtract the constant contributions of the tests from $2Q^2$
times the score, with the always successful auxiliary and
singleton tests included in the constant. Divide by $H$.
The remaining expression is
\[
 \sum_i M_i\bar c_{ii}+
 \sum_i(u_i+t v_i)(\bar a_i+\bar b_i)+
 \sum_{i\ne j}m_{ij}\bar c_{ij}+\mathcal E,\qquad
 |\mathcal E|\le4\sum_i\bar D_i\sum_{j\ne i}|m_{ij}|.
\]
Indeed on a biregular graph the endpoint laws are uniform, so
subtracting their respective vector means cancels both linear
terms. The covariance is bounded by the product of the two root
mean square deviations, at most $2(\bar D_i+\bar D_j)$ by
[the sign-vector estimate](one-game.tex#L925). This uses only
unit vectors for projective strategies and also applies to the
commuting model. Add $C(t)-\sum_i(M_i-m_{ii})$ to the expression.
By the choice of $D_0$ it is at most the base pencil on the
averaged table. For identical copies of a synchronous strategy
there is equality. Averaging preserves classical strategies
as well.

Let $P(s)$ be the actual winning probability on the copied
all-zero assignment with constant auxiliary answers. It is
rational affine because all pairs with two exceptional questions
always win and each other pair has at most one varying weight.
The transformed score there is zero. Hence for either quantum
model the value $V_{s'}(s)$ satisfies
\[
 P(s)+\frac{H}{2Q^2}kt^2\le V_{s'}(s)
        \le P(s)+\frac{H}{2Q^2}\big(kt^2+y_{s'}(t)\big) .       \tag{7}
\]
There is equality on the right at each center by (5), and
$L(s)=P(s)$ for all sufficiently small positive $s$ by the
classical argument. This proves the asserted approximation,
with $a=k(NR_0)^2/(2HQ^2)$. The gaps between the rescaled
$I_i$ give the open intervals of equality with the quadratic.

## Decoding and consequences

Use $s_i=H r_i/(N R_0)$, discarding the finite initial segment
outside this conversion interval. In (7) the two remainders, after removing the
known scale factor, are the sums in the two rows of (1) for
this $i$. Since $v(d)$ increases strictly, the entire tail after
stage $d$ is at most $w_d/(b-1)$. One reads the successive bits
with a margin, and conversely the sets compute the two sums.
The zeroth bit gives a strict gap. The degree restrictions
and join assertion in the other direction are
[the general one-sided bounds](two-values.tex#L614).
This proves the theorem.

Each fixed center admits synchronous maximizing tables in both
closures. In fact the strict choice of $D_0$ makes every
maximizing table there synchronous, since every average
disagreement must vanish and so must all auxiliary and singleton
diagonal losses. For a noncomputable tensor value this excludes
any spatial maximizer by [the eigenspace argument](one-game.tex#L983).
On choosing both sets to be the halting set in the length
enumeration, the same [two-sided rate argument](two-values.tex#L641)
applies to the subsequence of weights for this fixed pair,
with a rational shift and positive scale. Thus the one predicate
has biases arbitrarily close to uniform where both the dimension
and the commuting hierarchy level at accuracy $2^{-k}$ eventually
exceed every computable function of $k$.

There is also **one rational affine pencil in the group ring**
$\mathbb Q[F_2\times F_2]$ with the full degree spectrum for
its spatial and universal norms arbitrarily close to parameter
zero. Use the binary predicate and effects of
[the group-ring construction](two-values.tex#L687). In the
payoff element set all auxiliary and singleton questions
deterministic. These give the same suprema as just proved.
Each term with both exceptional labels is now the identity
times its probability, and the sum of those four probabilities
is constant. All other probabilities are affine. This proves
the pencil assertion on positive contractions, using full
factor algebras for the spatial norm.
