# Classical sum capacity

**Eidetic Arithmetic research programme — Jason Gray and Nick Etz.**

[Reading copy](capacity.pdf) · [Source](capacity.tex) · [Handoff](HANDOFF.md) · [Agora](../../../../agora/threads/classical-sum-capacity-from-one-finite-permutation-objecti-8658d66c/)

**A single table can have any left-c.e. sum capacity in [0,1] after subtracting a computable integer.** This holds for zero error, vanishing maximal error and vanishing average error. The [explicit table](instance/) has an exact one-use evaluator. Its definition requires no numerical constants from the tailored game theorem. The theorem enters the proof of noncomputability. The alphabet is very large.

The preceding [five-sender theorem](../multicast.tex#L112) concerns an algorithm given varying tables. [Corollary 6.2](range.tex#L96) proves minimality in the same model, where each sender has a disjoint nonempty group of intended receivers.

[The public 15 December paper](https://github.com/devinokeefe/information-theory/tree/a3a27e26e59063f78e658ed9d396414795594d3e/papers/interference-channel) already obtained a fixed example of halting degree. [Peng](https://hexagonmath.org/pdf/2612.02428v1) proved the uniform obstruction with one-sided interference. [Agora](../../../../agora/threads/classical-sum-capacity-from-one-finite-permutation-objecti-8658d66c/) identified both manuscripts. The [range theorem](range.tex#L12) and [one-sided transfer](oneside.tex#L3) give the full scalar classification already with one crossing link.

The concurrent [local profiles](../local-profile.tex#L97) and [capacity profiles](../sum-profile.tex#L116) also give the scalar range via a two-sided channel. They address convex support functions and independent sum and equal-rate fractions. Here the first receiver sees only its own sender.

## A particular network

[Theorem 10.1](instance.tex#L13) fixes every parameter. The [eleven-permutation score](instance.tex#L54) runs every Boolean program on two permutations in a binary tree. Its payment gives each program a positive contribution to the [capacity formula](instance.tex#L266). [Corollary 10.2](instance.tex#L290) proves Martin-Löf randomness and an eventual block-length lower bound against every computable function. See [the table](instance/network.py#L198), [the local checks](instance/rule.py#L82) and [the verification program](instance/check.py).

## Smallest architecture

* [Theorem 8.1](boundary.tex#L10) classifies every allowed or exact incidence graph. A sender is viable when it reaches every one of its intended receivers. The graph admits the full range exactly when a viable sender can affect a receiver of a different viable sender. Otherwise all three capacities agree and are uniformly computable. Two senders, two receivers and three arrows suffice.
* [Theorem 7.1](oneside.tex#L3) needs only a projection at receiver one. The [table](oneside.tex#L27) uses a second family of tests to [predict the hidden choices](oneside.tex#L151). [Smoothing and independent unions](oneside.tex#L365) control the information in the locations of sparse changes at linear cost. Noise enters only the proof. [Coset codes](oneside.tex#L537) give the zero-error lower bound.
* [The clean link formula](boundary.tex#L89) computes the Shannon sum if the second receiver's transition depends on the first letter only through what the first receiver sees.

## How much can the first receiver fail to see?

[Theorem 12.1](fibre.tex#L3) makes the boundary sharp for **Shannon sum capacity**. If the first observation is injective, the [clean-link formula](boundary.tex#L89) is computable. With exactly two input letters over each observed first letter, a single hidden bit suffices for a prescribed positive affine image of a local score, including a fixed noncomputable real. The same construction attains the bound for zero and vanishing maximal error. The visible alphabets can be large.

* [Prescribed biases](fibre.tex#L155) ensure that the only fair Boolean functions of a few independent class bits are the permitted tests and their complements.
* [Lemma 12.4](supports.tex#L9) couples many availability sets so their common intersection lies in any chosen set. A lower bound on simultaneous activation gives a single conditional entropy estimate for arbitrary subsets. [Lemma 12.5](supports.tex#L165) differentiates a random restriction to turn this into a count of local defects with arbitrary dependence inside the input word.
* [The triangle argument](partition.tex#L1) identifies the permutations by forbidden simultaneous activations. The [partition function](partition.tex#L143) cancels the resulting interactions exactly.
* [Lemma 12.3](fibre.tex#L195) packs boxes by injections with a side bit. The [zero-error code](partition.tex#L298) takes a disjoint union over the public words. Checks cover [packing](check_packing.py), [cyclic shifts](check_cyclic.py) and [the flag and entropy identities](check_supports.py).

## Choosing a table when only one bit is hidden

* [Theorem 13.1](normalization.tex#L3) realizes every left-c.e. value in the unit interval after subtracting an integer, with every first-output fibre of size two. A computable finite list has a common shift. A finite prefix of the target selects a correct member. The construction uses [one convex set](normalization.tex#L25) and rational price changes.
* [Proposition 13.2](normalization.tex#L244) gives a computable interval strictly shorter than the log of any fibre bound of at least two. At size two a [quantitative gap](normalization.tex#L325) precludes a uniform single-table selector even with a small error tolerance. This obstruction concerns average error.
* [Theorem 13.4](normalization.tex#L429) gives a sublinear number of bits to select the member for an individual target program of length n. A string shared by all programs of length n takes n + o(n) bits, with an n − O(1) lower bound. [Finite checks](check_normalization.py) cover the conditional law, price formula, shifts, enclosures and shared prefix coding.

## Can the largest equal rate carry different information?

[Theorem 14.1](joint.tex#L12) prescribes the sum and largest equal rate up to independent integer translations on **one one-sided table**. For example, the sum can be an integer while the largest equal rate computes halting, or conversely. A uniform construction is possible. With a finite choice as in Section 13 both prescriptions still hold with one hidden bit.

* [The extra letters](joint.tex#L36) make a second price depend on the recovered declaration. A [weighted entropy bound](joint.tex#L66) works even when arbitrary block inputs correlate the extra letters with the original data.
* [A range of weighted optima](joint.tex#L177) reads a convex support function at a changing direction. [Two faces](joint.tex#L252) select the independent heights. [The shifts](joint.tex#L307) centre the second face at the desired equal rate. [Checks](check_joint.py) cover the bonus inequality, erasure codes and numerical calibration.
* [Corollary 14.2](joint.tex#L412) gives the exact graph boundary. Equal-rate noncomputability requires every sender viable and one crossing. Any nonviable sender forces the equal rate to zero.

## From a program to one table

* [Lemma 4.1](records.tex#L77) implements all the short lists below with one finite alphabet. [Transport along a grid](records.tex#L176) bounds false certificates by a polynomial times the total number of failed sites, with no factor for the number of words.
* [Theorem 5.1](prefix.tex#L10) realizes a prescribed left-c.e. real by one local score up to a rational affine map. [Two counting rules](prefix.tex#L33) separate space costs and payments. A [clipped remainder](prefix.tex#L96) controls even branching digits.
* [Theorem 6.1](range.tex#L12) composes this with Theorem 2.1. [Effective self-reference and grouping](range.tex#L57) remove the multiplicative normalization.

## A sharp boundary for local tests

* [Lemma 9.1](boolean.tex#L15) converts any rational local score in the unit interval to one Boolean combination of fixed-point tests on just two permutations. It preserves the value exactly by using every position of a marked interval.
* [Theorem 9.2](boolean.tex#L69) then gives every left-c.e. real in the unit interval with no normalization. With a single permutation all rational local scores have computable rational values, even with colours. [Finite checks](check_boolean.py) cover arbitrary pairs and the construction on coloured inputs.

## Which unshifted sums can occur?

[Theorem 11.1](absolute.tex#L3) gives **every finite nonnegative left-c.e. real exactly with two independent senders** for all three error criteria. Both senders carry positive rates for a positive target. Only the second group sees interference. The number of receivers can grow. Positive unicast capacity alone is at least one.

* [Lemma 11.2](absolute.tex#L46) uses two projections to obtain a block bound even after charging the full alphabet size for part of the second output.
* [Lemma 11.3](absolute.tex#L133) distributes the uses among groups of receivers. A masked indicator cancels the entropy in the choice of receiver. Sparse messages to inactive copies let us bound the cost of a disagreement linearly. The [exact arithmetic checks](check_absolute.py) include correlated block inputs.
* [Choosing the scale](absolute.tex#L349) uses a nonuniform finite prefix of the target. [Proposition 11.4](absolute.tex#L408) proves that a uniform exact construction with bounded sender count is impossible even on a positive interval. Each sum capacity has a computable factor bound. See also [the sharp positive minimum for one transmitter and a fixed number of receivers](absolute.tex#L435).

## What if the first link is noiseless and errors are forbidden?

* [Theorem 15.1](clean.tex#L26) computes the entire zero-error region if receiver two observes its selector and a prefix of its payload, of any length determined by that selector and the first letter. The proof uses a single linear code with a different shortening for each selector word. The [binary example](clean.tex#L149) has average-error sum at least 3.5 bits and zero-error sum exactly log₂ 10.
* [Theorem 15.2](clean.tex#L197) reduces arbitrary graph Shannon capacity to zero-error sum on one fixed clean-link table per graph. For r vertices and q covering partitions, L = r(q−1) noiseless second letters force the full first codebook to be optimal at every length. The sum is log₂ q + log₂(L + Θ(G)). The threshold on L is sharp over these partition systems.
* [Prefix checks](check_clean.py) use integer powers for rational directions and exercise actual shortened codes. [Graph checks](check_graph.py) maximize over actual output sets for small tables, including a five-cycle. The reduction does not settle graph-capacity computability.

## Inputs and checks

* [Theorem 2.1](channel.tex#L15) realizes the supremal mean of **any rational local score on finite coloured permutation actions** by an integer offset and a positive computable scale in a two-user deterministic interference channel for zero, vanishing maximal and vanishing average error. [The two outputs](channel.tex#L93) combine a charge for conditional entropy and a payment for a difference of sizes. [Recovery](channel.tex#L191) uses operations on ideals in two linked chains and gives linear error on every block input law.
* [Corollary 2.2](channel.tex#L433) proves c.e.-completeness of the strict threshold and the uniform one-bit approximation barrier already for two unicast links. Together with Proposition 1.2 this gives the smallest sender and receiver counts for the uniform barrier.
* [Theorem 3.1](succinct.tex#L23) tests membership in any c.e. language by **polynomially many bounded local tests**, with perfect finite witnesses and an inverse polynomial gap. [Address repair](succinct.tex#L194), [sorting](succinct.tex#L264) and [one answer per question](succinct.tex#L389) avoid listing all sampled rows. This uses the polynomial clocks of Bowen, Chapman and Vidick, Remark 5.8, and adapts [sorting.tex](../../arithmetic/sorting.tex).
* [Proposition 1.1](model.tex#L13) gives the exact multiletter formula and uniform lower enumeration for all the tables considered here.
* [Proposition 1.2](model.tex#L44) gives a computable modulus for a single sender with arbitrarily many receivers and for networks without interference.
* [Audit of the earlier theorem](audit.tex) checks the [external finite-action input](audit.tex#L9), the [conditional matching bound](audit.tex#L72) and the [identifier and capacity estimates](audit.tex#L176). The proof assumes Bowen, Chapman and Vidick's tailored game theorem. The sign matrices appear only in a combinatorial implication.
* Run [verify.sh](verify.sh) to rebuild the PDF, check its attribution and fonts, and run every finite test. It requires Python 3.10 or later, pdfLaTeX and Poppler. In the shared repository it uses the leancap queue. The tests include the original [five-sender checks](../multicast_check.py), [lattice checks](check_channel.py), [zero-error packing](check_zero.py), [address repair and counting](check_succinct.py), [prefix accounts](check_prefix.py), [one-sided transfer](check_one.py), [Boolean tests](check_boolean.py), [multicast](check_absolute.py), [the concrete code](instance/check.py) and [independent transition checks](instance/crosscheck.py). These check finite identities. The mathematical bounds are proved in the text.

## Next questions

Does injectivity of the first observation imply computability of the **zero-error** sum? The formula for the Shannon sum alone does not answer that question. Can a binary first output or a binary second input alone support a noncomputable sum? Does a constant bound on individual advice suffice when only two preimages are allowed? See the [handoff](HANDOFF.md).
