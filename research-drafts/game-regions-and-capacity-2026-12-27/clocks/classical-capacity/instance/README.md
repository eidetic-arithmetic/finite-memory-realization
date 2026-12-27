# One fixed channel

**Eidetic Arithmetic research programme — Jason Gray and Nick Etz.**

[Theorem 10.1](../instance.tex#L13) gives an eleven-permutation rule and a deterministic one-sided table with sum capacity of halting degree. [Corollary 10.2](../instance.tex#L290) shows that its fractional bits are Martin-Löf random. The [exact expression](../instance.tex#L266) is valid for zero error, vanishing maximal error and vanishing average error. None of the files needs a game verifier or asks whether a program halts.

## Run

From the manuscript directory, use Python 3.10 or newer with its standard library.

```sh
leancap-run python3 -B instance/network.py
leancap-run python3 -B instance/check.py
leancap-run python3 -B instance/crosscheck.py
```

Outside the repository's shared compute environment the two Python commands run directly without the queue wrapper.

* [rule.py](rule.py#L82) evaluates all checks. Its colour paths and 15 equality comparisons are listed in walking order. This is the reverse of the manuscript's usual composition order. Each table uses the corresponding suffixes in walking order.
* [network.py](network.py#L198) implements both output maps for a single use. A binary word is a set of positions containing ones. Each integer index, even in a primary array, is finite. Zero entries need no storage. A selected one is [assigned its new rank](network.py#L180) using the four chain prefix lengths at its index. Its output carries no mask coordinates.
* [check.py](check.py#L91) constructs a whole finite action on 6,144 points. Of these 64 top heads fail, and the truthful payment is one. [The parser check](check.py#L168) exercises all four-command programs on three and five points, then flips the reported answer. One second generator is a 3-cycle which distinguishes the forward and inverse steps. [The channel check](check.py#L204) builds multi-use zero-error codes with cycles, fixed points, noncommuting permutations, colours, declarations, pads and cyclic-group digits. It tests 44 pairs of exact input and output letters and 44 corrupted declarations at the stated alphabet sizes. Deterministic test data use a fixed seed.
* [crosscheck.py](crosscheck.py) derives the queries in composition order, the alphabet counts, the capacity coefficients and integer part. It checks 200,704 local command transitions including inconsistent answers, then evaluates 256 input pairs at the real alphabet sizes. The independent implementation visits both sides of each relevant chain boundary and covers all four possible scores.

## A sample call

Run in this directory. The sample gives a legal letter pair. No assumption that its reports encode a correct action is needed to evaluate a letter.

```python
import network as w

empty = frozenset()
first = w.First(w.Projection(empty, empty, (0,) * (4*w.R), 0),
                empty, empty, 0)
public = w.Public((0,) * w.D, (0,) * w.D, 0, 0, 0)
pad = w.Packet(empty, 0, 0, 0, (0,) * w.R)
second = w.Second(public, (0,) * w.K, pad)
one, two = w.evaluate(first, second)
assert one == first.visible and two.public == public
```

The alphabet is exceptionally large. Each primary array has $2 p d\ell$ bits with $p=2h$, $d=11$ and $\ell=2^{32620}$. The program evaluates the exact rule on sparse words. Neither instantiating a dense truth table nor computing the limiting capacity is feasible by this method. The converse and the limiting code construction are mathematical arguments.
