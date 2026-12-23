# Hidden-observation decision boundaries

**Research drafts — December 2026.** Jason Gray and the Eidetic Arithmetic research programme; author lines in the original manuscripts are preserved.

These manuscripts concern a different question from the stationary-process paper in the parent repository. A rational substochastic native plant with strictly positive rational prior is observed through public controls. A receiver must reproduce the posterior of the initial native label for every feasible word using a fixed finite stochastic machine. Its private number of states is unrestricted and distinct from the native dimension and signed Hankel rank.

## Reading order

1. [A Finite Receiver for Hidden Branching (PDF)](earlier/A-Finite-Receiver-for-Hidden-Branching.pdf) and [source](earlier/A-Finite-Receiver-for-Hidden-Branching.tex): wordwise quotient finite-Hankel-rank decidability (with nowhere-zero denominator); strictly positive plants, invertible letters, and rank-one resets. [Finite checker](earlier/verify_hidden_branching.py).
2. [How Small Can an Undecidable Receiver Be? (PDF)](native-dimension/How-Small-Can-an-Undecidable-Receiver-Be.pdf) and [source](native-dimension/How-Small-Can-an-Undecidable-Receiver-Be.tex): Theorem 16.5 treats every rational plant with at most three native labels, including zeros and impossible words, and gives algebraic receivers on yes instances. Other sections treat commutation on likelihood space and small projective likelihood varieties. The upper bound in this historical edition is 21. See [three-state proof audit](native-dimension/audit/Native-Three-Independent-Audit.md) and [alternative polynomial-handoff argument](native-dimension/audit/Alternative-Polynomial-Handoff.tex).
3. [Nine-state continuation](nine-state-continuation/README.md): the later Volume II receiver chapter proves the eleven-state bound and Theorem 4.4 reduces the native upper bound to nine, preserving all-word feasibility, uniform prior, and signed scalar rank at most nineteen with twelve controls. The r.e.-completeness construction uses at most 109 controls, so the current manuscript interval is **4 ≤ N* ≤ 9**. Positive instances have rational receivers; negative instances exclude all finite real receivers. The exact native threshold is not determined.
4. [The Undecidability of a Finite Receiver (PDF)](earlier/The-Undecidability-of-a-Finite-Receiver.pdf) and [source](earlier/The-Undecidability-of-a-Finite-Receiver.tex): earlier general reduction and two-clock extraction lemma. The historical native counts are superseded by the later manuscript. [Exact checks](earlier/verify_receiver_undecidability.py).

The native-dimension checker suite and its [recorded verification](native-dimension/VERIFICATION.txt) describe 26 programs and 22 certificates. Replay with Python 3.10+ and assertions enabled:

```sh
python3 native-dimension/checks/run_all.py
python3 nine-state-continuation/checks/receivers.py
python3 nine-state-continuation/checks/nine.py
```

The finite tests cover algebraic schemas, examples, and exact comparisons. They do not implement the general semigroup-closure/colon-ideal algorithm or prove the infinite nonnegative-rank obstruction. The general three-label theorem and the reduction are written proofs, with the reported project audit for the lower endpoint. No fresh execution or full Lean certification of these claims is asserted merely by publication. The nine-label continuation uses the inherited lower endpoint and permits singular ordinary controls. No claim of priority is made.

The historical PDFs, TeX, executable tests and certificates are archived unmodified. The nine-state continuation reproduces the relevant chapter source only, not all of Volume II. Source snapshot `5a0e2c706b2da6f1413477364ae533e7dff721fe`.
