# Standalone Mathlib workspace for the exact supplement

The source scripts expect the shared Mathlib workspace. This minimal public workspace carries only the dependency pins; no private tool code or research is included. Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (v4.36.0); the other public package revisions are pinned in the manifest. The workspace is a newly generated convenience wrapper, not a historical source file, and has not been built by the publisher.

With Lean 4.36.0 installed, run from the parent directory:

```sh
(cd mathlib-replay && lake exe cache get )
MATH_LEAN_ROOT="$PWD/mathlib-replay" FRESH=1 bash verify-formal.sh
FRESH=1 bash verify-sharp.sh
```

Use the pinned dependency revisions rather than updating packages to newer versions. The formal supplement has explicit assumptions on the analytic/operational steps; it is not end-to-end quantum information theory formalization. See [the map](../VERIFICATION-SHARP.md).
