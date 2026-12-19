#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
mkdir -p .build

python3 -B verify.py
latexmk -pdf -halt-on-error -interaction=nonstopmode -outdir=.build paper.tex
cd Lean
lake build
lake env lean Audit.lean > ../.build/axioms.tmp
diff -u AXIOM-AUDIT.txt ../.build/axioms.tmp
mv ../.build/axioms.tmp ../.build/axioms.txt
# Load one module at a time to keep the replay's memory use bounded.
for module in FiniteMemory.Clocks FiniteMemory.Quantum FiniteMemory.Endpoints FiniteMemory.Boxes FiniteMemory.Process FiniteMemory.Stationary FiniteMemory.Generators FiniteMemory.Binary FiniteMemory.Panels FiniteMemory.Paper; do
  lake env leanchecker -v "$module"
done
cp ../.build/axioms.txt ../.build/.verified.tmp
mv ../.build/.verified.tmp ../.build/.verified
printf "%s\n" "Checks passed."
