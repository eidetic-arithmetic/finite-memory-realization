#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
pin=$(cat lean-toolchain)
version=$(lean --version)
[[ "$version" == "Lean (version ${pin##*:v},"* ]] || { echo "Expected $pin, found $version" >&2; exit 1; }
echo "$version"
mkdir -p .build
export LEAN_PATH="$PWD/.build"
modules=(Pauli Recovery Restoration Incidence Variance Sampling Collision Ports Audit)
if grep -nE '\b(sorry|admit|axiom|native_decide|unsafe)\b' Lean/*.lean; then
  echo 'Review forbidden proof shortcuts' >&2
  exit 1
fi
for mod in "${modules[@]}"; do
  src="Lean/$mod.lean"
  out=".build/$mod.olean"
  stamp=".build/$mod.verified"
  deps=("$src" lean-toolchain verify.sh)
  if [[ "$mod" == Recovery ]]; then deps+=(.build/Pauli.olean); fi
  if [[ "$mod" == Restoration ]]; then deps+=(.build/Recovery.olean .build/Pauli.olean); fi
  if [[ "$mod" == Audit ]]; then
    for old in "${modules[@]}"; do
      if [[ "$old" != Audit ]]; then deps+=(".build/$old.olean"); fi
    done
  fi
  for dep in "${deps[@]}"; do
    if [[ ! -f "$out" || "$dep" -nt "$out" ]]; then
      rm -f "$stamp"
      lean -DwarningAsError=true -R Lean -o "$out.tmp.olean" "$src" | tee ".build/$mod.log"
      mv "$out.tmp.olean" "$out"
      break
    fi
  done
  if [[ ! -f "$stamp" || "$out" -nt "$stamp" ]]; then
    leanchecker --verbose "$mod"
    touch "$stamp"
  else
    echo "$mod (verified, cached)"
  fi
done
if grep -Eq 'sorryAx|ofReduceBool|ofReduceNat' .build/Audit.log; then exit 1; fi
diff -u AXIOMS.txt .build/Audit.log
if [[ "${FRESH:-0}" == 1 ]]; then
  leanchecker --verbose --fresh Audit
fi
echo 'Verified the listed Lean modules.'
