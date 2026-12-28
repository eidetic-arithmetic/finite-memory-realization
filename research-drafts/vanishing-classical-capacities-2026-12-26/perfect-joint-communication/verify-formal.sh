#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
pin=$(cat lean-toolchain)
version=$(lean --version)
[[ "$version" == "Lean (version ${pin##*:v},"* ]] || { echo "Expected $pin, found $version" >&2; exit 1; }
echo "$version"
# Point MATH_LEAN_ROOT to a shared Mathlib project in a standalone checkout.
shared=${MATH_LEAN_ROOT:-"$PWD/../../../../tools/lean"}
shared=$(cd "$shared" && pwd)
[[ "$(cat "$shared/lean-toolchain")" == "$pin" ]]
cache="$PWD/.build/formal"
mkdir -p "$cache"
mathlib="$shared/.lake/packages/mathlib"
export LEAN_PATH="$cache:$PWD/.build:$(cd "$shared" && lake env printenv LEAN_PATH)"
modules=(PJCGram PJCOverlap PJCEntropy PJCSandwich PJCParseval PJCGrid PJCDrift PJCDirections PJCKernel PJCSchur PJCVariance PJCTilt PJCMarginal PJCLift PJCSectors PJCTypes PJCMixture PJCAbsolute PJCTrace PJCResolvent PJCBinary PJCSpin PJCReverse PJCDual PJCRado PJCStabLoss PJCPacked PJCWindow PJCNormalization PJCRankLift PJCAudit)
if grep -nE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b' Formal/*.lean; then
  echo 'Review forbidden proof shortcuts' >&2
  exit 1
fi
# Adding a leaf to the module list does not change the build rules.
# Invalidate all objects when any actual driver rule changes.
driver="$cache/driver"
sed '/^modules=(/d' verify-formal.sh > "$driver.$$.tmp"
if cmp -s "$driver.$$.tmp" "$driver"; then
  rm -f "$driver.$$.tmp"
else
  mv "$driver.$$.tmp" "$driver"
fi
for mod in "${modules[@]}"; do
  src="Formal/$mod.lean"
  out="$cache/$mod.olean"
  stamp="$cache/$mod.verified"
  deps=("$src" lean-toolchain "$driver" "$shared/lake-manifest.json")
  while read -r dep; do
    if [[ "$dep" == Mathlib.* ]]; then
      path="$mathlib/.lake/build/lib/lean/${dep//./\/}.olean"
      [[ -f "$path" ]] || { echo "Missing Mathlib cache for $dep" >&2; exit 1; }
      deps+=("$path")
    elif [[ "$dep" != Std ]]; then
      [[ -f "$cache/$dep.olean" && -f "$cache/$dep.verified" ]] || {
        echo "Missing local dependency $dep of $mod" >&2
        exit 1
      }
      deps+=("$cache/$dep.olean")
    fi
  done < <(awk '$1 == "import" {print $2}' "$src")
  for dep in "${deps[@]}"; do
    if [[ "${FRESH:-0}" = 1 || ! -f "$out" || "$dep" -nt "$out" ]]; then
      rm -f "$stamp"
      lean -DwarningAsError=true -R Formal -o "$out.tmp.olean" "$src" | tee "$cache/$mod.log"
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
if grep -Eq 'sorryAx|ofReduceBool|ofReduceNat' "$cache/PJCAudit.log"; then exit 1; fi
diff -u AXIOMS-FORMAL.txt "$cache/PJCAudit.log"
echo 'Verified the Mathlib supplement.'
