#!/usr/bin/env bash
# The older entry point checks its own pinned reports first.
set -euo pipefail
cd "$(dirname "$0")"
bash verify.sh
export LEAN_PATH="$PWD/.build"
modules=(Thinning Alphabet SharpAudit)
for mod in "${modules[@]}"; do
  src="Lean/$mod.lean"
  out=".build/$mod.olean"
  stamp=".build/$mod.verified"
  deps=("$src" lean-toolchain verify-sharp.sh)
  while read -r dep; do
    [[ "$dep" == Std ]] && continue
    [[ -f ".build/$dep.olean" && -f ".build/$dep.verified" ]] || {
      echo "Missing local dependency $dep of $mod" >&2
      exit 1
    }
    deps+=(".build/$dep.olean")
  done < <(awk '$1 == "import" {print $2}' "$src")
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
if grep -Eq 'sorryAx|ofReduceBool|ofReduceNat' .build/SharpAudit.log; then exit 1; fi
diff -u AXIOMS-SHARP.txt .build/SharpAudit.log
if [[ "${FRESH:-0}" == 1 ]]; then
  leanchecker --verbose --fresh SharpAudit
fi
echo 'Verified the all-length supplement.'
