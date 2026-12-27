#!/bin/sh
# Rebuild the manuscript and run the original and companion finite checks.
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONHASHSEED=0
run_python() {
    if command -v leancap-run >/dev/null 2>&1
    then
        leancap-run python3 -B "$@"
    elif test -x ../../../../tools/lean/leancap/leancap.sh
    then
        ../../../../tools/lean/leancap/leancap.sh --run python3 -B "$@"
    else
        python3 -B "$@"
    fi
}

./build.sh
./build-regions.sh
pdfinfo regions.pdf | grep -F 'Jason Gray and Nick Etz'
pdfinfo capacity.pdf | grep -F 'Jason Gray and Nick Etz'
for manuscript in capacity.pdf regions.pdf
do
    if pdffonts "$manuscript" | grep -E 'Type 3|[[:space:]]no[[:space:]]+(yes|no)[[:space:]]+(yes|no)[[:space:]]+[0-9]'
    then
        echo 'Unembedded or bitmap font' >&2
        exit 1
    fi
done
for program in ../multicast_check.py check_*.py instance/network.py instance/check.py instance/crosscheck.py
do
    printf '\n%s\n' "$program"
    run_python "$program"
done
(
    cd instance
    sed -n '/^```python$/,/^```$/p' README.md | sed '1d;$d' > ../.build/sample.py
    grep -Fq 'w.evaluate(first, second)' ../.build/sample.py
    run_python -c 'exec(compile(open("../.build/sample.py").read(), "README.md", "exec"))'
)
printf '\nAll finite checks and the sample evaluation passed.\n'
