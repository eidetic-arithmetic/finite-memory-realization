#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p .build
for pass in 1 2 3
do
  pdflatex -no-shell-escape -file-line-error -halt-on-error -interaction=nonstopmode \
      -output-directory=.build erasures.tex >.build/erasures-console.txt || {
    tail -60 .build/erasures-console.txt
    exit 1
  }
done
if grep -E 'LaTeX Warning|Package .* Warning|Overfull|undefined references|multiply defined' .build/erasures.log | grep -v 'Package epstopdf Warning: Shell escape feature is not enabled.'
then
  exit 1
fi
cp .build/erasures.pdf erasures.pdf
pdfinfo erasures.pdf | grep -E 'Pages|Page size'
pdftotext -layout erasures.pdf .build/erasures.txt
