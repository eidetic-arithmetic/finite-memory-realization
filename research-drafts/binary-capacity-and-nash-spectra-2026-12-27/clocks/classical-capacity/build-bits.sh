#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p .build
for pass in 1 2 3
do
  pdflatex -no-shell-escape -file-line-error -halt-on-error -interaction=nonstopmode \
      -output-directory=.build bits.tex >.build/bits-console.txt || {
    tail -60 .build/bits-console.txt
    exit 1
  }
done
if grep -E 'LaTeX Warning|Package .* Warning|Overfull|undefined references|multiply defined' .build/bits.log | grep -v 'Package epstopdf Warning: Shell escape feature is not enabled.'
then
  exit 1
fi
cp .build/bits.pdf bits.pdf
pdfinfo bits.pdf | grep -E 'Pages|Page size'
pdftotext -layout bits.pdf .build/bits.txt
