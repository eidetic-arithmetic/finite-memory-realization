#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p .build
for pass in 1 2 3
do
  pdflatex -no-shell-escape -file-line-error -halt-on-error -interaction=nonstopmode \
      -output-directory=.build paired.tex >.build/paired-console.txt || {
    tail -60 .build/paired-console.txt
    exit 1
  }
done
if grep -E 'LaTeX Warning|Package .* Warning|Overfull|undefined references|multiply defined' .build/paired.log | grep -v 'Package epstopdf Warning: Shell escape feature is not enabled.'
then
  exit 1
fi
cp .build/paired.pdf paired.pdf
pdfinfo paired.pdf | grep -E 'Pages|Page size'
pdftotext -layout paired.pdf .build/paired.txt
