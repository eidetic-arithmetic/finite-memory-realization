#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p .build
for pass in 1 2 3
do
  pdflatex -no-shell-escape -file-line-error -halt-on-error -interaction=nonstopmode \
      -output-directory=.build capacity.tex >.build/console.txt || {
    tail -60 .build/console.txt
    exit 1
  }
done
if grep -E 'LaTeX Warning|Package .* Warning|Overfull|undefined references|multiply defined' .build/capacity.log | grep -v 'Package epstopdf Warning: Shell escape feature is not enabled.'
then
  exit 1
fi
cp .build/capacity.pdf capacity.pdf
pdfinfo capacity.pdf | grep -E 'Pages|Page size'
pdftotext -layout capacity.pdf .build/capacity.txt
