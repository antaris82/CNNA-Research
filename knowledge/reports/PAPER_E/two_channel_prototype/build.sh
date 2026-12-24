#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 1 2 3; do
  pdflatex -interaction=nonstopmode -halt-on-error -file-line-error main.tex > build-output.log || { tail -50 build-output.log; exit 1; }
done
if grep -E 'undefined references|undefined citations|Citation .* undefined|Reference .* undefined|multiply defined|Overfull .[hv]box|Rerun to get' main.log; then exit 2; fi
tail -2 build-output.log
