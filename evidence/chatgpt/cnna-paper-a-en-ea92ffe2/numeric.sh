#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
for f in check_paper_a exact coordinates review_math handedness
do
  python3 "$f.py" > "audit/$f.log" 2>&1 || { cat "audit/$f.log"; exit 1; }
  tail -3 "audit/$f.log"
done
