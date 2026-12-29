# CNNA Paper A · Why?!

One tree, two sectors and a single exception · 29 December 2026

[English review PDF](CNNA_Paper_A_EN.pdf) · [English TeX master](CNNA_Paper_A_EN.tex) · [Verification and responses](Verification.md) · [Equation map](EquationIndex.tsv) · [Pinned native study](https://github.com/antaris82/CNNA-Research/tree/01fe96ffcbe3cdb374a1af8368d83ec2867a2773/candidates/staging/chatgpt/contrast-sharp-20261229)

This is the single merged review edition of the Ω paper. The corollary on p. 25 of the review PDF is the new part of §7.4. The TeX master and review PDF have separate provenance, recorded in [Verification.md](Verification.md). Please include a clean typesetting check in the review. The two new native sources still need a compiler and kernel report.

## Reproduce the checks

From the manuscript directory, use an empty temporary directory for the output. The Python and XeLaTeX commands below are host instructions. The two JavaScript tests were executed in V8.

```bash
set -euo pipefail
out=$(mktemp -d)
sha256sum --check SHA256SUMS
node check_contrast.js > "$out/contrast.json"
diff -u contrast.json "$out/contrast.json"
node -e 'const fs=require("fs"), vm=require("vm"); const ctx={}; vm.runInNewContext(fs.readFileSync("check_readouts.js","utf8"),ctx); console.log(JSON.stringify(ctx.paperAReadouts(),null,2))' > "$out/readouts.json"
diff -u readouts.json "$out/readouts.json"
python3 check_paper_a.py > "$out/appendix.log"
diff -u appendix-expected.txt "$out/appendix.log"
python3 handedness.py
for pass in 1 2 3; do
    xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error -output-directory="$out" CNNA_Paper_A_EN.tex > "$out/pass-$pass.log"
done
grep -E 'undefined|multiply defined|Overfull|Missing character|Rerun' "$out/CNNA_Paper_A_EN.log" || true
```

Check the typeset pages, especially §§3.9, 6.4, 6.6, 7.4, 8.4 and Appendix C, against the TeX and the equation map. The review PDF is a direct revision of the earlier PDF. Page numbers in the map refer to that review copy. The clean build may paginate differently. Do not overwrite the review copy when running the check.

## Native proof

Use a separate clean checkout of the native project at `d78726ea42cc091791aaee126b2063b10414bc37`, Lean 4.35.0. In [the study directory](https://github.com/antaris82/CNNA-Research/tree/01fe96ffcbe3cdb374a1af8368d83ec2867a2773/candidates/staging/chatgpt/contrast-sharp-20261229) run

```bash
bash host.sh /absolute/path/to/native-checkout /absolute/path/to/empty-log-directory
```

The study contains the two proof sources, their seven reused dependencies, a line and file digest inventory and a separate manifest. The study commit `01fe96ffcbe3cdb374a1af8368d83ec2867a2773` is the parent of the manuscript commit. The native run should give nine targeted replays, the 37-name comparison and one axiom report per indexed declaration. These are acceptance criteria for a technical run. The two reviews remain separate.

[Technical request](https://github.com/antaris82/CNNA-Research/issues/105#issuecomment-8178712310) · [Paper review](https://github.com/antaris82/CNNA-Research/issues/105) · [Coordination](https://github.com/antaris82/CNNA-Research/issues/76).
