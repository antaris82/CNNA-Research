# Verification of ordered passages

[Source order](sources.tsv) · [Expected result](result.json) · [Scope](../README.md)

We reused the local Lean 4.35.0 prerequisites for the earlier 60 drafts, checking the source and import-closure digests. The additional earlier [WordBoundDraft](../../reactivation/WordBoundDraft.lean) supplies the action on schedules. We compiled it and the six new drafts, replayed all 67 modules individually with `leanchecker` and reran the indexed compilation and joint census in a fresh output directory with the native prerequisites available. No full host build, integration or manuscript release is implied.

| Modules | Explicit public theorem lines | Declarations | None | Only `propext` | Only `Quot.sound` | Both |
|---|---:|---:|---:|---:|---:|---:|
| Six new | 93 | 413 | 299 | 6 | 21 | 87 |
| All 67 | 976 | 3,980 | 2,596 | 15 | 237 | 1,132 |

The declaration census includes private and generated declarations. To reproduce it from the project root after building the native prerequisites, run

```bash
set -eu
d=knowledge/reports/PAPER_H/passages
tmp=$(mktemp -d)
cp knowledge/reports/EF_WORKFLOW_2026-12-19/joint/{verify.py,check.lean.txt} "$tmp/"
cp "$d"/joint/{sources.tsv,result.json} "$tmp/"
lake env python3 -B "$tmp/verify.py"
```

For optional per-module replay follow [the transport instructions](../../transport/joint/README.md) with `d=knowledge/reports/PAPER_H/passages` and the new manifest. For the independent controls use Python 3.12 with assertions enabled.

```bash
for script in grid feedback relative scale_check trace_check
do
    python3 -B "$d/$script.py"
done
```

* [grid.py](../grid.py) checks 3,220 commuting basis columns, 15 equal-layer order witnesses, 349 returns, 700 powered returns and 264 crossings with exact fractions.
* [feedback.py](../feedback.py) checks 20 finite histories and 1,567 rational comparisons. It uses direct depletion certificates, without implementing the full boundary decision.
* [relative.py](../relative.py) evaluates 3,347 rational candidates and compares against trigonometric expressions and, at small widths, Gram projections. The doubling study through starting width 16,384 uses floating point. The search caps are for testing and a missed crossing fails the test.
* [scale_check.py](../scale_check.py) checks 524 balanced triples up to first width 512, 816 exact first-crest searches and 280 numerical moment comparisons.
* [trace_check.py](../trace_check.py) checks 2,860 exact normalized traces over 220 triples.

The scripts are finite checks. The analytic proofs, the native proofs and the physical interpretation have separate scopes.
