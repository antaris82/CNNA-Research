# Validation of coupled responses

[Sources in dependency order](sources.tsv) · [Expected result](result.json) · [Claims and limits](../README.md)

We checked the prerequisite source digests and used native Lean 4.35.0 objects from the [passage replay](../../passages/joint/README.md). We compiled the five additional drafts, replayed all 72 indexed modules individually with `leanchecker` and reran the indexed compilation and joint census in a fresh output directory with the native prerequisites available. No full host build, workflow acceptance or manuscript release is implied.

| Modules | Explicit public theorem lines | Declarations | None | Only `propext` | Only `Quot.sound` | Both |
|---|---:|---:|---:|---:|---:|---:|
| Five new | 65 | 285 | 173 | 0 | 1 | 111 |
| All 72 | 1,041 | 4,265 | 2,769 | 15 | 238 | 1,243 |

The axiom census includes private and generated declarations. From the repository root with native prerequisites already built, run

```bash
set -eu
d=knowledge/reports/PAPER_H/coupling
tmp=$(mktemp -d)
cp knowledge/reports/EF_WORKFLOW_2026-12-19/joint/{verify.py,check.lean.txt} "$tmp/"
cp "$d"/joint/{sources.tsv,result.json} "$tmp/"
lake env python3 -B "$tmp/verify.py"
```

For optional per-module replay follow [the transport instructions](../../transport/joint/README.md) with `d=knowledge/reports/PAPER_H/coupling` and this manifest. For separate finite controls use Python 3.12 with assertions enabled in the intact repository.

```bash
for script in mutual paired greedy sphere pair_limit block_limit connected_control
do
    python3 -B "$d/$script.py"
done
```

* [mutual](../mutual.py) checks 16 combinations of preparation and polarity, the input Gram and the apparatus counterexamples.
* [paired](../paired.py) checks 81 Gram entries, 18 turn columns, 8 fixed-vector tests, four width caps, 260 guard rows and both stopping examples.
* [greedy](../greedy.py) checks 729 inputs, a strict transient, a tied cycle and 14 fixed-edge histories.
* [sphere](../sphere.py) compares 18,837 iterates in the original four-coordinate frame with the reduced formula at 66 widths. Six large-width checks use the closed forms. This script uses floating point.
* [pair_limit](../pair_limit.py) checks 1,600 matrix entries in 24 finite words.
* [block_limit](../block_limit.py) checks 4,898 reflection columns, including skipped widths.
* [connected_control](../connected_control.py) checks 4,860 multi-site reflection columns and 516 block Gram entries.

Other than the indicated floating-point checks, the matrix and orbit controls use exact rational arithmetic. The control programs reuse the earlier Gram models at their repository-relative paths. Finite tests cannot establish limiting claims.
