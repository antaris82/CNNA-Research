# Joint verification of the frustration drafts

[Ordered sources and digests](sources.tsv) · [machine-readable result](result.json) · [review map](../README.md)

The native Lean 4.35.0 inspection covers **9 new drafts** with 144 explicit public theorem statements (lines starting with `theorem `) and 45 earlier draft dependencies. In total the 54 modules contain 820 such statements. The census includes private and generated declarations.

| Modules | Declarations | No axioms | Only `propext` | Only `Quot.sound` | Both |
|---|---:|---:|---:|---:|---:|
| 9 new | 629 | 433 | 2 | 59 | 135 |
| 54 jointly | 3,234 | 2,056 | 8 | 205 | 965 |

A native import scan at source baseline `c2c09d1740e459de561ba5b2e11fe8463feb5ba8` found 1,204 project dependencies excluding toolchain Init. The sources matched the prerequisite checkout `b17b9d542c35fbc89c035da53dc1caa162f574a0`. The SHA-256 digest of sorted lines of the form module TAB repository-relative path TAB source SHA-256 LF was `afa17d8e93fc04040fe8db6d5edd730a6f4579f2fc5000d17dd0381ff90c9fb7`. The run used cached prerequisite objects with a local supplement for missing objects. All 54 drafts were compiled with one worker, replayed individually with Lean's checker, and recompiled by the existing E/F inspection driver. Only the inspection code imports Lean. The draft modules do not import Mathlib or Lean. These targeted checks do not constitute a cold project build or a review decision.

## Joint inspection

From the repository root with the native prerequisites built, use the existing E/F driver in a temporary directory outside the checkout. The driver validates hashes and draft import order before compiling. The inspection rejects unexpected axioms and compares the joint census.

```bash
set -eu
d=knowledge/reports/PAPER_H/frustration/joint
tmp=$(mktemp -d)
cp knowledge/reports/EF_WORKFLOW_2026-12-19/joint/{verify.py,check.lean.txt} "$tmp/"
cp "$d"/{sources.tsv,result.json} "$tmp/"
lake env python3 -B "$tmp/verify.py"
```

For the additional individual replay, with the same prerequisites and variables, run

```bash
root=$PWD
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
while IFS=$'\t' read -r path digest
do
    test "$path" != source || continue
    printf '%s  %s\n' "$digest" "$path" | sha256sum -c -
    name=$(basename "$path" .lean)
    lean -j1 -R "$(dirname "$path")" -o "$tmp/$name.olean" "$path"
    (cd "$tmp" && leanchecker -v "$name")
done < "$root/$d/sources.tsv"
```

These checks do not assign a candidate, grant a review status or update any integrated proof registry.

## Finite controls

From the repository root run the [exact comparison](../README.md) with the [standard-library script](../controls/frustration.py).

```bash
python3 -B knowledge/reports/PAPER_H/frustration/controls/frustration.py
```
