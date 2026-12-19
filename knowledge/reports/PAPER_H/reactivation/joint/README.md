# Joint verification of the reactivation and time drafts

[Ordered sources and digests](sources.tsv) · [machine-readable result](result.json) · [review map](../README.md)

The native Lean 4.35.0 inspection covers **22 new drafts** with 289 explicit public theorem statements (lines starting with `theorem `) and 27 earlier draft dependencies. In total the 49 modules contain 695 such statements. The census includes private and generated declarations.

| Modules | Declarations | No axioms | Only `propext` | Only `Quot.sound` | Both |
|---|---:|---:|---:|---:|---:|
| 22 new | 1,235 | 874 | 2 | 17 | 342 |
| 49 jointly | 2,759 | 1,764 | 5 | 109 | 881 |

A native import scan at source baseline `056bcf1f2692ab718494909eed086d16ffb12fe6` found 1,203 project dependencies excluding toolchain Init. The sources matched the prerequisite checkout `b17b9d542c35fbc89c035da53dc1caa162f574a0`. The SHA-256 digest of sorted lines of the form module TAB repository-relative path TAB source SHA-256 LF was `6f7e6b9abee039f61a193f20d7d46fe83e95f3c39e70a707e7b39ad69945b970`. The run used cached prerequisite objects with a local supplement for missing objects. All 49 drafts were compiled with one worker, replayed individually with Lean's checker, and recompiled by the existing E/F inspection driver. Only the inspection code imports Lean. The draft modules do not import Mathlib or Lean. These targeted checks do not constitute a cold project build or a review decision.

## Joint inspection

From the repository root with the native prerequisites built, use the existing E/F driver in a temporary directory outside the checkout. The driver validates hashes and draft import order before compiling. The inspection rejects unexpected axioms and compares the joint census.

```bash
set -eu
d=knowledge/reports/PAPER_H/reactivation/joint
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

From the repository root run the [exact comparison](../CONTROLS.md) with the [standard-library script](../controls/reactivation.py).

```bash
python3 -B knowledge/reports/PAPER_H/reactivation/controls/reactivation.py
```
