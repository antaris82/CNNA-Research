# Joint verification of the resonance and refinement drafts

[Ordered sources and digests](sources.tsv) · [machine-readable result](result.json) · [review map](../README.md)

The native Lean 4.35.0 inspection covers **17 new drafts** with 266 explicit public theorem statements (lines starting with `theorem `) and 11 earlier draft dependencies. In total the 28 modules contain 409 such statements. The census includes private and generated declarations.

| Modules | Declarations | No axioms | Only `propext` | Only `Quot.sound` | Both |
|---|---:|---:|---:|---:|---:|
| 17 new | 1,003 | 609 | 10 | 78 | 306 |
| 28 jointly | 1,564 | 930 | 27 | 122 | 485 |

A native import scan at source baseline `808802db5c17bc38a8be85b8dd2e3bea8daad0f4` found 1,152 project dependencies excluding toolchain Init. The sources matched the cache checkout `b17b9d542c35fbc89c035da53dc1caa162f574a0`. The SHA-256 digest of sorted lines of the form module TAB repository-relative path TAB source SHA-256 LF was `137676dd1fb6d18f5a84051fe33901f64829baf946744d357e9150552f8470a0`. We reused existing prerequisite objects and built the missing G237 object. All 28 drafts were compiled with one worker, replayed individually with Lean's checker, and recompiled for the independent run of the existing E/F inspection driver. Only the inspection code imports Lean. The draft modules do not import Mathlib or Lean. These targeted checks do not constitute a cold project build or a review decision.

## Joint inspection

From the repository root with the native prerequisites built, use the existing E/F driver in a temporary directory outside the checkout. The driver validates hashes and draft import order before compiling. The inspection rejects unexpected axioms and compares the joint census.

```bash
set -eu
d=knowledge/reports/PAPER_H/selection/joint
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

From the repository root run the [standard-library script](../controls/selection.py) with assertions enabled.

```bash
python3 -B knowledge/reports/PAPER_H/selection/controls/selection.py
```

The exact controls cover 8,208 active-plane stride cases, 864 Schur perturbations, the two-mode witness and 64 compound iterates. The final table uses floating point to illustrate fixed versus moving strides. The controls do not certify the identification of an abstract plane with an actual sector.
