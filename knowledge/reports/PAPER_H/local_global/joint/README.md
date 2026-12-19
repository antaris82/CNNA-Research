# Replaying the 16 isolated research drafts

[Ordered sources and digests](sources.tsv) · [machine-readable result](result.json) · [scope and task mapping](../README.md)

The native Lean 4.35.0 check includes **227 explicit public theorem statements** (lines starting with `theorem `). The joint census covers 866 declarations including private and generated constants. Of those, 486 use no axioms, 17 use only `propext`, 72 use only `Quot.sound` and 291 use both. No claim about the logic of a physical world follows from this census. The search principles in the detector module appear as propositions in equivalences.

A scan of the imports against the native lakefile at `75d6f8fd43a48dee6d7eae4b00db7198846c9764` found 1,238 project dependencies excluding toolchain Init. Their sources matched the cache checkout `b17b9d542c35fbc89c035da53dc1caa162f574a0`. The SHA-256 digest of sorted lines of the form module TAB repository-relative path TAB source SHA-256 LF was `c967c6d03f3046858094f2991cda910630f96b800173bd080d2e53a36c507f1b`. We built 93 missing objects, reused the other dependency objects, compiled each draft with one worker and replayed each draft with `leanchecker -v`. The inspection driver imports Lean separately. The drafts do not import Mathlib or Lean. These targeted checks do not constitute a cold project build, independent candidate acceptance, verification of the analytical estimates or paper release.

## Joint inspection

From the repository root with the native prerequisites built, use the existing E/F driver in a temporary directory outside the checkout. The driver validates hashes and draft import order before compiling. The inspection rejects unexpected axioms and compares the joint census.

```bash
set -eu
d=knowledge/reports/PAPER_H/local_global/joint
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

Copy the four scripts to a temporary directory. They require Python 3 with assertions enabled. The two numerical matrix controls require NumPy. The first control creates a 48-row CSV beside the script.

```bash
set -eu
tmp=$(mktemp -d)
cp knowledge/reports/PAPER_H/local_global/controls/*.py "$tmp/"
cd "$tmp"
python3 test_stern.py
python3 kollektiv.py
python3 eine_marke.py
python3 sampling.py
```

The [original rational control](../controls/test_stern.py) covers 1,154 triples in the main loop, with separate floating-point estimates. The [matrix calculation](../controls/kollektiv.py) checks 93 finite simplex geometries. The [single-label comparison](../controls/eine_marke.py) uses seven window pairs. The [additional rational check](../controls/sampling.py) covers 16,920 plane and stride combinations and 1,280 equal-energy pair comparisons. These are control calculations on finite models. They do not prove the full-carrier conclusions.
