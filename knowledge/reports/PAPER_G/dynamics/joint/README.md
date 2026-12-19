# Replaying the isolated Lean drafts

The [source list](sources.tsv) gives the build order and SHA-256 digests. The [joint result](result.json) counts all 1,436 declarations of the eight previous drafts plus eleven new ones, including private and generated constants. The new files contain 256 public and 21 private theorem declarations. The 915 additional declarations are not a count of theorems. Joint census totals are 748 without axioms, 89 with only `Quot.sound`, one with only `propext`, and 598 with both.

The isolated run used Lean 4.35.0 at repository base `8932a488320890b89753a7478fa28312c078131e`. A recursive source import scan against the lakefile found 1,176 project dependencies. Their source bytes matched the cache checkout `b17b9d542c35fbc89c035da53dc1caa162f574a0`. The SHA-256 digest of sorted lines of the form module TAB repository-relative path TAB source SHA-256 LF was `6d93dc4bdb2bd1600da69e8f60515febe5d49fe00f4a3e1e9182fb9774d29eb6`. We built 37 missing objects from the base, reused the other dependency objects, compiled each draft with Lean and replayed each draft with `leanchecker -v`. The joint driver then reproduced the same census in a second temporary build. Matching sources give a check on reuse. A cold rebuild of all imports and a full host build remain separate tests.

From the repository root with the native prerequisites built, reuse the existing E/F driver in a temporary directory outside the checkout. The driver validates the indexed hashes and draft import order, compiles all nineteen files and queries the union of their environments. The temporary inspection code imports Lean separately. None of the mathematical drafts imports it.

```bash
set -eu
d=knowledge/reports/PAPER_G/dynamics/joint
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
