# Replaying the isolated Lean drafts

The [source list](sources.tsv) gives the build order and SHA-256 digests. The [joint result](result.json) counts all 171 declarations of the four drafts. There are 32 explicit theorem statements across the four files. The declaration count includes definitions and generated constants. Of the 171 declarations, 135 use no axioms and 36 use only `propext` and `Quot.sound` together.

An import scan of these sources against the lakefile at `2361ca5bdaed15169aca0bb09370219620d48826` found 1,136 project dependencies, excluding toolchain `Init`. Their source bytes matched the cache checkout `b17b9d542c35fbc89c035da53dc1caa162f574a0`. The SHA-256 digest of sorted lines of the form module TAB repository-relative path TAB source SHA-256 LF was `c16650df0f5d5d8f39d745dbffcea42b3260b6f6dbbf33cad730293784376cf1`. We built 14 missing objects from this base, reused the other dependency objects, compiled each draft with Lean 4.35.0 and replayed each draft with `leanchecker -v`. The joint driver reproduced the same census in a second temporary build. Matching sources check reuse. These tests do not constitute a cold build, Mathlib replay, full host build, independent candidate review or certification of the analytical chapters.

From the repository root with the native prerequisites built, reuse the existing E/F driver in a temporary directory outside the checkout. The driver validates the indexed hashes and draft import order, compiles all four files and queries the union of their environments. The temporary inspection code imports Lean separately. None of the mathematical drafts imports it.

```bash
set -eu
d=knowledge/reports/PAPER_H/order/joint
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
