# Replaying the isolated Lean drafts

The [source list](sources.tsv) gives the build order and SHA-256 digests. The [joint result](result.json) counts all 1,879 declarations in nineteen Paper G drafts and five Paper H drafts, including generated and private constants. The 443 additional constants are not a theorem count. There are 1,038 without axioms, 98 with only `Quot.sound`, one with only `propext`, and 742 with both.

An import scan of these sources against the lakefile at `b958a992e8235a604a8268c74121b111e19ee896` found 1,190 project dependencies, excluding toolchain `Init`. Their source bytes matched the cache checkout `b17b9d542c35fbc89c035da53dc1caa162f574a0`. The SHA-256 digest of sorted lines of the form module TAB repository-relative path TAB source SHA-256 LF was `5e78f7986f2a1ca30b5758828817c5b12722310683d1d0b021ab77fcd94a92cc`. We built 51 missing objects from the pin, reused the other dependency objects, compiled each draft with Lean 4.35.0 and replayed each draft with `leanchecker -v`. The joint driver reproduced the same census in a second temporary build. Matching sources check reuse. These tests do not constitute a cold build, Mathlib replay, full host build, independent candidate review or certification of the analytical chapters.

From the repository root with the native prerequisites built, reuse the existing E/F driver in a temporary directory outside the checkout. The driver validates the indexed hashes and draft import order, compiles all twenty-four files and queries the union of their environments. The temporary inspection code imports Lean separately. None of the mathematical drafts imports it.

```bash
set -eu
d=knowledge/reports/PAPER_H/joint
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
