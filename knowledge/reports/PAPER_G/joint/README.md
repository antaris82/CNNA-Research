# Replaying the isolated Lean drafts

The [source list](sources.tsv) gives the build order and SHA-256 digests. The [joint result](result.json) counts all 521 declarations, including private and generated constants. The eight source files contain 145 public theorem declarations and six private theorems. This is a source count, separate from the number of mathematical claims. The joint census records 260 declarations without axioms, 73 with only `Quot.sound` and 188 with `propext` and `Quot.sound`.

The isolated run used Lean 4.35.0 at repository base `787a63622f4aa3d77fc100022eed3864adac1792`. A recursive source import scan against the lakefile found 1,149 project dependencies. Their source bytes matched the cache checkout `b17b9d542c35fbc89c035da53dc1caa162f574a0`. The SHA-256 digest of sorted lines of the form module TAB repository-relative path TAB source SHA-256 LF was `accb53420c91ed3db2b0bd4f81cb687840f2387e6dbfceaf132406984746016a`. We built 36 missing objects from the base, reused the other dependency objects, compiled each draft with Lean and replayed each draft with `leanchecker -v`. The joint driver then reproduced the same census in a second temporary build. Matching sources give a check on reuse. A cold rebuild of all imports and a full host build remain separate tests.

From the repository root with the native prerequisites built, reuse the existing E/F driver in a temporary directory outside the checkout. The driver validates the indexed hashes and draft import order, compiles all eight files and queries the union of their environments. The temporary inspection code imports Lean separately. None of the mathematical drafts imports it.

```bash
set -eu
d=knowledge/reports/PAPER_G/joint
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
