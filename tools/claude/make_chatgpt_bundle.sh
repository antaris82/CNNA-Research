#!/usr/bin/env bash
# Claude-run incremental recovery bundle for ChatGPT's Library (CNNA-Research).
# Usage (bash only, any working directory):
#   export PRE=c3bf39b78abac582d904b267ee33eee134f1da77   # main of the last verified ChatGPT bundle
#   bash tools/claude/make_chatgpt_bundle.sh
# Optional: SRC=<repository URL or path> (default: the GitHub repository).
#
# Fail-closed: every check is a command whose failure stops the script (set -euo
# pipefail). DELIVER and SHA256SUMS appear only after the import test passed:
#   - PRE exists and is an ancestor of the mirrored main;
#   - the bundle (if any) verifies in a repository holding only the history of PRE
#     (fetched with --no-tags, so no tag object is imported behind the bundle's back);
#   - refs omitted by `--not PRE` (tips already contained in PRE) are recreated
#     from the manifest; a missing object stops the script;
#   - the imported ref set equals the manifest exactly (no missing, extra or
#     differing ref);
#   - imported main and its tree equal the mirrored main and tree;
#   - git fsck --full --strict passes.
# A bundle is built whenever any object (commit, tree, blob or annotated tag)
# reachable from a branch or tag is not reachable from PRE. Only if there is no
# such object (git would refuse an empty bundle) the script takes the
# manifest-only path: no bundle, all refs recreated from the manifest.
# File names carry main and the first 8 hex of the ref manifest's SHA-256, so two
# snapshots with the same main but different refs get different names.
# The result binds the mirror snapshot taken by this run; whether the remote has
# moved since is a separate check. PR refs (refs/pull) are not included.
set -euo pipefail
export LC_ALL=C
: "${PRE:?set PRE to the full SHA of main in the last verified ChatGPT bundle}"
SRC=${SRC:-https://github.com/antaris82/CNNA-Research}
[[ $PRE =~ ^[0-9a-f]{40}$ ]] || { echo "PRE must be a full 40-hex SHA" >&2; exit 2; }

# Absolute paths throughout: `git -C DIR` resolves relative paths inside DIR.
W=$(mktemp -d)
git clone -q --mirror "$SRC" "$W/mirror.git"
git -C "$W/mirror.git" cat-file -e "$PRE^{commit}"
MAIN=$(git -C "$W/mirror.git" rev-parse --verify refs/heads/main)
TREE=$(git -C "$W/mirror.git" rev-parse --verify "$MAIN^{tree}")
git -C "$W/mirror.git" merge-base --is-ancestor "$PRE" "$MAIN"
git -C "$W/mirror.git" for-each-ref --format='%(objectname) %(refname)' refs/heads refs/tags | sort > "$W/refs.tmp"
ID=${MAIN:0:7}-$(sha256sum "$W/refs.tmp" | cut -c1-8)
REFS="$W/REFS-$ID.txt"
OMIT="$W/REFS-not-in-bundle-$ID.txt"
mv "$W/refs.tmp" "$REFS"

# Import test repository: only the history of PRE.
git init -q "$W/imp"
git -C "$W/imp" fetch -q --no-tags "$W/mirror.git" "$PRE:refs/heads/prereq"

# Objects, not only commits: a new annotated tag on an old commit is a new object.
git -C "$W/mirror.git" rev-list --objects --branches --tags --not "$PRE" > "$W/new-objects.txt"
B=""
if [[ -s "$W/new-objects.txt" ]]; then
  B="$W/CNNA-Research-inc-$ID-from-${PRE:0:7}.bundle"
  git -C "$W/mirror.git" bundle create "$B" --branches --tags --not "$PRE"
  git -C "$W/imp" bundle verify -q "$B"
  git -C "$W/imp" fetch -q --no-tags "$B" '+refs/*:refs/staging/*'
  git bundle list-heads "$B" | sort | comm -13 - "$REFS" > "$OMIT"
else
  cp "$REFS" "$OMIT"   # manifest-only: every tip is already contained in PRE
fi
while read -r sha ref; do
  git -C "$W/imp" update-ref "refs/staging/${ref#refs/}" "$sha"
done < "$OMIT"

git -C "$W/imp" for-each-ref --format='%(objectname) %(refname)' refs/staging \
  | sed 's@ refs/staging/@ refs/@' | sort > "$W/REFS-imported-$ID.txt"
diff -u "$REFS" "$W/REFS-imported-$ID.txt"
test "$(git -C "$W/imp" rev-parse --verify refs/staging/heads/main)" = "$MAIN"
test "$(git -C "$W/imp" rev-parse --verify 'refs/staging/heads/main^{tree}')" = "$TREE"
git -C "$W/imp" fsck --full --strict

cd "$W"
sha256sum ${B:+"$(basename "$B")"} "REFS-$ID.txt" "REFS-not-in-bundle-$ID.txt" > SHA256SUMS
cat SHA256SUMS
BN="none (manifest-only)"
[[ -z $B ]] || BN=$(basename "$B")
echo "DELIVER dir=$W pre=$PRE main=$MAIN tree=$TREE bundle=$BN"
