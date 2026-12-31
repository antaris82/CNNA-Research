set -eu
mkdir -p out
sed 's/(absR x + -x)/(absR x + x)/' GroupOutlet.lean > out/Broken.lean
if lean out/Broken.lean > out/negative.log 2>&1; then exit 1; fi
grep -m1 'error:' out/negative.log
sed 's/(balanced : ∀ k, (s k).refLevel = 𝟘)/(balanced : ∀ k, (s k).refLevel = 𝟙)/' GroupOutlet.lean > out/Broken.lean
if lean out/Broken.lean > out/offset.log 2>&1; then exit 1; fi
grep -m1 'error:' out/offset.log
