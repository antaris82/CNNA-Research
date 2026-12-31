set -eu
mkdir -p out
export LEAN_PATH="$PWD/out:$LEAN_PATH"
lean -DwarningAsError=true -o out/GroupOutlet.olean GroupOutlet.lean
echo 'import GroupOutlet' > out/Audit.lean
awk '/^(def|theorem|structure) /{print "#print axioms CNNA.GroupOutlet."$2}' GroupOutlet.lean >> out/Audit.lean
lean out/Audit.lean > axioms.log
test "$(wc -l < axioms.log)" = 31
if grep -Ev "depends on axioms: \[(propext, )?Quot.sound\]$" axioms.log; then exit 1; fi
lean --run Replay.lean
