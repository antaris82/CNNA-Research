set -eu
export LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$PWD"
echo '37fb559cedb1f4aa809e68c386f39a0d50d26b13a3731efadc295ca8f99d85de  PairCheck.lean' | sha256sum -c -
for m in Powered Source Joint PairCheck Wave; do
    lean -DwarningAsError=true -o "$m.olean" "$m.lean"
done
leanchecker Wave
lean -DwarningAsError=true AuditWave.lean >wave.profiles
test "$(wc -l <wave.profiles)" -eq 67
test "$(grep -Ec 'does not depend on any axioms$|depends on axioms: \[(propext, Quot.sound|propext|Quot.sound)\]$' wave.profiles)" -eq 67
lean -DwarningAsError=true --run ReplayWave.lean >wave.replay
grep -Fx 'Wave replayed 104/104' wave.replay
python3 checks.py
python3 mutate.py
