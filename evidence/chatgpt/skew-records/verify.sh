set -eu
export LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$PWD"
echo '612d2c294a9937ce71dc45b9f8cee8be3b3fc21b9332a6df5efa1764ba295b7b  PairCheck.lean' | sha256sum -c -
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
