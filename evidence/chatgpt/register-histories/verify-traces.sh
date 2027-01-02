set -eu
export LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$PWD"
echo 'adb9f86af138dc54acb45092968373aa73a781d96fccb53c0d053a03b6b1c98d  RegisterCheck.lean' | sha256sum -c -
bash verify.sh
for m in RegisterCheck Traces; do
    lean -DwarningAsError=true -o "$m.olean" "$m.lean"
    leanchecker "$m"
done
lean -DwarningAsError=true AuditTraces.lean >traces.profiles
test "$(wc -l <traces.profiles)" -eq 71
test "$(grep -Ec 'does not depend on any axioms$|depends on axioms: \[(propext, Quot.sound|propext|Quot.sound)\]$' traces.profiles)" -eq 71
lean -DwarningAsError=true --run ReplayTraces.lean >traces.replay
grep -Fx 'Traces replayed 125/125' traces.replay
python3 controls.py
python3 mutations.py
