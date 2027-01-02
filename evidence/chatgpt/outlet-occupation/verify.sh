set -eu
export LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$PWD"
sha256sum -c imports.sha256
for m in CountCheck Occupation; do
    lean -DwarningAsError=true -o "$m.olean" "$m.lean"
    leanchecker "$m"
done
for m in Count Occupation; do
    lean -DwarningAsError=true "Audit$m.lean" >"$m.profiles"
    expected=26
    if test "$m" = Occupation; then expected=60; fi
    test "$(wc -l <"$m.profiles")" -eq "$expected"
    test "$(grep -Ec 'does not depend on any axioms$|depends on axioms: \[(propext, Quot.sound|propext|Quot.sound)\]$' "$m.profiles")" -eq "$expected"
    lean -DwarningAsError=true --run "Replay$m.lean" >"$m.replay"
done
grep -Fx 'CountCheck replayed 67/67' Count.replay
grep -Fx 'Occupation replayed 120/120' Occupation.replay
python3 checks.py
python3 mutations.py
