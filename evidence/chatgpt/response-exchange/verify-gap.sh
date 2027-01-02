set -eu
export LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$PWD"
sha256sum -c gapimports.sha256
for m in GapCheck Resonant Fresh; do
    lean -DwarningAsError=true -o "$m.olean" "$m.lean"
    leanchecker "$m"
done
for m in Gap Resonant Fresh; do
    lean -DwarningAsError=true "Audit$m.lean" >"$m.profiles"
    case "$m" in
        Gap) expected=22;;
        Resonant) expected=64;;
        Fresh) expected=30;;
    esac
    test "$(wc -l <"$m.profiles")" -eq "$expected"
    test "$(grep -Ec 'does not depend on any axioms$|depends on axioms: \[(propext, Quot.sound|propext|Quot.sound)\]$' "$m.profiles")" -eq "$expected"
    lean -DwarningAsError=true --run "Replay$m.lean" >"$m.replay"
done
grep -Fx 'GapCheck replayed 52/52' Gap.replay
grep -Fx 'Resonant replayed 119/119' Resonant.replay
grep -Fx 'Fresh replayed 77/77' Fresh.replay
python3 exact.py
python3 challenge.py
