set -eu
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lean --version | grep -F 'version 4.35.0'
sha256sum -c outlet.sha256
for name in Drain Outlet Residual; do
    case "$name" in
        Drain) module=DrainCheck; named=10; total=39;;
        Outlet) module=Outlet; named=47; total=109;;
        Residual) module=Residual; named=5; total=39;;
    esac
    lean -j4 -DwarningAsError=true -o "$module.olean" "$module.lean"
    leanchecker "$module"
    lean -DwarningAsError=true "Audit$name.lean" >"$name.profiles"
    test "$(wc -l <"$name.profiles")" -eq "$named"
    test "$(grep -Ec 'does not depend on any axioms$|depends on axioms: \[(propext, Quot.sound|propext|Quot.sound)\]$' "$name.profiles")" -eq "$named"
    lean -DwarningAsError=true --run "Replay$name.lean" >"$name.replay"
    grep -Fx "$module replayed $total/$total" "$name.replay"
done
python3 outlet_controls.py
