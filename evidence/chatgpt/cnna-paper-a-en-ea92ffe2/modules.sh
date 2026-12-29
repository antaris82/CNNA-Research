#!/usr/bin/env bash
set -euo pipefail
out="$1"
for m in HaarSieveProduct HaarSieveInterval PaperA_TwoAngles PaperA_Complements PaperA_D1 BridgeAE PaperA_Screen PaperA_Transport PaperA_Handedness
do
    [ "$#" = 1 ] || [[ " $* " == *" $m "* ]] || continue
    lean -DwarningAsError=true -o "$m.olean" "$m.lean" > "$out/$m.log" 2>&1 || { cat "$out/$m.log"; exit 1; }
    leanchecker --verbose "$m" >> "$out/$m.log" 2>&1
    grep -F "replaying $m" "$out/$m.log"
    echo "PASS $m" >> "$out/$m.log"
done
