set -eu
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for m in missing wrongdrive early; do
    case "$m" in
        missing) expr='/^theorem classification/,/^theorem darkPort/s/k = 𝟘 ∨ k\*k = 𝟙/k = 𝟘 ∧ k*k = 𝟙/; /^theorem darkPort/,$d' ;;
        wrongdrive) expr='s/spin p (a,cell) (a,line) ((d a).drive/spin p (a,cell) (a,line) ((d a).optical/; /^theorem incomingOne/,$d' ;;
        early) expr='/def arrival/,/def ray/s/true => i2/true => i1/; /^theorem window/,$d' ;;
    esac
    sed "$expr" Source.lean >"$d/$m.lean"
    if test "$m" = early; then
        echo 'example : arrival true = i2 := by rfl' >>"$d/$m.lean"
    fi
    echo 'end CNNA.Source' >>"$d/$m.lean"
    if lean "$d/$m.lean" >"$d/$m.log" 2>&1;then exit 1;fi
    grep -m1 'error:' "$d/$m.log"
done
