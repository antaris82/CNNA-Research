set -eu
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for m in constant passive omitted; do
    case "$m" in
        constant) expr='s/(a,line) (val p (a,atom) o x)/(a,line) 𝟙/' ;;
        passive) expr='s/spin p (a,heat) (a,atom) 𝟙/spin p (a,heat) (a,atom) 𝟘/' ;;
        omitted) expr='s/single p true (single p false x)/single p true (single p true x)/' ;;
    esac
    sed "$expr" Powered.lean >"$d/$m.lean"
    if cmp -s Powered.lean "$d/$m.lean"; then exit 1; fi
    if lean "$d/$m.lean" >"$d/$m.log" 2>&1; then exit 1; fi
    grep -m1 'error:' "$d/$m.log"
done
