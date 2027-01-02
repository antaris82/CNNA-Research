set -eu
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for m in creation omitted pair; do
    case "$m" in
      creation) edit='/^def left /s/(matter,b)/(loaded,b)/; /^def seed /,$d' ;;
      omitted) edit='/^def sweep /,/^def applyFour /s/(g loaded)/(g light)/; /^theorem iso /,$d' ;;
      pair) edit='/^theorem noDouble /,/^def optical /{s/(single p t)/(two p t)/;s/pureSeed p (light,empty)/pureSeed p (light,light)/;}; /^def optical /,$d' ;;
    esac
    sed "$edit" Joint.lean >"$d/$m.lean"
    echo 'end CNNA.Joint' >>"$d/$m.lean"
    if lean "$d/$m.lean" >"$d/$m.log" 2>&1; then exit 1;fi
    grep -m1 'error:' "$d/$m.log"
done
