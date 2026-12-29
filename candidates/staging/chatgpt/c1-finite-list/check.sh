#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
export LEAN_NUM_THREADS=1
modules=(C1NativeGap C1FiniteTests C1Omega C1RealModulus C1Polar C1Shift C1Global)
lean --version
lean --version | grep -q 'version 4.35.0,'
for m in "${modules[@]}"; do
    sha256sum "$m.lean"
    if grep -nE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b' "$m.lean"; then
        exit 1
    fi
    lean -j2 -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
    echo "compile $m exit=0"
done
for m in "${modules[@]}"; do
    leanchecker -v "$m"
    echo "kernel $m exit=0"
done
python3 - "$out" "${modules[@]}" <<'PY'
from pathlib import Path
import re
import subprocess
import sys

out = Path(sys.argv[1])
modules = sys.argv[2:]
totals = []
for native in (True, False):
    names = []
    for m in modules:
        if native != (m == 'C1NativeGap'):
            continue
        src = Path(m + '.lean').read_text(encoding='utf-8')
        ns, = re.findall(r'^namespace (\S+)$', src, re.M)
        names.extend(ns + '.' + n for n in re.findall(r'^(?:theorem|def) (\w+)', src, re.M))
    imp = 'C1NativeGap' if native else 'C1Global'
    probe = out / 'Probe.lean'
    probe.write_text('import ' + imp + '\n' + ''.join('#print axioms ' + n + '\n' for n in names),
                     encoding='utf-8')
    data = subprocess.run(['lean', '-j1', '-DwarningAsError=true', str(probe)],
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(data.stdout, end='', flush=True)
    data.check_returncode()
    rows = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
                      data.stdout, re.M)
    if sorted(names) != sorted(name for name, _ in rows) or not names:
        raise SystemExit('missing or duplicate declaration in axiom report')
    allowed = {'propext', 'Quot.sound'}
    if not native:
        allowed.add('Classical.choice')
    for name, axioms in rows:
        unexpected = (set(axioms.split(', ')) - {''}) - allowed
        if unexpected:
            raise SystemExit(f'{name} has unexpected dependencies {unexpected}')
    totals.append(len(names))
print(f'axioms native={totals[0]} comparison={totals[1]} unexpected=0')
print('PASS')
PY
