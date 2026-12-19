"""Reproduce the CL-115–126 draft checks with the repository's native Lean environment."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
MANIFEST = json.loads((HERE / 'manifest.json').read_text(encoding='utf-8'))


def require(condition, label):
    if not condition:
        raise SystemExit(f'Check failed for {label}')


def run(argv, folder, env):
    result = subprocess.run(argv, cwd=folder, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if result.returncode or b'warning:' in result.stdout or b'error:' in result.stdout:
        sys.stderr.buffer.write(result.stdout)
        raise SystemExit(f'Failure or diagnostics from {argv!r}')
    return result.stdout


def main():
    drafts = {}
    controls = []
    imports = set()
    for entry in MANIFEST['files']:
        path = BASE / entry['path']
        require(path.resolve().is_relative_to(BASE), entry['path'])
        require(hashlib.sha256(path.read_bytes()).hexdigest() == entry['sha256'], path)
        if path.suffix == '.lean':
            require(path.stem not in drafts, path)
            drafts[path.stem] = path
            imports.update(entry['imports'])
            source = path.read_text(encoding='utf-8')
            require(re.findall(r'^import (\S+)', source, re.M) == entry['imports'], path)
            require(len(re.findall('^theorem ', source, re.M)) == entry['theorems'], path)
        elif path.suffix == '.py' and 'control' in path.name:
            controls.append(path)
    require(len(drafts) == 13 and len(controls) == 4, 'inventory')
    if sys.argv[1:] == ['--build-imports']:
        subprocess.run(['lake', 'build', *('+' + s for s in sorted(imports))], check=True)
        return
    require(not sys.argv[1:], 'options')
    env = os.environ.copy()
    require(('version ' + MANIFEST['lean'] + ',').encode() in run(['lean', '--version'], HERE, env),
            'Lean toolchain')
    env['LEAN_PATH'] = os.pathsep.join(str(Path(p).resolve()) for p in
                                      env.get('LEAN_PATH', '').split(os.pathsep) if p)
    with tempfile.TemporaryDirectory(prefix='cnna-115-126-') as name:
        tmp = Path(name)
        env['LEAN_PATH'] = name + os.pathsep + env['LEAN_PATH']
        logs = []
        for mod, src in sorted(drafts.items()):
            shutil.copyfile(src, tmp / src.name)
            run(['lean', '-j2', '-o', mod + '.olean', src.name], tmp, env)
            logs.append(run(['leanchecker', '-v', mod], tmp, env))
            print('Kernel replay passed', mod, flush=True)
        require(b''.join(logs) == (HERE / 'leanchecker.log').read_bytes(), 'leanchecker log')
        shutil.copyfile(HERE / 'HandoffAudit.lean.txt', tmp / 'HandoffAudit.lean')
        observed = run(['lean', '-j2', 'HandoffAudit.lean'], tmp, env)
        require(observed == (HERE / 'axioms.tsv').read_bytes(), 'joint axiom inventory')
        modules = {s.split('\t', 1)[0] for s in observed.decode().splitlines()[1:]}
        require(modules == set(drafts), 'all modules covered')
        print('Joint constant inventory reproduced', flush=True)
        for src in controls:
            out = run([sys.executable, '-I', '-B', str(src)], tmp, env)
            if src.name == 'exact_control.py':
                expected = json.loads((src.parent / 'results.json').read_text())['counts']
                require(json.loads(out) == expected, src.name)
            else:
                require(out == (src.parent / 'controls.log').read_bytes(), src.name)
            print('Control reproduced', src.relative_to(BASE), flush=True)


if __name__ == '__main__':
    main()
