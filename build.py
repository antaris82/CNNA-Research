#!/usr/bin/env python3
"""Build the native CNNA working tree; optionally replay the axiom and comparison checks."""
import argparse
import csv
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import sqlite3
import subprocess
import sys
import tempfile
import shutil
import tomllib
from knowledge import config_migrations

ROOT = Path(__file__).resolve().parent
KB = ROOT / 'knowledge'
COMP = ROOT / 'CONTINUUM_RESEARCH/MATHLIB_BRIDGE'
EXPORTER = ROOT / 'tools/export/ExportDeps_All.lean'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def config(path):
    with (path / 'lakefile.toml').open('rb') as f:
        return tomllib.load(f)


def inventory(conf, base, native):
    modules = {}
    for lib in conf['lean_lib']:
        src = base / lib.get('srcDir', '.')
        for g in lib['globs']:
            if g.endswith('.+') and not native:
                prefix = g[:-2]
                directory = src / prefix.replace('.', '/')
                require(directory.is_dir(), f'missing comparison source directory {directory}')
                entries = [(p.relative_to(src).as_posix()[:-5].replace('/', '.'), p)
                           for p in directory.rglob('*.lean')]
            else:
                require(re.fullmatch(r'[A-Za-z_][\w.]*', g), f'unsupported glob {g}')
                entries = [(g, src / (g.replace('.', '/') + '.lean'))]
            for name, path in entries:
                require(name not in modules, f'duplicate module {name}')
                require(path.is_file(), f'missing module source {path}')
                modules[name] = path
    names = [l['name'] for l in conf['lean_lib']]
    require(len(names) == len(set(names)), 'duplicate Lake library')
    require(set(conf['defaultTargets']) <= set(names), 'unknown default target')
    require(bool(modules), 'empty module inventory')
    return modules


def layer_check(modules):
    # Same physical-source distinction as the prior R21 boundary check.
    src = {n: p.relative_to(ROOT).as_posix() for n, p in modules.items()}
    local = {n for n, s in src.items() if (n.startswith('LocalStar.') and not s.startswith('Foundation/')) or s.startswith(('LocalStars/', 'LocalStar/'))}
    primitive = {n for n, s in src.items() if s.startswith('GlobalOmega/')}
    foundation = {n for n, s in src.items() if s.startswith('Foundation/')}
    bridges = {n for n, s in src.items() if s.startswith('Interfaces/')}
    require(all((local, primitive, foundation, bridges)), 'required native layers missing')
    require(not (local & primitive or local & bridges or primitive & bridges), 'overlapping layer assignment')
    require(all(s.startswith(('Interfaces/LocalGlobalBridge/', 'GlobalOmega/')) for n,s in src.items() if n.startswith('Rootless_Global.')), 'rootless module outside native global or bridge layer')
    edges = {}
    for n, p in modules.items():
        imps = set(re.findall(r'^(?:public\s+|private\s+)?import\s+([A-Za-z_][\w.]*)\b', p.read_text(), re.M))
        require(not imps - modules.keys() - {'Lean', 'Init'}, f'{n}: unmapped imports {sorted(imps - modules.keys() - {"Lean", "Init"})}')
        edges[n] = imps & modules.keys()
    cache, visiting = {}, set()
    def reach(n):
        if n in cache:
            return cache[n]
        require(n not in visiting, f'import cycle at {n}')
        visiting.add(n)
        result = {n}
        for d in edges[n]:
            result.update(reach(d))
        visiting.remove(n)
        cache[n] = result
        return result
    for n in modules:
        r = reach(n)
        bad = ((primitive | bridges) if n in local else (local | bridges) if n in primitive else (local | primitive | bridges) if n in foundation else set()) & r
        require(not bad, f'layer violation {n}: {sorted(bad)[:12]}')
        require(not (n.startswith('Rootless_Global.') and n not in bridges and r & local and r & primitive), f'mixed global module outside bridge {n}')
    print(f'PASS static native import/layer check: {len(modules)} modules', flush=True)


def baseline_check(native, comparison):
    base = json.loads((KB / 'BASELINE.json').read_text())
    # The Git catalogue is the immutable author snapshot; the local SQLite
    # projection includes concurrent reviewer events and is not that snapshot.
    with tempfile.TemporaryDirectory() as td:
        snapshot = Path(td) / 'catalogue.sqlite'
        compressed = KB / 'catalogue.sqlite.gz'
        require(digest(compressed) == base['catalogue_gzip_sha256'], 'compressed catalogue mismatch')
        with gzip.open(compressed, 'rb') as f, snapshot.open('wb') as g:
            shutil.copyfileobj(f, g)
        require(digest(snapshot) == base['database_sha256'], 'catalogue snapshot mismatch')
        with sqlite3.connect(snapshot) as db:
            require(db.execute('PRAGMA integrity_check').fetchone() == ('ok',), 'SQLite integrity failure')
            # Keep the compressed base immutable; source updates are canonical
            # author deltas. Check the replayed inventory, not stale base rows.
            sys.path.insert(0,str(KB))
            try:
                import review
                review.apply_catalogue(db)
            finally:
                sys.path.pop(0)
            require(db.execute('PRAGMA integrity_check').fetchone() == ('ok',), 'projected SQLite integrity failure')
            rows = db.execute('SELECT layer,module,path,source_sha256 FROM module_queue').fetchall()
            expected = {(layer, n): p for layer, mm in [('native', native), ('comparison', comparison)] for n,p in mm.items()}
            require(len(rows) == len(expected) and {(l,n) for l,n,_,_ in rows} == set(expected), 'catalogue/module registration mismatch')
            for l,n,p,h in rows:
                require(expected[l,n].relative_to(ROOT).as_posix() == p, f'path mismatch: {n}')
                require(digest(ROOT/p) == h, f'source hash mismatch: {p}')
    for p,h in config_migrations.active_hashes(ROOT,base).items():
        require(digest(ROOT/p) == h, f'configuration changed without valid additive migration: {p}')
    for n, meta in base['host_exports'].items():
        p = KB / 'host0206' / n
        require(digest(p) == meta['sha256_gzip'], f'compressed export mismatch: {n}')
        with gzip.open(p, 'rb') as f:
            h = hashlib.file_digest(f, 'sha256').hexdigest()
        require(h == meta['sha256_uncompressed'], f'host export hash mismatch: {n}')
    print(f'PASS archived-baseline identity: {len(native)} native and {len(comparison)} comparison modules; catalogue and current host exports', flush=True)


def run(cmd, cwd=ROOT, outfile=None):
    print('+', ' '.join(map(str, cmd)), flush=True)
    if outfile is None:
        bad = False
        with subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, bufsize=1) as proc:
            for line in proc.stdout:
                print(line, end='', flush=True)
                if re.search(r'(^error[:(]|declaration uses.*sorry|sorryAx)', line, re.I):
                    bad = True
            rc = proc.wait()
        require(rc == 0 and not bad, f'build command failed or emitted a forbidden diagnostic: {cmd}, exit={rc}')
    else:
        with outfile.open('w') as f:
            subprocess.run(cmd, cwd=cwd, stdout=f, stderr=subprocess.STDOUT, check=True)


def audit(native):
    # Keep the confirmed exporter's load order. When registrations change,
    # regenerate only the import/membership header; preserve its checker.
    text = EXPORTER.read_text()
    marker = 'def exportProjectModules : Array Name := #['
    start = text.index(marker)
    stop = text.index('\n]', start) + 2
    old = set(re.findall(r'`([\w.]+)', text[start:stop]))
    if old == set(native):
        probe = EXPORTER
    else:
        header = text[:start]
        header = re.sub(r'^import (\S+)\s*$', lambda m:m.group(0) if m.group(1) == 'Lean' or m.group(1) in native else '', header, flags=re.M)
        # Import every new registration; previously imported modules remain ordered.
        prefix = '\n'.join('import '+n for n in sorted(set(native)-old))
        if prefix:
            first = header.index('open Lean Meta Elab Command')
            header = header[:first] + prefix + '\n' + header[first:]
        replacement = marker+'\n'+''.join('  `'+n+',\n' for n in sorted(native))+']'
        probe = ROOT/'.lake'/'ResearchAuditCurrent.lean'
        probe.parent.mkdir(exist_ok=True)
        probe.write_text(header+replacement+text[stop:])
    output = ROOT/'.lake'/'research-environment.tsv'
    output.parent.mkdir(exist_ok=True)
    # The 2499-entry module array literal exceeds the default maxRecDepth (host run 2026-12-13).
    run(['lake','env','lean','-DmaxRecDepth=20000',str(probe)], outfile=output)
    expected_header='record\tname\tkind\tmodule\tinternal\tlevelParams\ttypeHash\tvalueHash\ttypeDeps\tvalueDeps\tallTypeDeps\tallValueDeps'
    mods, constants = set(), set()
    headers = 0
    thms = values = 0
    summaries = []
    with output.open() as f:
        for line in f:
            line=line.rstrip('\n')
            if line == expected_header: headers += 1
            if line.startswith('FULL PROJECT AXIOMS PASS:'): summaries.append(line)
            if re.search(r'(^error[:(]|declaration uses.*sorry|sorryAx)',line,re.I):
                raise RuntimeError('forbidden diagnostic in audit: '+line[:200])
            if not line.startswith(('C\t','M\t')): continue
            row=line.split('\t');require(len(row)==12,'malformed audit row')
            k,n,kind,m=row[:4];require(m in native,'unexpected module '+m)
            if k=='M':
                require(n==m and m not in mods,'duplicate/malformed module row '+m);mods.add(m)
            else:
                require(n not in constants,'duplicate constant '+n);constants.add(n)
                if kind=='theorem': thms+=1;values+=bool(row[11].strip())
    require(headers==1 and mods==set(native) and constants and thms and values and len(summaries)==1,'incomplete axiom/environment export; inspect '+str(output))
    print(summaries[0]);print(f'PASS environment coverage: {len(mods)} modules, {len(constants)} constants; {output}')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--verify-only',action='store_true',help='check original slim baseline hashes and static architecture; no Lean execution')
    p.add_argument('--axioms',action='store_true',help='also run the full transitive native axiom/environment export (resource intensive)')
    p.add_argument('--comparison',action='store_true',help='also build the separate pinned Mathlib comparison package')
    a=p.parse_args()
    nc, cc=config(ROOT),config(COMP)
    native,comparison=inventory(nc,ROOT,True),inventory(cc,COMP,False)
    layer_check(native)
    if a.verify_only:
        require(not (a.axioms or a.comparison),'--verify-only cannot be combined with build flags')
        baseline_check(native,comparison)
        print('STATIC PASS ONLY — no kernel replay')
        return
    version=subprocess.check_output(['lean','--version'],cwd=ROOT,text=True).strip()
    target=(ROOT/'lean-toolchain').read_text().strip().split(':v')[-1]
    require(re.search(r'\bversion '+re.escape(target)+r'\b',version),f'wrong Lean version: {version}; expected {target}')
    print(version)
    run(['lake','build'])
    default=set(nc['defaultTargets'])
    for lib in nc['lean_lib']:
        if lib['name'] not in default: run(['lake','build',lib['name']])
    run(['lake','check'])
    if a.axioms: audit(native)
    if a.comparison:
        # Use the preserved manifest; never silently update pinned versions.
        run(['lake','build'],cwd=COMP)
        run(['lake','check'],cwd=COMP)
    print('BUILD PASS for requested targets only; not a historical release gate or physical validation')

if __name__=='__main__':
    try: main()
    except (RuntimeError, ValueError, OSError, subprocess.CalledProcessError) as e:
        print(f'STOP: {e}',file=sys.stderr);sys.exit(1)
