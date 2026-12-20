"""Fail-closed replay of owner-authorized, strictly additive native registrations.

Historical baseline and native kernel identity context are immutable. Git object
comparisons and host evidence are static checks, never a new Lean execution.
"""
import csv
import gzip
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import re
import subprocess
import tomllib

LAKE = 'lakefile.toml'
EXPORTER = 'tools/export/ExportDeps_All.lean'
MIGRATIONS = 'knowledge/config_migrations'
HEADER = 'record\tname\tkind\tmodule\tinternal\tlevelParams\ttypeHash\tvalueHash\ttypeDeps\tvalueDeps\tallTypeDeps\tallValueDeps'
MODULE = r'[A-Za-z_][A-Za-z0-9_.]*'
ARRAY_START = 'def exportProjectModules : Array Name := #['
AXIOM_SUMMARY = r'SCOPED PROJECT AXIOMS PASS: (\d+) non-audit constants; 0 audit constants; 0 audit constants with Classical.choice'
FILES = {'PREPARATION.json', 'EnvironmentScoped.lean', 'environment.tsv',
         'targeted_build.log', 'endpoint_probe.log', 'RUN.json'}


def require(ok, msg):
    if not ok:
        raise ValueError('configuration migration: '+msg)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(path):
    return sha(path.read_bytes())


def git(root, *args):
    try:
        return subprocess.check_output(['git', '-C', str(root), *args], stderr=subprocess.PIPE)
    except (OSError, subprocess.CalledProcessError) as e:
        raise ValueError('configuration migration: required Git object unavailable: '+' '.join(args)) from e


def blob(root, commit, path):
    return git(root, 'show', commit+':'+path)


def tree(root, commit):
    out = {}
    for row in git(root, 'ls-tree', '-r', '-z', commit).split(b'\0'):
        if not row:
            continue
        meta, name = row.split(b'\t', 1)
        out[name.decode()] = meta.decode()
    return out


def module_paths(conf):
    paths = {}
    for lib in conf['lean_lib']:
        for name in lib['globs']:
            require(re.fullmatch(MODULE, name) is not None, 'unsupported native glob: '+name)
            require(name not in paths, 'duplicate module: '+name)
            path = Path(lib.get('srcDir', '.')) / (name.replace('.', '/')+'.lean')
            require(not path.is_absolute() and '..' not in path.parts, 'unsafe module path')
            paths[name] = path.as_posix()
    require(len(set(paths.values())) == len(paths), 'duplicate module path')
    return paths


def lake_additions(old, new):
    a, b = tomllib.loads(old), tomllib.loads(new)
    before, after = module_paths(a), module_paths(b)
    al, bl = a.pop('lean_lib'), b.pop('lean_lib')
    require(a == b and len(al) == len(bl), 'Lake package/library settings changed')
    for x, y in zip(al, bl):
        gx, gy = x.pop('globs'), y.pop('globs')
        require(x == y and gy[:len(gx)] == gx, 'existing library/glob changed or reordered')
    require(all(after.get(n) == p for n,p in before.items()), 'old native module mapping changed')
    # Preserve the actual file, not just its parsed semantics: only append quoted
    # names inside existing one-line glob lists, keeping all other bytes.
    ol, nl = old.splitlines(keepends=True), new.splitlines(keepends=True)
    require(len(ol) == len(nl), 'Lake layout changed')
    for x, y in zip(ol, nl):
        if x == y:
            continue
        require(x.startswith('globs = [') and x.rstrip('\r\n').endswith(']'), 'non-glob Lake line changed')
        tail = x[len(x.rstrip('\r\n')):]
        prefix = x.rstrip('\r\n')[:-1]
        require(y.startswith(prefix) and y.endswith(']'+tail)
                and re.fullmatch(r'(?:,\s*"'+MODULE+r'")+', y[len(prefix):-(1+len(tail))]) is not None,
                'Lake glob change is not an exact suffix append')
    added = {n:p for n,p in after.items() if n not in before}
    require(bool(added), 'empty native registration extension')
    return before, added


def exporter_additions(old, new, added):
    imports = list(re.finditer(r'^import ('+MODULE+r')\n', old, re.M))
    require(imports and len({m[1] for m in imports}) == len(imports), 'invalid original imports')
    new_imports = re.findall(r'^import ('+MODULE+r')\n', new, re.M)
    old_imports = [m[1] for m in imports]
    require(new_imports[:len(old_imports)] == old_imports, 'old exporter import order changed')
    suffix = new_imports[len(old_imports):]
    require(len(suffix) == len(set(suffix)) and set(suffix) == set(added), 'exporter import additions differ from Lake')
    pos = imports[-1].end()
    reconstructed = old[:pos]+''.join('import '+n+'\n' for n in suffix)+old[pos:]
    def parts(s):
        require(s.count(ARRAY_START) == 1, 'canonical module array missing/ambiguous')
        start = s.index(ARRAY_START)+len(ARRAY_START)
        stop = s.index('\n]', start)
        raw = s[start:stop]
        lines=raw.split('\n')
        require(lines[0]=='' and len(lines)>1 and bool(lines[-1])
                and all(not line or re.fullmatch(r'  '+chr(96)+MODULE+r',?',line) for line in lines[1:])
                and all(not line or line.endswith(',') for line in lines[1:-1]),
                'unexpected array layout')
        return start, stop, raw, re.findall(chr(96)+'('+MODULE+')', raw)
    start, stop, raw, old_names = parts(reconstructed)
    _, _, nr, names = parts(new)
    require(len(old_names)==len(set(old_names)) and names[:len(old_names)]==old_names, 'old exporter module array changed')
    extra = names[len(old_names):]
    require(len(extra)==len(set(extra)) and set(extra)==set(added), 'exporter module additions differ from Lake')
    expected = raw.rstrip(',')+','+''.join('\n  '+chr(96)+n+',' for n in extra)
    if not nr.endswith(','):
        expected=expected[:-1]
    require(new == reconstructed[:start]+expected+reconstructed[stop:], 'exporter changed outside additive import/array suffixes')
    return old_names


def check_shape(old_lake, new_lake, old_export, new_export):
    before, added = lake_additions(old_lake, new_lake)
    old_names=exporter_additions(old_export, new_export, added)
    require(set(old_names)==set(before), 'original exporter module inventory differs from Lake')
    return before, added


def parse_export(text, raw=False):
    require(text.splitlines() and text.splitlines()[0]==HEADER, 'wrong environment header')
    names, modules, summaries = {}, set(), []
    for line in text.splitlines()[1:]:
        if not line:
            continue
        if line.startswith(('C\t','M\t')):
            row = tuple(line.split('\t'))
            require(len(row)==12, 'malformed environment row')
            if row[0]=='M':
                require(row[1]==row[3] and row[1] not in modules, 'duplicate/malformed module row')
                modules.add(row[1])
            else:
                require(row[1] not in names, 'duplicate environment constant: '+row[1])
                names[row[1]]=row
        elif raw:
            m=re.fullmatch(AXIOM_SUMMARY,line)
            require(m is not None, 'unexpected scoped export diagnostic')
            summaries.append(int(m[1]))
        # Historical full exports have their own summary; their byte hashes
        # are checked by the existing baseline gate.
    if raw:
        require(summaries==[len(names)] and bool(names), 'missing/inconsistent scoped axiom PASS')
        require({r[3] for r in names.values()}<=modules, 'constant outside selected modules')
    return names, modules


def add_rows(old, rows):
    require(not (old.keys() & rows.keys()), 'non-additive kernel row collision')
    old.update(rows)


def prior_rows(root, commit, prior_tree):
    with gzip.open(root/'knowledge/host0206/environment.tsv.gz','rt',encoding='utf-8') as f:
        old,_=parse_export(f.read())
    for p in sorted(prior_tree):
        if re.fullmatch(r'knowledge/integrations/[0-9a-f]{32}/environment_added\.tsv',p):
            rows,_=parse_export(blob(root,commit,p).decode())
            add_rows(old, rows)
    return old


def expected_scoped(source, selected):
    # Reuse the canonical scoped-export generator, not a second Lean exporter.
    spec=importlib.util.spec_from_file_location('cnna_scoped_generator',
        Path(__file__).resolve().parents[1]/'tools/export/prepare_scoped.py')
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.environment_source(source, selected)


def validate_evidence(root, folder, event, before, added, old_tree, new_export):
    evidence=event.get('evidence')
    require(isinstance(evidence,dict) and set(evidence)==FILES, 'incomplete host evidence set')
    for name in sorted(FILES):
        p=folder/name
        require(p.is_file() and not p.is_symlink() and digest(p)==evidence[name], 'evidence hash mismatch: '+name)
    prep=json.loads((folder/'PREPARATION.json').read_text())
    selected=prep.get('selected_modules',[])
    require(prep.get('schema')==1 and prep.get('status')=='PREPARED_NOT_EXECUTED'
            and prep.get('worktree_clean') is True and prep.get('source_commit')==event['host_commit']
            and prep.get('canonical_exporter_sha256')==event['new_hashes'][EXPORTER]
            and prep.get('project_module_count')==len(before)+len(added)
            and prep.get('canonical_import_count')==len(re.findall(r'^import ',new_export,re.M)),
            'scoped preparation is not bound to the exact clean host tree')
    require(isinstance(selected,list) and len(selected)==len(set(selected))
            and set(added)<=set(selected)<=set(before)|set(added) and bool(set(selected)&set(before)),
            'scope must include every new module and at least one old module')
    generated=(folder/'EnvironmentScoped.lean').read_bytes()
    require(sha(generated)==prep.get('generated_sha256',{}).get('EnvironmentScoped.lean')
            and generated.decode()==expected_scoped(new_export,selected), 'scoped exporter source differs from canonical generation')
    run=json.loads((folder/'RUN.json').read_text())
    require(run.get('schema')==1 and run.get('source_commit')==event['host_commit']
            and run.get('build_exit')==run.get('endpoint_exit')==run.get('export_exit')==0
            and isinstance(run.get('commands'),list) and len(run['commands'])>=3
            and all(isinstance(s,str) and s.strip() for s in run['commands']), 'host run metadata incomplete')
    build=(folder/'targeted_build.log').read_text()
    probe=(folder/'endpoint_probe.log').read_text()
    require('exit=0' in build and 'Build completed successfully' in build and 'exit=0' in probe,
            'missing successful targeted build/probe logs')
    require(not re.search(r'(^error[:(]|declaration uses.*sorry|sorryAx)',build+'\n'+probe,re.M|re.I), 'forbidden host diagnostic')
    for a in re.findall(r'depends on axioms: \[([^\]]*)\]',probe):
        require(set(a.split(', '))<={'propext','Quot.sound'}, 'forbidden endpoint axiom')
    require(bool(re.search(r'depends on axioms:|does not depend on any axioms',probe)), 'no endpoint axiom probe')
    scoped,mods=parse_export((folder/'environment.tsv').read_text(),raw=True)
    require(mods==set(selected), 'scoped export module coverage mismatch')
    old=prior_rows(root,event['before_commit'],old_tree)
    expected={n:r for n,r in old.items() if r[3] in selected}
    retained={n:r for n,r in scoped.items() if r[3] in before}
    require(bool(expected) and retained==expected, 'old scoped constants missing, added or changed')
    new={n:r for n,r in scoped.items() if r[3] in added}
    require({r[3] for r in new.values()}==set(added) and not (new.keys() & old.keys()), 'new module export incomplete or collides')
    require(not any(set(r[10].split()+r[11].split()) & new.keys() for r in old.values()),
            'new declaration would change an old kernel dependency closure')
    # Integration overlays remain the only source of new kernel graph rows.
    # Require exact matching evidence for every introduced constant.
    overlays={}
    for p in sorted((root/'knowledge/integrations').glob('*/environment_added.tsv')):
        rows,_=parse_export(p.read_text())
        add_rows(overlays,rows)
    require(all(overlays.get(n)==r for n,r in new.items()), 'new scoped rows not yet bound by integration overlays')
    return {'retained_rows':len(retained),'new_rows':len(new),'selected_modules':selected}


def check_tree(root, event, old_hashes, base):
    a,b=event['before_commit'],event['host_commit']
    require(all(isinstance(x,str) and re.fullmatch(r'[0-9a-f]{40}',x) for x in (a,b)), 'immutable full commit IDs required')
    git(root,'merge-base','--is-ancestor',a,'HEAD')
    ot,nt=tree(root,a),tree(root,b)
    before,added=check_shape(blob(root,a,LAKE).decode(),blob(root,b,LAKE).decode(),
                             blob(root,a,EXPORTER).decode(),blob(root,b,EXPORTER).decode())
    require(added==event['modules'], 'declared module mapping differs from actual additions')
    require(event['old_hashes']=={p:old_hashes[p] for p in (LAKE,EXPORTER)}, 'configuration chain does not continue')
    require(event['new_hashes']=={p:sha(blob(root,b,p)) for p in (LAKE,EXPORTER)}, 'new configuration digest mismatch')
    require(all(sha(blob(root,a,p))==h for p,h in old_hashes.items()), 'predecessor configuration not exact')
    require(all(sha(blob(root,b,p))==h for p,h in old_hashes.items() if p not in (LAKE,EXPORTER)), 'other configuration changed')
    require(all(ot.get(p) is not None and ot[p]==nt.get(p) for p in before.values()), 'pre-existing registered Lean source changed')
    require(all(p not in ot and p in nt and nt[p].startswith('100644 blob ') for p in added.values()), 'new module is not a new regular source file')
    comparison='CONTINUUM_RESEARCH/MATHLIB_BRIDGE/'
    require({p:v for p,v in ot.items() if p.startswith(comparison)}=={p:v for p,v in nt.items() if p.startswith(comparison)}, 'comparison package changed')
    require(all(sha(blob(root,c,'knowledge/BASELINE.json'))==event['baseline_sha256'] for c in (a,b)), 'historical baseline changed in host tree')
    return before,added,ot,blob(root,b,EXPORTER).decode()


def check_activation_tree(root, event, before, added, old_hashes):
    """Bind the host evidence to an immutable actual integrated source commit.
    Later integrations may change current source bytes, not this historical tree."""
    commit=event.get('source_commit')
    require(isinstance(commit,str) and re.fullmatch(r'[0-9a-f]{40}',commit), 'actual integrated source commit required')
    git(root,'merge-base','--is-ancestor',event['before_commit'],commit)
    git(root,'merge-base','--is-ancestor',commit,'HEAD')
    actual=tree(root,commit)
    host=tree(root,event['host_commit'])
    require(all(actual.get(path)==host.get(path) and actual.get(path) is not None
                for path in (*before.values(),*added.values())), 'integrated Lean sources differ from host-validated tree')
    comparison='CONTINUUM_RESEARCH/MATHLIB_BRIDGE/'
    require({p:v for p,v in actual.items() if p.startswith(comparison)}=={p:v for p,v in host.items() if p.startswith(comparison)},
            'integrated comparison package differs from host tree')
    expected=dict(old_hashes);expected.update(event['new_hashes'])
    require(all(sha(blob(root,commit,path))==h for path,h in expected.items()), 'integrated configuration differs from host tree')
    require(sha(blob(root,commit,'knowledge/BASELINE.json'))==event['baseline_sha256'], 'integrated historical baseline changed')


def active_hashes(root, base):
    root=Path(root)
    hashes=dict(base['source_config_hashes'])
    hashes[EXPORTER]=base['exporter_sha256']
    baseline=digest(root/'knowledge/BASELINE.json')
    previous=None
    for sequence,p in enumerate(sorted((root/MIGRATIONS).glob('*.json')),1):
        e=json.loads(p.read_text())
        require(p.name==f'{sequence:04d}.json' and e.get('schema')==1 and e.get('sequence')==sequence
                and e.get('actor') in {'dot','claude','chatgpt'} and e.get('previous')==previous
                and e.get('baseline_sha256')==baseline, 'invalid migration chain or baseline binding')
        require(isinstance(e.get('modules'),dict) and e['modules'], 'missing module mapping')
        before,added,ot,export=check_tree(root,e,hashes,base)
        check_activation_tree(root,e,before,added,hashes)
        validate_evidence(root,p.with_suffix(''),e,before,added,ot,export)
        hashes.update(e['new_hashes'])
        previous=digest(p)
    return hashes
