#!/usr/bin/env python3
"""Prepare three scoped native exporters. Never run Lean or build anything."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]
TEMPLATES = Path(__file__).resolve().parent
ARRAY = re.compile(r'def exportProjectModules : Array Name := #\[.*?\n\]', re.S)
QUOTE = chr(96)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def replace_once(text, old, new):
    require(text.count(old) == 1, 'Exporter layout mismatch: ' + old)
    return text.replace(old, new, 1)


def environment_source(source, selected):
    selected_array = 'def exportSelectedModules : Array Name := #[\n' + ',\n'.join('  '+QUOTE+m for m in selected) + '\n]'
    # Keep canonical imports and the original full project dependency mask.
    # Only output and axiom-check selection use the new array.
    env = replace_once(source, '\ndef exportKindOf ', '\n'+selected_array+'\n\ndef exportKindOf ')
    env = replace_once(env, '  IO.println "record\\tname', '  let selectedMask : Array Bool := mods.map (fun m => exportSelectedModules.contains m)\n  let isSelectedConst (c : Name) : Bool :=\n    match env.getModuleIdxFor? c with\n    | some idx => selectedMask[idx.toNat]?.getD false\n    | none => false\n  IO.println "record\\tname')
    env = replace_once(env, '    if isProjectModule m then\n', '    if exportSelectedModules.contains m then\n')
    env = replace_once(env, '    if !isProjectConst c then continue', '    if !isSelectedConst c then continue')
    env = replace_once(env, 'FULL PROJECT AXIOMS PASS:', 'SCOPED PROJECT AXIOMS PASS:')
    return env


def generate(root, out, requested):
    root, out = root.resolve(), out.resolve()
    require(not out.is_relative_to(root), 'Use a fresh output directory outside the repository')
    require(not out.exists(), 'Output already exists')
    # Path substitution inside original Lean string literals must be unambiguous.
    require(not any(c in str(out) for c in ('"', '\\', '\n', '\r', '\t')), 'Unsupported output path characters')
    raw = (root / 'tools/export/ExportDeps_All.lean').read_bytes()
    source = raw.decode('utf-8')
    match = ARRAY.search(source)
    require(match is not None and len(ARRAY.findall(source)) == 1, 'Missing canonical module array')
    modules = re.findall(QUOTE + r'([A-Za-z_][A-Za-z0-9_.]*)', match.group())
    imports = [line for line in source.splitlines() if line.startswith('import ')]
    require(len(modules) == len(set(modules)) and len(modules) > 0, 'Duplicate or empty canonical module array')
    require(imports.count('import Lean') == 1 and len(imports) == len(set(imports)), 'Invalid import header')
    require(set(i[7:] for i in imports if i != 'import Lean') <= set(modules), 'Foreign canonical import')
    selected = list(requested)
    require(selected and len(selected) == len(set(selected)) and set(selected) <= set(modules), 'Unknown, duplicate or empty selected modules')
    require(len(selected) < len(modules), 'Full export not permitted by this scoped tool')
    selected_array = 'def exportSelectedModules : Array Name := #[\n' + ',\n'.join('  '+QUOTE+m for m in selected) + '\n]'
    env = environment_source(source, selected)
    prefix, sep, _ = source.partition('\ndef exportKindOf ')
    require(bool(sep), 'Missing premise prefix boundary')
    pre = replace_once(prefix, match.group(), selected_array.replace('exportSelectedModules','exportProjectModules'))
    premise_body = (TEMPLATES/'PremiseIndexBody.lean.in').read_bytes()
    meta_body = (TEMPLATES/'DeclMetaBody.lean.in').read_bytes()
    require(sha(premise_body) == '9ebfbe5ad172d01f20531bf514776373005f0a9cfd8faf2118c9756c7d3cc8ad', 'Recovered premise body mismatch')
    require(sha(meta_body) == '17a000a53b8780502ee8d223a54e015366dab159ac67bf6874978725403c77d0', 'Recovered metadata body mismatch')
    hdr = '\n'.join(imports)+'\n'
    meta = hdr + meta_body.decode().replace('@MODS@', str(out/'mods.txt')).replace('@OUT@',str(out))
    generated = {
        'EnvironmentScoped.lean': env,
        'PremisesScoped.lean': pre+'\n'+premise_body.decode(),
        'DeclMetaScoped.lean': meta,
        'mods.txt': '\n'.join(selected)+'\n',
    }
    out.mkdir(parents=True, exist_ok=False)
    for name, content in generated.items():
        (out/name).write_text(content, encoding='utf-8')
    commit = subprocess.run(['git','-C',str(root),'rev-parse','HEAD'], capture_output=True, text=True, check=True).stdout.strip()
    dirty = subprocess.run(['git','-C',str(root),'status','--porcelain'], capture_output=True, text=True, check=True).stdout
    manifest = dict(schema=1, status='PREPARED_NOT_EXECUTED', source_commit=commit, worktree_clean=not bool(dirty),
                    selected_modules=selected, canonical_import_count=len(imports), project_module_count=len(modules),
                    canonical_exporter_sha256=sha(raw), template_sha256={'premises':sha(premise_body),'decl_meta':sha(meta_body)},
                    generated_sha256={k:sha(v.encode()) for k,v in generated.items()})
    (out/'PREPARATION.json').write_text(json.dumps(manifest,indent=2)+'\n')
    print('PREPARED_NOT_EXECUTED', len(selected), 'modules; canonical imports retained; no Lean execution')
    return manifest


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out', required=True, type=Path)
    p.add_argument('--module', required=True, action='append')
    a = p.parse_args()
    generate(ROOT, a.out, a.module)
