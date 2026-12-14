#!/usr/bin/env python3
"""Read an isolated candidate directory and print, for the owner replay script:
ORDER <module>      candidate modules in dependency order
PREREQ <module>     non-candidate imports to build first with lake
VERIFY ok|FAIL ...  manifest check against the expected digest
Run with python3 -I. Reads only; writes nothing."""
import hashlib, json, os, re, sys

def main():
    d, digest = sys.argv[1], sys.argv[2]
    man = os.path.join(d, 'MANIFEST.json')
    got = hashlib.sha256(open(man, 'rb').read()).hexdigest()
    m = json.load(open(man))
    bad = [f for f, h in (m.get('files') or {}).items()
           if hashlib.sha256(open(os.path.join(d, f), 'rb').read()).hexdigest() != h]
    print('VERIFY', 'ok' if got == digest and not bad else 'FAIL',
          'manifest_sha256=' + got, 'expected=' + digest, 'bad_files=' + ','.join(bad))
    files = sorted(os.path.relpath(os.path.join(r, f), d) for r, _, fs in os.walk(d) for f in fs if f.endswith('.lean'))
    mods = [f[:-5].replace(os.sep, '.') for f in files]
    imp = {}
    for mo in mods:
        imp[mo] = [x for x in re.findall(r'^\s*(?:public\s+)?import\s+(\S+)',
                                          open(os.path.join(d, mo.replace('.', os.sep) + '.lean'), encoding='utf-8').read(), re.M)]
    order, seen = [], set()
    def visit(x, stack=()):
        if x in seen: return
        if x in stack: raise SystemExit('cycle at ' + x)
        for y in imp[x]:
            if y in imp: visit(y, stack + (x,))
        seen.add(x); order.append(x)
    for mo in mods: visit(mo)
    for mo in order: print('ORDER', mo)
    pre = sorted({y for xs in imp.values() for y in xs if y not in imp and y.split('.')[0] not in ('Lean', 'Std', 'Init')})
    for p in pre: print('PREREQ', p)

if __name__ == '__main__':
    main()
