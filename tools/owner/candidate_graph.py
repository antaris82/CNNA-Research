#!/usr/bin/env python3
"""Read an isolated candidate directory and print, for the owner replay script:
ORDER <module> <dir>  modules in dependency order with their source directory; modules of
                      declared dependency candidates come from their own (digest-checked) dirs
DUMP <module>       modules of the replayed candidate itself (axiom dump scope)
PREREQ <module>     non-candidate imports to build first with lake
VERIFY ok|FAIL ...  manifest check against the expected digest
Run with python3 -I. Reads only; writes nothing."""
import hashlib, json, os, re, sys

def check(d, digest):
    man = os.path.join(d, 'MANIFEST.json')
    got = hashlib.sha256(open(man, 'rb').read()).hexdigest()
    m = json.load(open(man))
    bad = [f for f, h in (m.get('files') or {}).items()
           if hashlib.sha256(open(os.path.join(d, f), 'rb').read()).hexdigest() != h]
    return got == digest and not bad, got, bad


def modules(d):
    files = sorted(os.path.relpath(os.path.join(r, f), d) for r, _, fs in os.walk(d) for f in fs if f.endswith('.lean'))
    return [f[:-5].replace(os.sep, '.') for f in files]


def main():
    # argv: CANDIDATE_DIR DIGEST [DEP_DIR DEP_DIGEST]...  (dependency candidates, e.g. CL-23 for CL-23a)
    d, digest = sys.argv[1], sys.argv[2]
    deps = list(zip(sys.argv[3::2], sys.argv[4::2]))
    clash = {}  # module name present in a dependency and already taken by another directory
    ok, got, bad = check(d, digest)
    print('VERIFY', 'ok' if ok else 'FAIL',
          'manifest_sha256=' + got, 'expected=' + digest, 'bad_files=' + ','.join(bad))
    src = {mo: d for mo in modules(d)}
    mods = list(src)
    for dd, dg in deps:
        dok, dgot, dbad = check(dd, dg)
        print('VERIFY_DEP', 'ok' if dok else 'FAIL', dd, 'manifest_sha256=' + dgot, 'expected=' + dg,
              'bad_files=' + ','.join(dbad))
        if not dok:
            print('VERIFY FAIL dependency ' + dd)
        for mo in modules(dd):
            if mo in src and src[mo] != dd:
                clash.setdefault(mo, set()).add(dd)
            src.setdefault(mo, dd)
    imp = {}
    for mo, sd in src.items():
        imp[mo] = [x for x in re.findall(r'^\s*(?:public\s+)?import\s+(\S+)',
                                          open(os.path.join(sd, mo.replace('.', os.sep) + '.lean'), encoding='utf-8').read(), re.M)]
    order, seen = [], set()
    def visit(x, stack=()):
        if x in seen: return
        if x in stack: raise SystemExit('cycle at ' + x)
        for y in imp[x]:
            if y in imp: visit(y, stack + (x,))
        seen.add(x); order.append(x)
    for mo in mods: visit(mo)
    # A same-named module in a dependency (e.g. each candidate's Check.lean) is harmless unless a
    # dependency module that is actually compiled imports that name: then the import would resolve
    # to another candidate's file, which fails closed.
    for mo in order:
        for y in imp[mo]:
            if y in clash and src[mo] in clash[y]:
                print('VERIFY FAIL module clash ' + y + ' imported by dependency module ' + mo)
    for mo in sorted(clash): print('NOTE unused same-named dependency module', mo, ','.join(sorted(clash[mo])))
    for mo in order: print('ORDER', mo, src[mo])
    for mo in mods: print('DUMP', mo)
    pre = sorted({y for xs in imp.values() for y in xs if y not in imp and y.split('.')[0] not in ('Lean', 'Std', 'Init')})
    for p in pre: print('PREREQ', p)

if __name__ == '__main__':
    main()
