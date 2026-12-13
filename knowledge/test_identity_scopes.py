#!/usr/bin/env python3
"""Synthetic regression checks for generation-2 catalogue identities on the REAL catalogue.

Works in a disposable copy of the repository; never writes repository paths.
Each scenario edits a source file, the kernel export or a catalogue row, re-binds the
edit where the protocol would (catalogue module hash / BASELINE), recomputes identities
and checks which targets change. Run: python3 knowledge/test_identity_scopes.py
"""
import gzip, hashlib, json, shutil, sqlite3, sys, tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def main():
    tmp = Path(tempfile.mkdtemp(prefix='cnna-identity-'))
    try:
        root = tmp / 'repo'
        shutil.copytree(REPO, root, ignore=shutil.ignore_patterns('.git', '.lake', '__pycache__'))
        sys.path.insert(0, str(root / 'knowledge'))
        import review, review_identity as ri
        review.ROOT = root; review.KB = root / 'knowledge'; review.META = review.KB / 'BASELINE.json'
        review.BASE = review.KB / 'catalogue.sqlite.gz'; review.EVENTS = review.KB / 'events'
        review.CATALOGUE_ROOT = review.KB / 'catalogue_events'; review.CONFLICT_REPAIRS = review.KB / 'conflict_repairs'
        db = root / 'knowledge/work.sqlite'
        review.unpack(db)
        base = sqlite3.connect(db); base.row_factory = sqlite3.Row; review.apply_catalogue(base)

        def ids(mutate_db=None):
            c = sqlite3.connect(':memory:'); c.row_factory = sqlite3.Row; base.backup(c)
            if mutate_db: mutate_db(c)
            res = review.entities(c); modes = dict(ri.LAST_MODES); c.close()
            return {k: v[0] for k, v in res.items()}, modes

        def rebind_module(path):
            def f(c):
                c.execute('UPDATE module_queue SET source_sha256=? WHERE path=?', (sha(root / path), path))
                c.execute('UPDATE anchors SET source_sha256=? WHERE path=?', (sha(root / path), path))
            return f

        meta0 = review.META.read_text()
        # Validate the actual migration chain once. The following scenarios
        # deliberately simulate re-bound baselines in a disposable copy
        # without Git objects; they test identity, not migration acceptance.
        active = review.config_migrations.active_hashes(REPO,json.loads(meta0))
        original = json.loads(meta0)
        def synthetic_active(_root, meta):
            h=dict(meta['source_config_hashes'])
            h[review.config_migrations.EXPORTER]=meta['exporter_sha256']
            for name in (review.config_migrations.LAKE,review.config_migrations.EXPORTER):
                old=original['exporter_sha256'] if name==review.config_migrations.EXPORTER else original['source_config_hashes'][name]
                if h[name]==old: h[name]=active[name]
            return h
        review.config_migrations.active_hashes=synthetic_active
        ref, modes = ids()
        assert ref[('record', 'P92')] == 'd1e69e14da745d17d30718b02b63535f894c577ab5487231809a2c600ef49ad9', 'P92 alias lost'
        results = []

        def check(name, cond):
            results.append((name, bool(cond))); print(('PASS ' if cond else 'FAIL ') + name)

        c = sqlite3.connect(db); c.row_factory = sqlite3.Row
        p92_anchors = [r[0] for r in c.execute("SELECT anchor_id FROM record_anchor_links WHERE record_id='P92'")]
        g = ri.KernelClosure(root / 'knowledge/host0206/environment.tsv.gz')
        closure = set(); todo = list(p92_anchors)
        while todo:
            n = todo.pop()
            if n in closure or n not in g.nodes: continue
            closure.add(n); v = g.nodes[n]; todo += [d for d in set(v[6]) | set(v[7]) if d in g.nodes]
        outside = next(n for n in sorted(g.nodes) if n not in closure and g.nodes[n][1] == 'theorem')
        inside = next(n for n in sorted(closure) if n not in p92_anchors)
        native_only_dependent = [r[0] for r in c.execute("SELECT DISTINCT l.record_id FROM record_anchor_links l WHERE l.anchor_id=?", (outside,))]
        env = root / 'knowledge/host0206/environment.tsv.gz'; env0 = env.read_bytes()

        def edit_export(name):
            lines = gzip.decompress(env0).decode().split('\n'); out = []
            for l in lines:
                p = l.split('\t')
                if len(p) > 7 and p[0] == 'C' and p[1] == name:
                    p[7] = str(int(p[7]) + 1); l = '\t'.join(p)
                out.append(l)
            env.write_bytes(gzip.compress('\n'.join(out).encode(), mtime=0))
            m = json.loads(meta0); m['host_exports']['environment.tsv.gz']['sha256_gzip'] = sha(env); review.META.write_text(json.dumps(m))

        # 1 irrelevant kernel change
        edit_export(outside); x, _ = ids()
        check('irrelevant native constant change keeps P92', x[('record', 'P92')] == ref[('record', 'P92')])
        check('irrelevant native constant change keeps all P92 anchors', all(x[('anchor', a)] == ref[('anchor', a)] for a in p92_anchors))
        if native_only_dependent:
            check('records linked to the changed constant do change', all(x[('record', r)] != ref[('record', r)] for r in native_only_dependent))
        # 2 relevant kernel change
        edit_export(inside); x, _ = ids()
        check('dependency inside the P92 kernel closure changes P92 (alias not applied)', x[('record', 'P92')] not in (ref[('record', 'P92')],))
        env.write_bytes(env0); review.META.write_text(meta0)
        # 3 irrelevant configuration files
        for f in ('.gitignore', 'lakefile.toml'):
            p = root / f; old = p.read_bytes(); p.write_bytes(old + b'\n# synthetic\n')
            m = json.loads(meta0); m['source_config_hashes'][f] = sha(p); review.META.write_text(json.dumps(m))
            x, _ = ids()
            check(f'{f} edit keeps native records and anchors', x[('record', 'P92')] == ref[('record', 'P92')] and all(x[k] == ref[k] for k in ref if k[0] == 'anchor' and modes[k][0] == 'native_kernel_closure'))
            p.write_bytes(old); review.META.write_text(meta0)
        # 4 toolchain change re-identifies native targets
        p = root / 'lean-toolchain'; old = p.read_bytes(); p.write_bytes(old + b'\n')
        m = json.loads(meta0); m['source_config_hashes']['lean-toolchain'] = sha(p); review.META.write_text(json.dumps(m))
        x, _ = ids(); check('lean-toolchain change re-identifies native records', x[('record', 'P92')] != ref[('record', 'P92')])
        p.write_bytes(old); review.META.write_text(meta0)
        # 5 comparison source and imported dependency
        comp = c.execute("SELECT a.anchor_id,a.path,a.module FROM anchors a WHERE a.layer='comparison' AND EXISTS (SELECT 1 FROM record_anchor_links l WHERE l.anchor_id=a.anchor_id AND l.record_id='P34')").fetchone()
        mixed = 'P34'
        q = root / comp[1]; old = q.read_bytes(); q.write_bytes(old + b'\n-- synthetic\n')
        x, _ = ids(rebind_module(comp[1]))
        check('comparison source change changes its anchor and the mixed profile P34', x[('anchor', comp[0])] != ref[('anchor', comp[0])] and x[('record', mixed)] != ref[('record', mixed)])
        check('comparison source change keeps native-only P92', x[('record', 'P92')] == ref[('record', 'P92')])
        q.write_bytes(old)
        deps = [m for m in ri._imports(q) if m != comp[2]]
        mods = {r[0]: r[1] for r in c.execute('SELECT module,path FROM module_queue')}
        dep = next((m for m in deps if m in mods), None)
        if dep:
            d = root / mods[dep]; dold = d.read_bytes(); d.write_bytes(dold + b'\n-- synthetic\n')
            x, _ = ids(rebind_module(mods[dep]))
            check(f'registered import dependency {dep} change changes the comparison anchor', x[('anchor', comp[0])] != ref[('anchor', comp[0])])
            d.write_bytes(dold)
        # 6 content-only record
        rec = next(r[0] for r in c.execute("SELECT id FROM records r WHERE NOT EXISTS (SELECT 1 FROM record_anchor_links l WHERE l.record_id=r.id) ORDER BY id"))
        q = root / 'Foundation/Shared/Foundation/RealListSums.lean'; old = q.read_bytes(); q.write_bytes(old + b'\n-- synthetic\n')
        x, _ = ids(rebind_module('Foundation/Shared/Foundation/RealListSums.lean'))
        check(f'source edit keeps content-only record {rec}', x[('record', rec)] == ref[('record', rec)])
        q.write_bytes(old)
        x, _ = ids(lambda cc: cc.execute("UPDATE records SET text=text||' ' WHERE id=?", (rec,)))
        check(f'text edit changes content-only record {rec}', x[('record', rec)] != ref[('record', rec)])
        x, _ = ids(lambda cc: cc.execute("UPDATE records SET text=text||' ' WHERE id='P92'"))
        check('text edit of P92 removes its alias (no transfer of the approval)', x[('record', 'P92')] != ref[('record', 'P92')])
        # 7 incomplete bindings are flagged
        inc = [k for k, m in modes.items() if m[1].startswith('incomplete')]
        check('incomplete bindings are flagged (2 private anchors + their records)', len(inc) >= 2)
        c.close(); base.close()
        failed = [n for n, ok in results if not ok]
        print(f'{len(results) - len(failed)}/{len(results)} identity checks passed')
        return 1 if failed else 0
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


if __name__ == '__main__':
    sys.exit(main())
