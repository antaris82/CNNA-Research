"""Verify the research projection against the base checkout and print the D1 selection to stdout."""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import sqlite3
import subprocess
import sys

BASE = 'd78726ea42cc091791aaee126b2063b10414bc37'
if not __debug__:
    raise SystemExit('Run without -O')
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('database', type=Path, help='closed, consistent RESEARCH.sqlite snapshot')
parser.add_argument('--repo', type=Path, default=Path('.'), help='clean checkout at d78726ea')
parser.add_argument('--compare-base', action='store_true', help='rebuild and compare all non-review catalogue tables')
args = parser.parse_args()
db = sqlite3.connect(args.database.resolve().as_uri() + '?mode=ro&immutable=1', uri=True)
root = args.repo.resolve()
def log(*msg):
    print(*msg, file=sys.stderr)
def git(*a):
    return subprocess.check_output(['git', '-C', str(root), *a], text=True).strip()
def digest(p):
    return hashlib.sha256((root / p).read_bytes()).hexdigest()
def documents(name):
    return sorted((root / 'knowledge' / name).rglob('*.json'))
def sql(q, p=()):
    return db.execute(q, p)
assert git('rev-parse', 'HEAD') == BASE
assert not git('diff', '--name-only', 'HEAD')
log('Revision', BASE)
assert sql('pragma integrity_check').fetchone() == ('ok',)
base, head = sql('select * from _review_catalogue_head').fetchone()
assert base == digest('knowledge/catalogue.sqlite.gz')
cat = {x.stem: json.loads(x.read_bytes())['previous'] for x in documents('catalogue_events')}
n = len(cat)
log('Catalogue head', head)
while head:
    head = cat.pop(head)
assert not cat
events = documents('events')
ids = set()
for x in events:
    d = json.loads(x.read_bytes())
    ids.add(d['id'])
    record = sql('select payload from _review_events where id=?', (d['id'],)).fetchone()
    assert record and json.loads(record[0]) == d, x
assert len(ids) == len(events) == sql('select count(*) from _review_events').fetchone()[0]
log('Catalogue chain', n, 'event payloads', len(events))
for layer in ('native','comparison'):
    rows = list(sql('select path,source_sha256 from module_queue where layer=?', (layer,)))
    for p, h in rows:
        assert digest(p) == h, p
    log(layer, 'module hashes', len(rows))
assert not sql('select 1 from _review_conflicts').fetchone()
assert not sql('select 1 from _review_status where source_matches=0').fetchone()
log('No conflicts or negative source matches')
for item in ['CL-188','CL-372','CL-373']:
    log(*sql('select id,status from _review_changes where id=?', (item,)).fetchone())
homes = {4,5,8,12,26,27,28,29,30,33,80,92,94,95,96,99,104,105,108,122,127,128,130,136,138}
interface = {139,142,143,150,153}
later = {156,165,166,168,174,175,186}
sections = {
    '1.1': [12,78], '2.1': [165], '2.2': [104], '3.1': [7,26],
    '3.2': [27,127], '3.3': [92,138], '4.1': [28,80,136,150,174],
    '4.2-4.3': [153], '4.3': [8,122], '5.1': [94], '5.2': [99],
    '5.3': [108], '5.3-5.4,7.2': [33], '6.1': [5], '6.1-6.2': [75,168],
    '6.2-6.3': [96,166], '6.5': [4], '7.1': [29,175], '7.2': [30,128,130],
    '7.3': [95,186], '8.2-8.3': [105,156], '9.3': [139,142,143,145],
    '9.3-9.4': [148], '9.4': [149], '2.1,10': [93]}
section = {i: sec for sec, ns in sections.items() for i in ns}
assert homes | interface | later <= set(section)
out = csv.writer(sys.stdout, delimiter='\t', lineterminator='\n')
out.writerow('profile routing section topic profile_opening source_matches catalogue_review paper_status changes revision'.split())
profiles = list(sql("""select r.id,r.topic,r.text,s.source_matches,s.catalogue_review_status,s.paper_status,s.revision
    from records r join _review_status s on r.id=s.target_id and s.target_kind='record'
    where r.kind='problem_profile' order by cast(substr(r.id,2) as integer)"""))
assert len(profiles) == sql("select count(*) from records where kind='problem_profile'").fetchone()[0]
done = set()
for pid, topic, text, match, status, paper, rev in profiles:
    i = int(pid[1:])
    if i not in section:
        continue
    done.add(i)
    routing = 'historical-D1' if i in homes else 'D1-interface' if i in interface else 'later-result' if i in later else 'cross-reference'
    changes = list(sql('''select distinct c.id,c.status from _review_changes c join _review_paper_obligations o
        on c.id=o.change_id where o.record_id=? order by c.id''', (pid,)))
    text = ' '.join(text.split())
    opening = text[:210] + ('…' if len(text) > 210 else '')
    out.writerow([pid,routing,section[i],topic,opening,match,status,paper,', '.join(a+' '+b for a,b in changes),rev])
assert done == set(section)
log('Profiles in projection',len(profiles),'selected',len(done),'historical D1',len(homes))
if args.compare_base:
    import itertools
    import tempfile
    sys.path.insert(0,str(root/'knowledge'))
    sys.dont_write_bytecode = True
    import review
    assert review.ROOT.resolve() == root
    with tempfile.TemporaryDirectory() as td:
        snapshot = Path(td)/'catalogue.sqlite'
        review.unpack(snapshot)
        fresh = sqlite3.connect(snapshot)
        fresh.row_factory = sqlite3.Row
        review.apply_catalogue(fresh)
        fresh.row_factory = None
        def tables(c):
            return {f for (f,) in c.execute("SELECT name FROM sqlite_master WHERE type='table'")
                    if not f.startswith(('sqlite_','_review_'))}
        assert tables(fresh)==tables(db)
        total=0
        for t in sorted(tables(fresh)):
            query = 'SELECT * FROM "' + t.replace('"','""') + '"'
            for i,(l,r) in enumerate(itertools.zip_longest(fresh.execute(query),db.execute(query))):
                assert l==r,(t,i)
                total+=1
        log('Rebuilt catalogue tables',len(tables(fresh)),'rows compared',total)
        fresh.close()
