#!/usr/bin/env python3
"""Compare a new cumulative Dot archive against this snapshot without modifying either.
Repeated identical observations are no-ops; differing observations at the same
version key are conflicts requiring review. This is a preflight, not an importer.
"""
import argparse,csv,hashlib,io,json,pathlib,sqlite3,zipfile
p=argparse.ArgumentParser();p.add_argument('archive',type=pathlib.Path);p.add_argument('--db',type=pathlib.Path,default=pathlib.Path(__file__).with_name('RESEARCH.sqlite'));a=p.parse_args()
sha=lambda b:hashlib.sha256(b).hexdigest()
with zipfile.ZipFile(a.archive) as z,sqlite3.connect(a.db) as c:
 assert z.testzip() is None
 manifest={}
 for l in z.read('SHA256SUMS').decode().splitlines():
  h,n=l.split(maxsplit=1);n=n.removeprefix('./');assert n not in manifest;manifest[n]=h;assert sha(z.read(n))==h,n
 old={}
 for rid,raw in c.execute("select id,raw_json from records where kind='dot_review_group'"):
  r=json.loads(raw);old[(r['id'],r['module'],r['source_sha256'])]=r
 new={}
 for l in z.read('RESULTS.jsonl').decode().splitlines():
  r=json.loads(l);k=(r['id'],r['module'],r['source_sha256']);assert k not in new,k;new[k]=r
 same=[k for k in old.keys()&new.keys() if old[k]==new[k]];conflict=[k for k in old.keys()&new.keys() if old[k]!=new[k]];added=new.keys()-old.keys();missing=old.keys()-new.keys()
 oldmods={r[0]:(r[1],r[2]) for r in c.execute('select path,module,sha256 from dot_module_queue')}
 nextmods={r['path']:(r['module'],r['sha256']) for r in csv.DictReader(io.StringIO(z.read('MODULE_QUEUE.tsv').decode('utf-8-sig')),delimiter='\t')}
 changed=[(k,oldmods[k],nextmods[k]) for k in oldmods.keys()&nextmods.keys() if oldmods[k]!=nextmods[k]]
 report=dict(archive_sha256=sha(a.archive.read_bytes()),unchanged=len(same),new=list(sorted(added)),conflicting=list(sorted(conflict)),missing_from_cumulative=list(sorted(missing)),changed_module_versions=changed,new_paths=sorted(nextmods.keys()-oldmods.keys()),missing_paths=sorted(oldmods.keys()-nextmods.keys()),status='PREFLIGHT_ONLY_PROJECT_AND_HOST_BINDING_REQUIRED')
 print(json.dumps(report,indent=2,ensure_ascii=False))
 if conflict or missing:raise SystemExit(2)
