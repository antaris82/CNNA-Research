"""Crosswalk current sealed glossary ledgers against actual migration anchors."""
import csv,json,hashlib,sqlite3,pathlib,sys,collections
out=pathlib.Path(sys.argv[1]);here=pathlib.Path(__file__).resolve().parent
c=sqlite3.connect('file:knowledge/RESEARCH.sqlite?mode=ro',uri=True);c.row_factory=sqlite3.Row
with (out/'anchors.tsv').open() as f: anchors={r['anchor']:r for r in csv.DictReader(f,delimiter='\t')}
with (out/'modules.tsv').open() as f: mods={r['module']:r for r in csv.DictReader(f,delimiter='\t')}
with (here/'endpoints.tsv').open() as f: selected={r['anchor'] for r in csv.DictReader(f,delimiter='\t')}
rows=[]; mismatches=[]; summary=[]; seen=set()
for n in range(334,363):
 cl=f'CL-{n}';st=c.execute('select * from _review_changes where id=?',(cl,)).fetchone()
 if st is None or not st['candidate_dir']: continue
 d=pathlib.Path(st['candidate_dir']);mp=d/'MANIFEST.json';raw=mp.read_bytes(); assert hashlib.sha256(raw).hexdigest()==st['candidate_digest'],cl;man=json.loads(raw)
 files=sorted(d.glob('endpoints-*.tsv'))
 for f in files:
  assert hashlib.sha256(f.read_bytes()).hexdigest()==man['files'][f.name],f
  for r in csv.DictReader(f.open(),delimiter='\t'):
   k=r.get('FQN')
   if k not in anchors:continue
   a=anchors[k];mo=mods[a['module']]
   identical= (r['module'],r['path'],r['sha256'],r['type_hash'],r['value_hash'])==(a['module'],mo['path'],mo['sha256'],a['type_hash'],a['value_hash'])
   row=(cl,st['status'],str(f),k,a['claim'],a['module'],int(k in selected),int(identical))
   (rows if identical else mismatches).append(row)
   if identical:seen.add(k)
 summary.append((cl,st['status'],len(files),sum(1 for r in rows if r[0]==cl)))
with (here/'glossary_hits.tsv').open('w',newline='') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow('glossary_claim glossary_status source_ledger anchor integration_claim module selected exact_identity'.split());w.writerows(rows+mismatches)
with (here/'glossary_summary.tsv').open('w',newline='') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow('glossary_claim status ledger_files exact_anchor_incidences'.split());w.writerows(summary)
print('glossary',len(summary),'ledgers',sum(r[2] for r in summary),'exact incidence',len(rows),'distinct matched',len(seen),'selected matched',len(selected&seen),'mismatches',len(mismatches),'selected without exact ledger match',len(selected-seen))
print('selected exact ledger missing',sorted(selected-seen))
with (here/'glossary_coverage.tsv').open('w',newline='') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n')
 w.writerow(['migration','anchors','exact_glossary_anchors','selected','selected_exact_glossary'])
 for j in range(24,34):
  b=[x for x in anchors.values() if int(x['migration'])==j]; k=[x for x in b if x['anchor'] in selected]
  w.writerow([j,len(b),sum(x['anchor'] in seen for x in b),len(k),sum(x['anchor'] in seen for x in k)])
with (here/'selected_glossary_hits.tsv').open('w',newline='') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n')
 w.writerow('glossary_claim glossary_status source_ledger anchor integration_claim module selected exact_identity'.split())
 w.writerows(r for r in rows+mismatches if r[6]==1)
