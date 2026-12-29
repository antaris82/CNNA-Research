"""Read-only review-ready anchor proposals, no catalogue or proof changes."""
import csv,sqlite3,pathlib,sys,json
from collections import Counter
out=pathlib.Path(sys.argv[1]); here=pathlib.Path(__file__).resolve().parent
c=sqlite3.connect('file:knowledge/RESEARCH.sqlite?mode=ro',uri=True);c.row_factory=sqlite3.Row
with (out/'anchors.tsv').open() as f: a={r['anchor']:r for r in csv.DictReader(f,delimiter='\t')}
with (out/'claims.tsv').open() as f: claims={r['claim']:r for r in csv.DictReader(f,delimiter='\t')}
with (out/'records.tsv').open() as f: recs=list(csv.DictReader(f,delimiter='\t'))
scopes=dict(l.split('\t',1) for l in (here/'scope.tsv').read_text().splitlines())
seen=set(); rows=[]
for l in (here/'selection.txt').read_text().splitlines():
    cl,m,n=l.split()
    aa=[r for r in c.execute("select * from anchors where module like ? and anchor_id like ? and kind='theorem'",('%.'+m,'%.'+n))]
    assert len(aa)==1,l
    v=aa[0]; k=v['anchor_id']; assert k in a and a[k]['claim']==cl and k not in seen and a[k]['release_status']=='inventory_only' and not a[k]['direct_records'];seen.add(k)
    ctx=[r['record'] for r in recs if r['claim']==cl and r['role']=='receipt_context']
    rows.append((cl,claims[cl]['migration'],v['module'],k,v['path'],v['line'],v['end_line'],v['source_sha256'],v['type_hash'],v['value_hash'],v['statement'].replace('\\n','\n'),';'.join(sorted(set(ctx))),scopes[cl],'proposed_direct_endpoint_not_record_release'))
assert {r[0] for r in rows}==set(scopes)==set(claims)
with (here/'endpoints.tsv').open('w',newline='') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n')
    w.writerow('claim migration module anchor path line end_line source_sha256 type_hash value_hash statement context_records_only scope disposition'.split());w.writerows(rows)
print('SELECTED',len(rows),'claims',len(claims),'exact distinct source-bound native theorem anchors, all inventory_only and no direct record links')
