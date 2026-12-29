from pathlib import Path
from collections import Counter
import csv
import sqlite3
import sys
import tempfile

sys.path.insert(0,str(Path.cwd()/'knowledge'))
import review

here = Path(__file__).resolve().parent

def read(name):
    with (here/'audit'/name).open(encoding='utf-8') as f:
        return list(csv.DictReader(f, delimiter='\t'))

def need(test, message):
    if not test:
        raise SystemExit(message)

with tempfile.TemporaryDirectory() as td:
    dest = Path(td)/'catalogue.sqlite'
    review.unpack(dest)
    con = sqlite3.connect(dest)
    con.row_factory = sqlite3.Row
    review.apply_catalogue(con)
    con.commit()
    need(con.execute('pragma integrity_check').fetchone()[0]=='ok', 'Integrity check')
    head = review.catalogue_events()[-1]['id']
    need(head=='ca18b7e3a5d547fea0e4ee90c2332eae', 'Unexpected catalogue head')
    print('Catalogue baseline',review.sha(review.BASE))
    print('Catalogue events through',head)
    print('Scope: catalogue tables only. No review or release decisions.')
    rows = read('modules.tsv')
    need(len(rows)==68,'Module count')
    for m in rows:
        recs = con.execute('select * from module_queue where module=? and source_sha256=? and path=? and layer="native"',
                           (m['module'],m['sha256'],m['file'])).fetchall()
        need(len(recs)==1,m['module'])
    print('Native module name, path and SHA-256 match all 68 module_queue entries.')
    named = {r['declaration']:r for r in read('anchors.tsv')}
    found = {k:(p,f,l) for k,p,f,l in con.execute('select anchor_id,path,line,end_line from anchors where layer="native"') if k in named}
    stats = Counter()
    for k,x in named.items():
        if k not in found:
            status = 'declaration name absent from the anchor index'
        else:
            file,line,e = found[k]
            need((file,e)==(x['file'],x['last']) and int(line)<=int(x['first']),k)
            status = 'same path and range' if line==x['first'] else 'same path and end, catalogue starts earlier'
        stats[status] += 1
        print(k,status,sep='\t')
    for k,v in sorted(stats.items()):
        print(v,k)
    con.close()
