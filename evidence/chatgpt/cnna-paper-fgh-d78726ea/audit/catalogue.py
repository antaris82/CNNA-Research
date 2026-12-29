from pathlib import Path
import collections,csv,hashlib,sqlite3,re,sys,json
root=Path(sys.argv[1]).resolve()
out=Path(sys.argv[2]).resolve()
audit=Path(__file__).resolve().parent
out.mkdir(exist_ok=True,parents=True)
db=sqlite3.connect('file:'+str(root/'knowledge/RESEARCH.sqlite')+'?mode=ro',uri=True)
db.row_factory=sqlite3.Row
def table(name,header,rows):
 with (out/(name+'.tsv')).open('w',newline='',encoding='utf-8') as fp:
    w=csv.writer(fp,delimiter='\t',lineterminator='\n')
    w.writerow(header.split())
    for row in rows:w.writerow([' '.join(str(v or '').split()) if v!=0 else 0 for v in row])
def rows(f):
 with (audit/(f+'.tsv')).open(encoding='utf-8') as fp:return list(csv.DictReader(fp,delimiter='\t'))
an=rows('anchors')
groups=collections.defaultdict(set)
mods=collections.defaultdict(set)
for a in an:
 mods[a['module']].add(a['group'])
 for n in a['CL'].split(','):groups[n if n.startswith('P') else 'CL-'+n.zfill(2)].add(a['group'])
def xref(i):return ' '.join(sorted(groups[i]))
d=list(db.execute('select * from _review_changes order by cast(substr(id,4) as integer),id'))
table('changes','id status association review_group subject latest reservation candidate_dir receipt',((a['id'],a['status'],'selected context' if xref(a['id']) else 'index only',xref(a['id']),a['description'].split(' | ')[0][:220],a['latest'],a['claim_id'],a['candidate_dir'],a['integration_receipt']) for a in d))
print('changes',len(d),'conflicts',db.execute('select count(*) from _review_conflicts').fetchone()[0],collections.Counter(a['status'] for a in d))
print('unresolved change references',sorted(set(k for k in groups if k.startswith('CL'))-set(a['id'] for a in d)))
rp={}
for s in (root/'knowledge/reports/PAPER_INTERFACES.md').read_text().splitlines():
 if not re.match(r'^\| (F0-A1|A|B|C|D1|D2|E|F) \| [0-9, –]+ \| [0-9]+ \| [0-9]+ \|',s):continue
 for m in s.split('|')[2].strip().split(', '):
    bounds=m.split('–')
    for n in range(int(bounds[0]),int(bounds[-1])+1):rp[f'P{n:02}']=s.split('|')[1].strip()
bridges={'P01':'G01 G02','P02':'G02','P03':'F03 H01 H03','P04':'G15','P05':'G15','P10':'H05','P48':'F08','P86':'F04','P88':'F18','P145':'F14','P146':'F12','P147':'F12 F14','P148':'F12','P149':'F05 F06'}
refs=collections.defaultdict(set)
for u,v in db.execute('select record_id,anchor_id from record_anchor_links'):refs[u].add(v)
owned=collections.defaultdict(set)
for a in an:
 if a['catalogue_id']:owned[a['catalogue_id']].add(a['group'])
pp=[]
for a in db.execute("select id,topic,release_status,scope from records join _review_status on id=target_id and target_kind='record' where kind='problem_profile' order by cast(substr(id,2) as integer)"):
 i=a[0];matched=sorted({k for v in refs[i] for k in owned[v]})
 pp.append([i,a[1],a[2],rp.get(i,'post-baseline'),len(refs[i]),' '.join(matched),bridges.get(i,''),a[3]])
table('profiles','profile topic record_status original_routing catalogue_links identical_anchor_groups thematic_cross_reference catalogue_scope',pp)
print('profiles',len(pp),'baseline routing',len(rp))
mm=[]
for a in db.execute("select layer,module,path,source_sha256,canonical_anchor_count,status,release_status from module_queue join _review_status on module=target_id and target_kind='module' order by layer,module"):
 f=root/a[2]
 digest=hashlib.sha256(f.read_bytes()).hexdigest()
 if digest!=a[3]:raise ValueError((str(f),a[3],digest))
 mm.append(list(a)+[' '.join(sorted(mods[a[1]]))])
table('registered','layer module path sha256 catalogued_anchors review_depth release_status cited_by',mm)
print('registered and byte-matched',collections.Counter(a[0] for a in mm))
print('catalogue release is not manuscript release')
