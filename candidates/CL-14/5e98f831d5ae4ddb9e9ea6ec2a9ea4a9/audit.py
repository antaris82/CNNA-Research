"""Read-only coverage audit of migrations 0020–0023; run after canonical rebuild."""
from collections import Counter
import csv, hashlib, json, sqlite3, subprocess, sys
from pathlib import Path
BASE='1c5c359ad7b9b34c4fccdc6757446ecd67ae93be'
TREE='c59d23f8e919ca3bb9eab2d4a0e889c02dd050e6'
def git(*a): return subprocess.check_output(['git',*a])
def sha(b): return hashlib.sha256(b).hexdigest()
def tracked(p,rev=BASE):
 p=Path(p); b=p.read_bytes()
 assert b==git('show',f'{rev}:{p.as_posix()}'),(rev,str(p))
 return b
def read(p): return json.loads(tracked(p))
def rows(p): return list(csv.DictReader(tracked(p).decode().splitlines(),delimiter='\t'))
def dump(out,p,header,data):
 with (out/p).open('w',newline='') as f:
  w=csv.writer(f,delimiter='\t',lineterminator='\n'); w.writerow(header.split());w.writerows(data)
def one(c,q,*args):
 r=list(c.execute(q,args)); assert len(r)==1,(q,args,len(r));return r[0]
def main(out):
 assert git('rev-parse','HEAD').decode().strip()==BASE
 assert git('rev-parse','HEAD^{tree}').decode().strip()==TREE
 c=sqlite3.connect('file:knowledge/RESEARCH.sqlite?mode=ro',uri=True);c.row_factory=sqlite3.Row
 assert one(c,'select * from _review_changes where id=?','CL-14')['claim_id']=='5e98f831d5ae4ddb9e9ea6ec2a9ea4a9'
 all_migs=[]; claims=[]; modules=[]; anchors=[]; links=[]; statements=[]; source_maps=[]
 rcps={p:json.loads(p.read_bytes()) for p in Path('knowledge/integrations').glob('*.json')}
 for seq in range(20,24):
  root=Path('knowledge/config_migrations')/f'{seq:04}'
  mig=read(root.with_suffix('.json')); assert seq==mig['sequence']
  assert sha(tracked(root.parent/f'{seq-1:04}.json'))==mig['previous']
  for p,d in mig['evidence'].items(): assert sha(tracked(root/p))==d,p
  globenv={ (r['module'],r['name']):r for r in rows(root/'environment.tsv') if r['record']=='C' and r['module'] in mig['modules'] }
  subset=[(p,v) for p,v in rcps.items() if v['source_commit'] in (mig['source_commit'],mig['host_commit'])]
  coll=set(); miganchors=0; migconstants=0
  for rp,receipt in sorted(subset,key=lambda t:t[1]['change_id']):
   assert tracked(rp)==rp.read_bytes()
   cl=receipt['change_id']; claim=rp.stem
   state=one(c,'select * from _review_changes where id=?',cl)
   assert state['claim_id']==claim and state['candidate_digest']==receipt['candidate_sha256'] and state['integration_receipt']==rp.as_posix(),cl
   assert sha(tracked(rp))==state['resolution_revision'],cl
   manifest_path=Path(state['candidate_dir'])/'MANIFEST.json'; raw=tracked(manifest_path);manifest=json.loads(raw)
   assert sha(raw)==receipt['candidate_sha256'],cl
   for f,d in manifest['files'].items(): assert sha(tracked(manifest_path.parent/f))==d,(cl,f)
   for p,d in receipt['evidence'].items(): assert sha(tracked(p))==d,(cl,p)
   binding=read(rp.with_suffix('')/'INTEGRATION.json'); assert binding['candidate_sha256']==receipt['candidate_sha256'] and binding['claim_id']==claim
   env={ (r['module'],r['name']):r for r in rows(rp.with_suffix('')/'environment_added.tsv') if r['record']=='C' }
   ms=binding['modules']; assert set(ms).isdisjoint(coll)
   assert set(ms)=={m for m,n in env},(cl,set(ms),{m for m,n in env})
   assert all(globenv[k]==v for k,v in env.items()),cl
   cs=Counter(); direct=set(); linked_count=0; own_count=0; support_count=0
   for m,info in sorted(ms.items()):
    path=info['path']; assert mig['modules'][m]==path,m
    src=tracked(path); d=sha(src); assert d==info['sha256'],m
    assert sha(git('show',f'{receipt["source_commit"]}:{path}'))==d,m
    orig=tracked(info['input']); d_orig=sha(orig); assert d_orig==info['input_sha256'],m
    own=Path(info['input']).parent==manifest_path.parent
    if own:
     assert manifest['files'][Path(info['input']).name]==d_orig,m; own_count+=1
    else: support_count+=1
    def body(b): return [x for x in b.decode().splitlines() if not x.startswith('import ')]
    ident=body(src)==body(orig)
    source_maps.append((seq,cl,m,info['input'],d_orig,path,d,'sealed' if own else 'support',int(ident)))
    q=one(c,'select * from module_queue where module=?',m); assert (q['path'],q['source_sha256'],q['layer'])==(path,d,'native'),m
    aa=list(c.execute("select a.*,s.release_status,i.binding_completeness from anchors a left join _review_status s on a.anchor_id=s.target_id and s.target_kind='anchor' left join _review_identity i on a.anchor_id=i.target_id and i.target_kind='anchor' where a.module=? order by a.line,a.anchor_id",(m,)))
    assert len(aa)==int(q['canonical_anchor_count']),m
    lines=src.decode().splitlines(); ml=0; lnk=0
    for a in aa:
     aid=a['anchor_id']; lo,hi=int(a['line']),int(a['end_line'])
     assert a['source_sha256']==d and a['path']==path and 0<lo<=hi<=len(lines),aid
     assert '\n'.join(lines[lo-1:hi]).strip()==a['source'].strip(),aid
     k=env[m,aid]; assert (k['typeHash'],k['valueHash'])==(a['type_hash'],a['value_hash']),aid
     recs=list(c.execute("select l.record_id,l.role,s.release_status,s.paper_status,s.catalogue_review_status from record_anchor_links l left join _review_status s on l.record_id=s.target_id and s.target_kind='record' where l.anchor_id=? order by l.record_id,l.role",(aid,)))
     ids=sorted({r[0] for r in recs}); direct.update(ids);ml+=len(recs);lnk+=bool(ids)
     cs[a['release_status']]+=1
     anchors.append((seq,cl,m,aid,lo,hi,a['type_hash'],a['value_hash'],a['release_status'],';'.join(ids)))
     if a['kind']=='theorem': statements.append((seq,cl,m,aid,path,lo,hi,a['statement']))
     for r in recs: links.append((seq,cl,m,aid,*r))
    linked_count+=lnk
    modules.append((seq,cl,m,path,d,len(aa),ml,lnk,q['status'],q['semantic_complete']))
   for rid in receipt['catalogue_records']:
    rec=one(c,"select r.topic,s.release_status,s.catalogue_review_status,s.paper_status from records r join _review_status s on r.id=s.target_id where r.id=? and s.target_kind='record'",rid)
    links.append((seq,cl,'CONTEXT_ONLY','',rid,'receipt_context',rec['release_status'],rec['paper_status'],rec['catalogue_review_status']))
   na=sum(cs.values()); coll.update(ms);miganchors+=na;migconstants+=len(env)
   children=[r['id']+':'+r['status'] for r in c.execute("select id,status from _review_changes where parent_id=? and blocking=1 and status!='closed' order by id",(cl,))]
   claims.append((seq,cl,claim,state['status'],receipt['candidate_sha256'],sha(tracked(rp)),state['integrator'],state['proof_authors'],state['resolution_verifier'],len(ms),own_count,support_count,na,len(env),linked_count,';'.join(sorted(direct)),json.dumps(cs,sort_keys=True),';'.join(children),state['description']))
  assert coll==set(mig['modules']),(seq,len(coll),len(mig['modules']),set(mig['modules'])-coll)
  assert migconstants==len(globenv),(seq,migconstants,len(globenv))
  all_migs.append((seq,len(subset),len(coll),miganchors,migconstants,sha(tracked(root.with_suffix('.json'))),mig['source_commit'],mig['host_commit']))
 dump(out,'migrations.tsv','migration claims modules anchors constants migration_sha256 source_commit host_commit',all_migs)
 dump(out,'claims.tsv','migration claim claim_id status candidate_sha256 receipt_sha256 integrator proof_authors resolution_verifier modules sealed_modules support_modules anchors constants linked_anchors direct_records anchor_states blocking_children description',claims)
 dump(out,'modules.tsv','migration claim module path sha256 anchors links linked_anchors inventory_status semantic_complete',modules)
 dump(out,'anchors.tsv','migration claim module anchor start end type_hash value_hash release_status direct_records',anchors)
 dump(out,'records.tsv','migration claim module anchor record role release_status paper_status catalogue_review_status',links)
 dump(out,'statements.tsv','migration claim module anchor path start end statement',statements)
 dump(out,'source_maps.tsv','migration claim module input input_sha256 registered_path registered_sha256 source_kind non_import_lines_identical',source_maps)
 print('BASE',BASE,'TREE',TREE)
 print('migrations',len(all_migs),'claims',len(claims),'modules',len(modules),'anchors',len(anchors),'theorem statements',len(statements))
 print('states',dict(Counter(r[3] for r in claims)))
 print('anchor states',dict(Counter(r[8] for r in anchors)))
 print('anchors directly linked',sum(bool(r[9]) for r in anchors),'non-import-identical source maps',sum(r[-1] for r in source_maps),'/',len(source_maps))
 print('COVERAGE_AUDIT_PASS')
if __name__=='__main__': main(Path(sys.argv[1]))
