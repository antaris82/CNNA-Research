"""Read-only coverage audit of migrations 0024–0033; run after canonical rebuild."""
from collections import Counter
import csv, hashlib, json, sqlite3, subprocess, sys
from pathlib import Path
BASE='7b1e05bab1d148612fb7f61ffd3d848d3bb28419'
TREE='01f102c1f7ffc54dbeb6b9e7d42d32067ad5a28b'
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
 assert one(c,'select * from _review_changes where id=?','CL-14')['claim_id']=='7cb502e79a4449d89a23f4c3bad73e5a'
 all_migs=[]; claims=[]; modules=[]; anchors=[]; links=[]; statements=[]; source_maps=[]; unavailable=[]; excluded=[]; acceptances=[]; optional=[]; source_encodings=Counter()
 rcps={p:json.loads(p.read_bytes()) for p in Path('knowledge/integrations').glob('*.json')}
 for seq in range(24,34):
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
   ap=binding['acceptance_event']
   if '/' not in ap:
    matches=list(Path('knowledge/events').glob('*/'+ap+'.json')); assert len(matches)==1,(cl,ap); ap=matches[0].as_posix()
   ab=tracked(ap); ae=json.loads(ab); assert sha(ab)==binding['acceptance_sha256']
   assert ae['change_id']==cl and ae['claim_id']==claim and ae['state']=='candidate_accepted' and ae['resolution_revision']==receipt['candidate_sha256'] and ae['actor'] not in manifest['proof_authors'],cl
   assert state['resolution_verifier'] not in manifest['proof_authors'] and state['resolution_verifier']!=state['integrator'],cl
   acceptances.append((cl,claim,ap,sha(ab),ae['actor'],state['integrator'],state['resolution_verifier']))
   env={ (r['module'],r['name']):r for r in rows(rp.with_suffix('')/'environment_added.tsv') if r['record']=='C' }
   ms=binding['modules']; assert set(ms).isdisjoint(coll)
   assert set(ms)=={m for m,n in env},(cl,set(ms),{m for m,n in env})
   assert all(globenv[k]==v for k,v in env.items()),cl
   cs=Counter(); direct=set(); linked_count=0; own_count=0; support_count=0
   for m,info in sorted(ms.items()):
    path=info; assert mig['modules'][m]==path,m
    src=tracked(path); d=sha(src); assert d==binding['files'][path]['new_sha256'],m
    assert sha(git('show',f"{receipt['source_commit']}:{path}"))==d,m
    mapping=binding.get('source_mapping')
    if isinstance(mapping,dict):
     mp=mapping[m]; op=mp['origin']; od=mp['original_sha256']; assert mp['mapped_sha256']==d and mp['path']==path
    elif isinstance(mapping,list):
     mp=one_map=[r for r in mapping if r['module']==m]; assert len(mp)==1,m; mp=mp[0]
     op=mp.get('source_path',mp.get('source')); od=mp['source_sha256']; assert mp['sha256']==d and mp['path']==path
    else:
     # Older receipts give exact output hashes but omit individual source paths.
     candidates=[f for f,h in manifest['files'].items() if f.endswith('.lean') and [x for x in (manifest_path.parent/f).read_text().splitlines() if not x.startswith('import ')]==[x for x in src.decode().splitlines() if not x.startswith('import ')]]
     assert len(candidates)==1,(cl,m,candidates)
     op=(manifest_path.parent/candidates[0]).as_posix(); od=manifest['files'][candidates[0]]
    own=op.startswith(manifest_path.parent.as_posix()+'/')
    if own:
     key=op[len(manifest_path.parent.as_posix())+1:]; assert manifest['files'][key]==od,m; own_count+=1
    else: support_count+=1
    if ':' in op:
     rev,srcpath=op.split(':',1)
     if rev=='Review-e43c4db4.zip': rev='e43c4db4'
     try: orig=git('show',f'{rev}:{srcpath}')
     except subprocess.CalledProcessError: orig=None
    else:
     orig=tracked(op) if Path(op).is_file() else None
    if orig is None:
     unavailable.append((seq,cl,m,op,od,'original_not_recovered')); ident='unverified'
    else:
     assert sha(orig)==od,(cl,m,op,sha(orig),od)
     def body(b): return [x for x in b.decode().splitlines() if not x.startswith('import ')]
     ident=int(body(src)==body(orig))
    source_maps.append((seq,cl,m,op,od,path,d,'sealed' if own else 'support',ident))
    q=one(c,'select * from module_queue where module=?',m); assert (q['path'],q['source_sha256'],q['layer'])==(path,d,'native'),m
    aa=list(c.execute("select a.*,s.release_status,i.binding_completeness from anchors a left join _review_status s on a.anchor_id=s.target_id and s.target_kind='anchor' left join _review_identity i on a.anchor_id=i.target_id and i.target_kind='anchor' where a.module=? order by a.line,a.anchor_id",(m,)))
    assert len(aa)==int(q['canonical_anchor_count']),m
    lines=src.decode().splitlines(); ml=0; lnk=0
    for a in aa:
     aid=a['anchor_id']; lo,hi=int(a['line']),int(a['end_line'])
     assert a['source_sha256']==d and a['path']==path and 0<lo<=hi<=len(lines),aid
     source_text='\n'.join(lines[lo-1:hi]).strip(); stored=a['source'].strip(); assert source_text==stored or source_text==stored.replace('\\n','\n'),aid; source_encodings['literal' if stored==source_text else 'escaped_newline']+=1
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
 for co in ('CL-322','CL-323'):
  st=one(c,'select * from _review_changes where id=?',co); rp=Path(st['integration_receipt']); receipt=read(rp); binding=read(rp.with_suffix('')/'INTEGRATION.json')
  assert st['status']=='closed' and binding['registered_production_modules_added']==binding['environment_rows_added']==0
  assert receipt['change_id']==co and sha(tracked(rp))==st['resolution_revision'] and receipt['candidate_sha256']==st['candidate_digest']
  manp=Path(binding['candidate_manifest']); mb=tracked(manp); man=json.loads(mb); assert sha(mb)==receipt['candidate_sha256']
  for f,d in man['files'].items(): assert sha(tracked(manp.parent/f))==d,(co,f)
  for p,d in receipt['evidence'].items(): assert sha(tracked(p))==d,(co,p)
  ab=tracked(binding['acceptance_path']); ae=json.loads(ab);assert sha(ab)==binding['acceptance_sha256'] and ae['claim_id']==st['claim_id'] and ae['resolution_revision']==receipt['candidate_sha256'] and ae['actor'] not in man['proof_authors']
  assert st['resolution_verifier'] not in man['proof_authors'] and st['resolution_verifier']!=st['integrator']
  for mp in binding['source_mapping']:
   dst=tracked(mp['path']); orig=git('show',f"{mp['source_commit']}:{mp['source_path']}")
   assert sha(dst)==mp['sha256'] and sha(orig)==mp['source_sha256']
   assert [x for x in dst.decode().splitlines() if not x.startswith('import ')]==[x for x in orig.decode().splitlines() if not x.startswith('import ')],mp
   assert not list(c.execute('select * from module_queue where path=?',(mp['path'],)))
   optional.append((co,st['claim_id'],mp['module'],mp['path'],mp['sha256'],mp['source_commit'],mp['source_path'],mp['source_sha256'],st['resolution_verifier']))
  acceptances.append((co,st['claim_id'],binding['acceptance_path'],sha(ab),ae['actor'],st['integrator'],st['resolution_verifier']))
 dump(out,'optional.tsv','claim claim_id module path sha256 source_commit source_path source_sha256 verifier',optional)
 dump(out,'acceptances.tsv','claim claim_id acceptance_path acceptance_sha256 acceptor integrator verifier',acceptances)
 dump(out,'migrations.tsv','migration claims modules anchors constants migration_sha256 source_commit host_commit',all_migs)
 dump(out,'claims.tsv','migration claim claim_id status candidate_sha256 receipt_sha256 integrator proof_authors resolution_verifier modules sealed_modules support_modules anchors constants linked_anchors direct_records anchor_states blocking_children description',claims)
 dump(out,'modules.tsv','migration claim module path sha256 anchors links linked_anchors inventory_status semantic_complete',modules)
 dump(out,'anchors.tsv','migration claim module anchor start end type_hash value_hash release_status direct_records',anchors)
 dump(out,'records.tsv','migration claim module anchor record role release_status paper_status catalogue_review_status',links)
 dump(out,'statements.tsv','migration claim module anchor path start end statement',statements)
 dump(out,'unavailable.tsv','migration claim module source source_sha256 status',unavailable)
 dump(out,'source_maps.tsv','migration claim module input input_sha256 registered_path registered_sha256 source_kind non_import_lines_identical',source_maps)
 print('BASE',BASE,'TREE',TREE)
 print('migrations',len(all_migs),'claims',len(claims),'modules',len(modules),'anchors',len(anchors),'theorem statements',len(statements))
 print('states',dict(Counter(r[3] for r in claims)))
 print('anchor states',dict(Counter(r[8] for r in anchors)))
 print('anchors directly linked',sum(bool(r[9]) for r in anchors),'non-import-identical source maps',sum(r[-1]==1 for r in source_maps),'/',len(source_maps))
 print('source encodings',dict(source_encodings),'optional isolated modules',len(optional),'acceptance bindings',len(acceptances))
 print('COVERAGE_AUDIT_PASS')
if __name__=='__main__': main(Path(sys.argv[1]))
