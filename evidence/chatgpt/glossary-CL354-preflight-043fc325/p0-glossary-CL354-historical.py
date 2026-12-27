import csv,hashlib,json,pathlib,sqlite3,subprocess,re,collections
root=pathlib.Path('group2-refresh-base-95306ebd').resolve();db=sqlite3.connect(root/'knowledge/RESEARCH.sqlite');db.row_factory=sqlite3.Row
sha=lambda b:hashlib.sha256(b).hexdigest(); cache={}; current={}; report={}
def get_current(p):
 if p not in current:
  q=root/p; current[p]=sha(q.read_bytes()) if q.is_file() else None
 return current[p]
def get_historical(rev,p):
 key=(rev,p)
 if key not in cache:
  if not re.fullmatch('[0-9a-f]{40}',rev or ''):cache[key]=None
  else:
   v=subprocess.run(['git','-C',str(root),'show',rev+':'+p],capture_output=True);cache[key]=sha(v.stdout) if v.returncode==0 else None
 return cache[key]
for r in db.execute("SELECT id,candidate_dir FROM _review_changes WHERE id='CL-354' AND status='candidate_verified' AND candidate_build_status='no_lean_change' AND proof_authors='dot'"):
 d=root/r['candidate_dir'];cid=r['id'];counts=collections.Counter();errors=[];changed_docs=[]
 for p in sorted(d.glob('source-documents*.tsv')):
  with p.open(newline='') as f:
   for e in csv.DictReader(f,delimiter='\t'):
    path=e['path'];h=e['sha256'];rev=e.get('revision') or e.get('rev');counts['paper_doc_pins']+=1
    if get_historical(rev,path)!=h:errors.append({'file':p.name,'path':path,'reason':'historical_doc_hash','rev':rev,'recorded':h,'actual':get_historical(rev,path)})
    if get_current(path)!=h:changed_docs.append({'path':path,'rev':rev,'recorded':h,'current':get_current(path)})
 for p in sorted(d.glob('comparison*.tsv')):
  with p.open(newline='') as f:
   for e in csv.DictReader(f,delimiter='\t'):
    counts['comparison_rows']+=1;path=e['path'];h=e.get('source_sha256') or e.get('sha256');rev=e.get('source_revision') or e.get('checked_revision');actual=get_historical(rev,path) if rev else get_current(path)
    if actual!=h:errors.append({'file':p.name,'path':path,'reason':'comparison_source_hash','rev':rev,'recorded':h,'actual':actual})
    rp=e.get('receipt');log=e.get('archived_axiom_log');lh=e.get('log_sha256');rv=e.get('receipt_source_revision') or e.get('receipt_revision')
    if rp:
     counts['comparison_receipt_pins']+=1
     try:
      receipt=json.loads((root/rp).read_text()); assert receipt['source_commit']==rv and receipt['change_id']==e['obligation']; assert receipt['evidence'].get(log)==lh and get_current(log)==lh
     except Exception as exc:errors.append({'file':p.name,'path':path,'reason':'archived_receipt_or_log_binding','receipt':rp,'log':log,'error':str(exc)})
 report[cid]={'counts':dict(counts),'errors':errors,'changed_paper_docs':changed_docs};print(cid,dict(counts),'errors',len(errors),'paper docs changed since audit',len(changed_docs),flush=True)
pathlib.Path('p0-glossary-CL354-historical-043fc325.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n');print('sum',dict(sum((collections.Counter(x['counts']) for x in report.values()),collections.Counter())),'errors',sum(len(x['errors']) for x in report.values()),'changed paper docs',sum(len(x['changed_paper_docs']) for x in report.values()),flush=True)
