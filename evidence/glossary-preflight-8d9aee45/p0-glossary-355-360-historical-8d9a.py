import csv,hashlib,json,pathlib,sqlite3,subprocess,re,collections
root=pathlib.Path('open-work-8ce5bbc3').resolve();base='8d9aee45f4916318da2904c3c5ccb50fb9757c4d';db=sqlite3.connect('file:'+str(root/'knowledge/RESEARCH.sqlite')+'?mode=ro',uri=True);db.row_factory=sqlite3.Row
sha=lambda b:hashlib.sha256(b).hexdigest(); cache={}; report={}
def get(rev,p):
 k=(rev or base,p)
 if k not in cache:
  if not p or not re.fullmatch('[0-9a-f]{40}',k[0]):cache[k]=None
  else:
   v=subprocess.run(['git','-C',str(root),'show',k[0]+':'+p],capture_output=True);cache[k]=sha(v.stdout) if v.returncode==0 else None
 return cache[k]
for i in range(355,361):
 cid='CL-'+str(i);r=db.execute('SELECT candidate_dir,status FROM _review_changes WHERE id=?',(cid,)).fetchone();assert r['status']=='candidate_accepted';d=root/r['candidate_dir']; counts=collections.Counter();errors=[];changed=[]
 def chk(rev,path,h,kind):
  counts[kind]+=1;actual=get(rev,path)
  if not h or actual!=h: errors.append(dict(kind=kind,rev=rev,path=path,expected=h,actual=actual))
 for p in sorted(d.glob('source-documents*.tsv')):
  for e in csv.DictReader(p.open(),delimiter='\t'):
   chk(e.get('revision') or e.get('rev'),e['path'],e['sha256'],'paper_doc');
   if get(None,e['path'])!=e['sha256']:changed.append(e['path'])
 for p in sorted(d.glob('comparison*.tsv')):
  for e in csv.DictReader(p.open(),delimiter='\t'):
   chk(e.get('source_revision') or e.get('checked_revision') or e.get('revision'),e['path'],e.get('source_sha256') or e.get('sha256'),'comparison_source')
   if e.get('receipt'):
    counts['comparison_receipt']+=1
    try:
     rec=json.loads((root/e['receipt']).read_text()); assert rec['source_commit']==(e.get('receipt_source_revision') or e.get('receipt_revision')) and rec['change_id']==e['obligation']; assert rec['evidence'].get(e['archived_axiom_log'])==e['log_sha256'];chk(None,e['archived_axiom_log'],e['log_sha256'],'comparison_log')
    except Exception as exc:errors.append(dict(kind='comparison_receipt',path=e['receipt'],error=str(exc)))
 for p in sorted(d.glob('sealed-support-endpoints*.tsv')):
  for e in csv.DictReader(p.open(),delimiter='\t'):
   chk(e['source_revision'],e['historical_source'],e['source_sha256'],'sealed_support_source'); chk(None,e['pin_ledger'],e['pin_ledger_sha256'],'sealed_support_ledger');chk(None,e['archived_axiom_log'],e['log_sha256'],'sealed_support_log')
   # Candidate identity tied by the original sealed ledger location.
   cdir=str(pathlib.PurePosixPath(e['pin_ledger']).parent);chk(None,cdir+'/MANIFEST.json',e['digest'],'sealed_support_manifest')
 for p in sorted(d.glob('seed-candidate-bindings*.tsv')):
  for e in csv.DictReader(p.open(),delimiter='\t'):
   chk(None,e['candidate_dir']+'/MANIFEST.json',e['manifest_digest'],'seed_manifest');chk(None,e['candidate_dir']+'/REPORT.md',e['report_sha256'],'seed_report')
   if e.get('integration_receipt'):chk(None,e['integration_receipt'],e['receipt_sha256'],'seed_receipt')
 report[cid]={'counts':dict(counts),'errors':errors,'changed_paper_docs':sorted(set(changed))};print(cid,dict(counts),'errors',len(errors),'changed docs',len(set(changed)),flush=True)
pathlib.Path('p0-glossary-355-360-historical-8d9a.json').write_text(json.dumps({'base':base,'blocks':report,'scope':'Historical source/document/comparison and sealed candidate ledger pins only; no new native endpoint or semantic verification'},indent=2)+'\n');print('sum',dict(sum((collections.Counter(x['counts']) for x in report.values()),collections.Counter())),'errors',sum(len(x['errors']) for x in report.values()),'unique git lookup',len(cache))
