import csv,hashlib,json,pathlib,subprocess,re,collections,time
root=pathlib.Path('integration-post-maintenance-32a653f0').resolve()
plan=json.loads(pathlib.Path('post-maintenance-glossary-preflight.json').read_text());base=plan['base'];assert subprocess.check_output(['git','-C',str(root),'rev-parse','HEAD'],text=True).strip()==base
sha=lambda b:hashlib.sha256(b).hexdigest(); cache={}; report={}
# Exact original object retrieval via the stock Git batch reader; no reconstruction of bytes.
proc=subprocess.Popen(['git','-C',str(root),'cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
def get(rev,p):
 k=(rev or base,p)
 if k not in cache:
  if not p or not re.fullmatch('[0-9a-f]{40}',k[0]) or '\n' in p:cache[k]=None
  else:
   proc.stdin.write((k[0]+':'+p+'\n').encode());proc.stdin.flush();h=proc.stdout.readline().split();
   if len(h)!=3 or h[1]!=b'blob':cache[k]=None
   else:
    n=int(h[2]); data=proc.stdout.read(n);assert len(data)==n and proc.stdout.read(1)==b'\n';cache[k]=sha(data)
 return cache[k]
for cid,b in plan['blocks'].items():
 d=root/'candidates'/cid/b['claim'];assert sha((d/'MANIFEST.json').read_bytes())==b['manifest_sha256'];counts=collections.Counter();errors=[];changed=[]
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
   cdir=str(pathlib.PurePosixPath(e['pin_ledger']).parent);chk(None,cdir+'/MANIFEST.json',e['digest'],'sealed_support_manifest')
 for p in sorted(d.glob('seed-candidate-bindings*.tsv')):
  for e in csv.DictReader(p.open(),delimiter='\t'):
   chk(None,e['candidate_dir']+'/MANIFEST.json',e['manifest_digest'],'seed_manifest');chk(None,e['candidate_dir']+'/REPORT.md',e['report_sha256'],'seed_report')
   if e.get('integration_receipt'):chk(None,e['integration_receipt'],e['receipt_sha256'],'seed_receipt')
 report[cid]={'counts':dict(counts),'errors':errors,'changed_paper_docs':sorted(set(changed))};print(cid,dict(counts),'errors',len(errors),'changed docs',len(set(changed)),flush=True)
proc.stdin.close();assert proc.wait()==0
result={'base':base,'blocks':report,'scope':'Historical source/document/comparison and sealed candidate ledger pins only; no new native endpoint or semantic verification','totals':dict(sum((collections.Counter(x['counts']) for x in report.values()),collections.Counter())),'errors':sum(len(x['errors']) for x in report.values()),'unique_git_lookup':len(cache)}
pathlib.Path('post-maintenance-glossary-historical-pins.json').write_text(json.dumps(result,indent=2)+'\n');print(result['totals'],'errors',result['errors'],'unique git lookup',len(cache));assert not result['errors']
