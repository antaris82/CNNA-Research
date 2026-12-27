import csv,hashlib,json,pathlib,subprocess,sys,time
root=pathlib.Path('integration-post-maintenance-32a653f0').resolve()
plan=json.loads(pathlib.Path('post-maintenance-glossary-preflight.json').read_text());base=plan['base']
assert subprocess.check_output(['git','-C',str(root),'rev-parse','HEAD'],text=True).strip()==base
sys.path.insert(0,str(root/'knowledge'));from review_identity import KernelClosure
sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
start=time.monotonic()
graph=KernelClosure(root/'knowledge/host0206/environment.tsv.gz',sorted((root/'knowledge/integrations').glob('*/environment_added.tsv')))
print('native graph',len(graph.nodes),'construction seconds',round(time.monotonic()-start,2),flush=True)
cache={};out={};mismatches=[]
for cid,b in plan['blocks'].items():
 d=root/'candidates'/cid/b['claim']; assert sha(d/'MANIFEST.json')==b['manifest_sha256']; assert sha(d/(cid+'.md'))==b['doc_sha256']; assert sha(root/b['acceptance'])==b['acceptance_sha256']; seen=set();mis=[]
 for p in sorted(d.glob('endpoints-*.tsv')):
  for e in csv.DictReader(p.open(newline=''),delimiter='\t'):
   n=e['FQN']; assert n not in seen,(cid,n);seen.add(n);path=e['path'];
   if path not in cache:
    source=root/path;cache[path]=(sha(source),len(source.read_text().splitlines())) if source.is_file() else (None,0)
   h,lines=cache[path];row=graph.nodes.get(n);issues=[]
   if h!=e['sha256']:issues.append('source_sha256')
   try:
    if not 1<=int(e['start'])<=int(e['declaration_end'])<=lines:issues.append('source_range')
   except (ValueError,TypeError):issues.append('source_range')
   if row is None:issues.append('missing_native')
   else:
    if (row[0],row[4],row[5])!=(e['module'],e['type_hash'],e['value_hash']):issues.append('module/type/value')
    if graph.digest(n)!=e['closure_hash']:issues.append('closure')
   if issues:mis.append({'name':n,'issues':issues,'path':path})
 out[cid]={'candidate_digest':b['manifest_sha256'],'native_endpoint_pins':len(seen),'mismatches':mis}
 print(cid,len(seen),'mismatches',len(mis),flush=True);mismatches.extend((cid,m) for m in mis)
 assert seen,cid
result={'status':'READ_ONLY_GLOSSARY_NATIVE_PIN_CHECK','base':base,'canonical_native_graph_constants':len(graph.nodes),'blocks':out,'native_endpoint_pins_total':sum(x['native_endpoint_pins'] for x in out.values()),'unique_source_paths':len(cache),'mismatches':mismatches,'scope':'Canonical existing export graph only; no new Lean declaration, no fresh host replay, no independent candidate verification or publication. Historical pins checked separately. No catalogue claims expanded.'}
pathlib.Path('post-maintenance-glossary-native-pins.json').write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n');print('RESULT',result['native_endpoint_pins_total'],len(mismatches),flush=True)
assert not mismatches
