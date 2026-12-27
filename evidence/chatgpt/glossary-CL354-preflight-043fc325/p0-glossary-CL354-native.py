import csv, hashlib, json, pathlib, sqlite3, sys, collections
root=pathlib.Path('group2-refresh-base-95306ebd').resolve();sys.path.insert(0,str(root/'knowledge'));from review_identity import KernelClosure
sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
conn=sqlite3.connect(root/'knowledge/RESEARCH.sqlite');conn.row_factory=sqlite3.Row
assert not conn.execute('select 1 from _review_conflicts').fetchone()
rows=list(conn.execute("SELECT * FROM _review_changes WHERE id='CL-354' AND status='candidate_verified' AND candidate_build_status='no_lean_change' AND proof_authors='dot'")); assert len(rows)==1
k=KernelClosure(root/'knowledge/host0206/environment.tsv.gz',sorted((root/'knowledge/integrations').glob('*/environment_added.tsv')))
print('native graph',len(k.nodes),'verified glossary blocks',len(rows),flush=True)
cache={}; counts={}; out={}; all_mismatches=[]
for r in rows:
 cid=r['id'];d=root/r['candidate_dir'];mf=json.load(open(d/'MANIFEST.json'));assert sha(d/'MANIFEST.json')==r['candidate_digest']; assert mf['proof_authors']==['dot']; assert r['candidate_verifier']=='claude' and r['candidate_acceptor'] is None;assert set(mf['files'])=={str(p.relative_to(d)) for p in d.rglob('*') if p.is_file() and p.name!='MANIFEST.json'};assert all(sha(d/p)==h for p,h in mf['files'].items());doc=d/(cid+'.md');assert doc.is_file();assert not (root/'knowledge/reports/PAPER_GLOSSARY'/doc.name).exists();acc=root/f'knowledge/events/claude/{r["latest"]}.json';a=json.load(open(acc));assert a['state']=='candidate_verified' and a['resolution_revision']==r['candidate_digest']; seen=set(); records=set(); mis=[]; endpoints=0
 for p in sorted(d.glob('endpoints-*.tsv')):
  with p.open(newline='') as f:
   for e in csv.DictReader(f,delimiter='\t'):
    n=e['FQN']; assert n not in seen,(cid,n);seen.add(n);endpoints+=1
    if e['path'] not in cache:
     source=root/e['path'];cache[e['path']]=(sha(source),len(source.read_text().splitlines())) if source.is_file() else (None,0)
    h,lines=cache[e['path']];row=k.nodes.get(n);issues=[]
    if h!=e['sha256']:issues.append('source_sha256')
    try:
     if not 1<=int(e['start'])<=int(e['declaration_end'])<=lines:issues.append('source_range')
    except (ValueError,TypeError): issues.append('source_range')
    if row is None:issues.append('missing_native')
    else:
     if (row[0], row[4],row[5])!=(e['module'],e['type_hash'],e['value_hash']):issues.append('module/type/value')
     if k.digest(n)!=e['closure_hash']:issues.append('closure')
    if issues:mis.append({'name':n,'issues':issues,'path':e['path']})
    for v in (e.get('records') or '').replace(';',',').split(','):
     if v.strip() and conn.execute('select 1 from records where id=?',(v.strip(),)).fetchone():records.add(v.strip())
 out[cid]={'candidate_digest':r['candidate_digest'],'claim':r['claim_id'],'doc_sha256':sha(doc),'verification':str(acc.relative_to(root)),'verification_sha256':sha(acc),'manifest_files':len(mf['files']),'native_endpoints':endpoints,'mismatches':mis,'catalogue_records':sorted(records)}
 print(cid,len(mf['files']),endpoints,'mismatches',len(mis),'records',len(records),flush=True);all_mismatches.extend((cid,m) for m in mis)
result={'status':'READ_ONLY_GLOSSARY_PREFLIGHT','base':'043fc325d128298b51a8596ae2d09e905eaf7f14','blocks':out,'manifest_files_total':sum(x['manifest_files'] for x in out.values()),'native_endpoint_pins_total':sum(x['native_endpoints'] for x in out.values()),'mismatches':all_mismatches,'scope':'Manifest/doc/acceptance binding and existing native source SHA, source ranges, module/type/value/closure against canonical additive kernel export only. Not a fresh Lean replay, semantic verification, receipt or publication. Historical comparison and paper-source pins still need separate check.'}
pathlib.Path('p0-glossary-CL354-native-043fc325.json').write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n');print({k:v for k,v in result.items() if k not in ('blocks','mismatches','scope')},'mismatches',len(all_mismatches),flush=True)
