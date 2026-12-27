"""Prepare additive existing-result glossary receipts, not an event or publication.
Prerequisites: clean exact source commit whose sole changes from the canonical base are
29 accepted glossary text blobs; fresh zero-conflict canonical replay on that base.
Use known exact receipt source on GitHub (commit parent = base). Run with local source
checkout plus explicit path to base replay DB. No protected files touched.
"""
import csv,hashlib,json,pathlib,sqlite3,sys,subprocess,re
root=pathlib.Path.cwd();work=pathlib.Path(sys.argv[1]).resolve();base=sys.argv[2];projection=pathlib.Path(sys.argv[3]).resolve()
git=lambda *a:subprocess.check_output(['git',*a],text=True).strip();source=git('rev-parse','HEAD');assert git('rev-parse','HEAD^')==base
assert not git('status','--porcelain','--untracked-files=all')
assert git('ls-remote','origin','refs/heads/main').split()==[base,'refs/heads/main']
# Toolchain and evidence compatibility are not assumed across any new native publication.
pre=json.loads((work/'post-maintenance-glossary-preflight.json').read_text());pins=json.loads((work/'post-maintenance-glossary-native-pins.json').read_text());hist=json.loads((work/'post-maintenance-glossary-historical-pins.json').read_text());context=json.loads((work/'post-maintenance-glossary-context-plan.json').read_text())
assert pre['base']==pins['base']==hist['base']==context['base'];assert not pins['mismatches'] and not hist['errors'];assert set(pre['blocks'])==set(pins['blocks'])==set(hist['blocks'])==set(context['blocks'])
if base!=pre['base']:
 # The old pin audits are reusable only across event-only additions. A code, catalogue,
 # integration, paper, or configuration change requires refreshed audits on the new base.
 changes=git('diff','--name-status',pre['base'],base).splitlines()
 assert all(re.fullmatch(r'A\tknowledge/events/(chatgpt|dot|claude)/[a-f0-9]{32}\.json',x) or re.fullmatch(r'A\tcandidates/[^/]+/[a-f0-9]{32}/.+',x) for x in changes), 'non-event/candidate changes: rerun glossary audits on exact new base'
 assert git('merge-base','--is-ancestor',pre['base'],base)==''
paths={'A\tknowledge/reports/PAPER_GLOSSARY/'+cid+'.md' for cid in pre['blocks']};assert set(git('diff','--name-status',base,source).splitlines())==paths
# SQLite is read only; it must be the genuine, freshly rebuilt projection of base.
c=sqlite3.connect('file:'+str(projection)+'?mode=ro',uri=True);c.row_factory=sqlite3.Row
assert not c.execute('SELECT 1 FROM _review_conflicts').fetchone(); assert not c.execute('SELECT 1 FROM _review_status WHERE source_matches=0').fetchone()
sys.path.insert(0,str(root/'knowledge'));from task_workflow import validate_integration
sha=lambda p: hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
dump=lambda p,x: pathlib.Path(p).write_text(json.dumps(x,indent=2,sort_keys=True,ensure_ascii=False)+'\n')
prepared=[]
for cid,b in pre['blocks'].items():
 r=c.execute('SELECT * FROM _review_changes WHERE id=?',(cid,)).fetchone();assert r['status']=='candidate_accepted' and r['candidate_digest']==b['manifest_sha256'] and r['candidate_build_status']=='no_lean_change' and r['proof_authors']=='dot' and r['candidate_verifier']==r['candidate_acceptor']=='claude'
 d=root/r['candidate_dir'];mf=json.loads((d/'MANIFEST.json').read_text());assert sha(d/'MANIFEST.json')==r['candidate_digest'];assert set(mf['files'])=={str(p.relative_to(d)) for p in d.rglob('*') if p.is_file() and p.name!='MANIFEST.json'};assert all(sha(d/f)==x for f,x in mf['files'].items())
 doc=root/'knowledge/reports/PAPER_GLOSSARY'/(cid+'.md');assert sha(doc)==sha(d/doc.name)==b['doc_sha256'];acc=root/b['acceptance'];assert sha(acc)==b['acceptance_sha256'];a=json.loads(acc.read_text());assert a['id']==r['latest'] and a['state']=='candidate_accepted' and a['resolution_revision']==r['candidate_digest'] and a['actor']=='claude'
 folder=root/'knowledge/integrations'/r['claim_id'];receipt=folder.with_suffix('.json');assert not folder.exists() and not receipt.exists()
 records=[];states=[]
 for old in (row for p in sorted(d.glob('catalogue*.tsv')) for row in csv.DictReader(p.open(newline=''),delimiter='\t')):
  ident=old['ID'];revision=old.get('revision/latest') or old.get('latest/revision');rec=c.execute("SELECT target_id,revision,catalogue_review_status,paper_status,release_status FROM _review_status WHERE target_kind='record' AND target_id=?",(ident,)).fetchone();ch=c.execute('SELECT id,status,latest FROM _review_changes WHERE id=?',(ident,)).fetchone()
  if rec and ch:
   scope=(old.get('paper/status') or old.get('paper/release status') or '').lower()
   if 'obligation' in scope:rec=None
   elif revision==rec['revision']:ch=None
   elif revision==ch['latest']:rec=None
   else:raise ValueError(f'{cid}: ambiguous historical ID {ident}')
  if rec:
   records.append(ident);states.append({'id':ident,'kind':'record','historical_catalogue_row':old,'canonical_projection_at_preflight':dict(rec),'revision_changed':bool(re.fullmatch('[a-f0-9]{64}',revision or '') and revision!=rec['revision'])})
  elif ch:states.append({'id':ident,'kind':'obligation','historical_catalogue_row':old,'canonical_projection_at_preflight':dict(ch),'event_changed':bool(re.fullmatch('[a-f0-9]{32}',revision or '') and revision!=ch['latest'])})
  else:raise ValueError(f'{cid}: unknown historical ID {ident}')
 records=sorted(set(records));assert records and set(records)==set(context['blocks'][cid]['context_records']) and len(states)==context['blocks'][cid]['catalogue_rows'];assert pins['blocks'][cid]['candidate_digest']==r['candidate_digest'] and not hist['blocks'][cid]['changed_paper_docs']
 prepared.append((cid,b,r,d,doc,acc,folder,receipt,records,states))
# Writes begin only after every candidate, current status, context and destination passed.
for cid,b,r,d,doc,acc,folder,receipt,records,states in prepared:
 folder.mkdir();(folder/'SOURCE.patch').write_bytes(subprocess.check_output(['git','diff','--binary',base,source,'--',str(doc.relative_to(root))]));
 data={'schema':1,'change_id':cid,'claim_id':r['claim_id'],'integrator':'chatgpt','proof_authors':['dot'],'independent_receipt_reviewers':['claude'],'candidate_sha256':r['candidate_digest'],'candidate_manifest':str((d/'MANIFEST.json').relative_to(root)),'candidate_report':str((d/'REPORT.md').relative_to(root)),'acceptance_event':b['acceptance'],'acceptance_sha256':b['acceptance_sha256'],'source_commit':source,'before_commit':base,'output_doc':str(doc.relative_to(root)),'doc_sha256':sha(doc),'catalogue_context':records,'existing_result_confirmed':True,'native_manifest_files':b['manifest_files'],'pin_check_base':pins['base'],'native_endpoint_pins':pins['blocks'][cid]['native_endpoint_pins'],'native_pin_mismatches':0,'historical_pins':hist['blocks'][cid]['counts'],'historical_pin_mismatches':0,'changed_bound_paper_documents':[],'scope':'Existing editorial source audit, exact accepted text copied byte for byte; no new Lean declarations, no new proof, no changed paper scope, no new catalogue release. Native endpoints compared only against existing canonical export graph, archived comparison evidence and exact historical paper source bytes checked, not rebuilt. Original historical status snapshots retained, current separate status projection recorded without revising claims. Independent receipt review pending.','status_projection_note':'Snapshot at exact before_commit; no future status claim.'}
 dump(folder/'INTEGRATION.json',data);dump(folder/'CATALOGUE_SNAPSHOT.json',states)
 dump(folder/'PIN_RESULTS.json',{'native':pins['blocks'][cid],'historical':hist['blocks'][cid],'native_graph_constants':pins['canonical_native_graph_constants'],'pin_check_base':pins['base'],'native_audit_sha256':sha(work/'post-maintenance-glossary-native-pins.json'),'historical_audit_sha256':sha(work/'post-maintenance-glossary-historical-pins.json')})
 evid={str(q.relative_to(root)):sha(q) for q in [folder/'INTEGRATION.json',folder/'SOURCE.patch',folder/'CATALOGUE_SNAPSHOT.json',folder/'PIN_RESULTS.json',d/'MANIFEST.json',d/'REPORT.md',d/doc.name,acc,doc]}
 out={'schema':1,'change_id':cid,'candidate_sha256':r['candidate_digest'],'source_commit':source,'catalogue_records':records,'build_status':'existing_result_confirmed','documentation':'Exact accepted editorial glossary block copied to the mandated PAPER_GLOSSARY location. No Lean change; historical source/manifest and existing native/archived comparison evidence pins checked. Context records only; no new proof or manuscript release. Independent integration verification pending. See bound INTEGRATION.json, PIN_RESULTS.json and historical/current catalogue snapshots.','evidence':evid};dump(receipt,out);assert validate_integration(root,r,str(receipt.relative_to(root)))==sha(receipt);print(cid,len(records),pins['blocks'][cid]['native_endpoint_pins'],sha(receipt),flush=True)
assert len(prepared)==29
print('GLOSSARY_RECEIPTS_DRAFT_PASS',len(prepared),source,base,flush=True)
