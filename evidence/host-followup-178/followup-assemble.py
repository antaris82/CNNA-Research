from pathlib import Path
import sys, json, csv, re, hashlib, subprocess, sqlite3, collections, shutil, uuid
from datetime import datetime, timezone
ROOT=Path.cwd(); WS=Path(sys.argv[1]).resolve(); DB=Path(sys.argv[2]).resolve(); group=int(sys.argv[3]); sys.path.insert(0,str(ROOT/'knowledge'))
import config_migrations as cm, review
from task_workflow import validate_integration

def git(*args):return subprocess.check_output(['git',*args]).decode().strip()
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def digest(b):return hashlib.sha256(b).hexdigest()
def dump(p,x):Path(p).write_text(json.dumps(x,indent=2,ensure_ascii=False,sort_keys=True)+'\n')
def body(b):return re.sub(rb'^import [^\r\n]*',b'',b,flags=re.M)
b=json.load(open(WS/'cl-followup-source-commits.json'))['batches'][group-1]; host=b['source_commit']; base=git('rev-parse','HEAD^'); source=git('rev-parse','HEAD'); seq=25+group
E=WS/f'followup-host-178/host-evidence-batch-{group}-{host[:8]}'
assert git('rev-parse',host+'^{tree}')==b['source_tree'] and git('rev-parse',host+'^')==b['base']
for line in (E/'SHA256SUMS').read_text().splitlines():
 h,p=line.split('  ',1);assert sha(E/p)==h,p
oldlake,oldexp=[cm.blob(ROOT,base,p).decode() for p in (cm.LAKE,cm.EXPORTER)]
newlake,newexp=[Path(p).read_text() for p in (cm.LAKE,cm.EXPORTER)]
before,mods=cm.check_shape(oldlake,newlake,oldexp,newexp); assert list(b['order'])==list(mods) and set(mods)==set(b['source_mapping']); assert len(mods)==[37,50,40,51][group-1]
# Canonical before tree and actual source tree must equal host in every productive source and config.
oldtree=cm.tree(ROOT,base); hosttree=cm.tree(ROOT,host); srctree=cm.tree(ROOT,source)
assert all(oldtree[p]==hosttree[p]==srctree[p] for p in before.values())
assert all(hosttree[p]==srctree[p] and p not in oldtree for p in mods.values())
assert all(cm.blob(ROOT,source,p)==cm.blob(ROOT,host,p) for p in (cm.LAKE,cm.EXPORTER,'knowledge/BASELINE.json'))
assert set(git('diff','--name-only',base,source).splitlines())==set(mods.values())|{cm.LAKE,cm.EXPORTER}
db=sqlite3.connect(DB.as_uri()+'?mode=ro',uri=True);db.row_factory=sqlite3.Row
assert not db.execute('select 1 from _review_conflicts').fetchone()
head=db.execute('select base_sha256,head from _review_catalogue_head').fetchone()
accepted={}; manifests={}
for cid in b['candidate_ids']:
 row=dict(db.execute('select * from _review_changes where id=?',(cid,)).fetchone());assert row['status']=='candidate_accepted',row
 assert row['proof_authors']=='chatgpt,dot' and row['candidate_acceptor']==row['candidate_verifier']=='claude',row
 cand=ROOT/row['candidate_dir']; mf=json.load(open(cand/'MANIFEST.json'));assert sha(cand/'MANIFEST.json')==row['candidate_digest'];assert mf['proof_authors']==['chatgpt','dot'];
 for name,h in mf['files'].items():assert sha(cand/name)==h,(cid,name)
 assert set(mf['files'])=={str(p.relative_to(cand)) for p in cand.rglob('*') if p.is_file() and p.name!='MANIFEST.json'}
 acc=ROOT/f"knowledge/events/{row['candidate_acceptor']}/{row['latest']}.json"; a=json.load(open(acc));assert a['state']=='candidate_accepted' and a['resolution_revision']==row['candidate_digest'] and a['change_id']==cid
 accepted[cid]=row;manifests[cid]=mf
owners={}; support={}
for mod,p in mods.items():
 m=b['source_mapping'][mod]; owner=m['owner'].split('/')[0];origin=ROOT/m['origin'];assert m['path']==p and sha(origin)==m['original_sha256'] and sha(p)==m['mapped_sha256'];assert body(origin.read_bytes())==body(Path(p).read_bytes()),mod
 assert sha(p)==digest(cm.blob(ROOT,host,p))
 if '/support' in m['owner']:
  assert group==1 and owner=='CL-295';bind=ROOT/accepted[owner]['candidate_dir']/'support.tsv';assert (m['origin']+'\t'+m['original_sha256']) in bind.read_text().splitlines();support[mod]=m
 else:
  rel=str(origin.relative_to(ROOT/accepted[owner]['candidate_dir']));assert manifests[owner]['files'][rel]==m['original_sha256']
 owners[mod]=owner
assert len(support)==(4 if group==1 else 0)
# The raw host export is strict; all newly registered constants exactly match the host new overlay.
new,newmods=cm.parse_export((E/'environment_added.tsv').read_text());raw,rawmods=cm.parse_export((E/'environment.tsv').read_text(),raw=True);comp=json.load(open(E/'comparison.json'));run=json.load(open(E/'RUN.json'));prep=json.load(open(E/'PREPARATION.json'))
assert new=={n:r for n,r in raw.items() if r[3] in mods} and {r[3] for r in new.values()}==set(mods)
assert len(new)==[2568,3649,2484,2219][group-1]==comp['fresh'];assert comp['pass'] and comp['retained_equal'] and comp['collisions']==[] and comp['old_to_new']==0
assert run['source_commit']==host and run['source_tree']==b['source_tree'] and all(run[k]==0 for k in ('build_exit','endpoint_exit','export_exit','leanchecker_exit','all_constants_exit','decl_meta_exit'))
assert not re.search(r'(?im)^warning:|^error:',(E/'targeted_build.log').read_text());assert (E/'kernel.log').read_text().rstrip().endswith('exit=0');
assert set(re.findall(r'^replaying (\S+)$',(E/'kernel.log').read_text(),re.M))==set(mods)
audit={}
for line in (E/'all_constants.log').read_text().splitlines():
 if line.startswith('ok\t'):
  _,m,n,k,visibility,axioms=line.split('\t');assert set(axioms.strip('[]').split(', '))-{'','propext','Quot.sound'}==set();assert n not in audit;audit[n]=m
assert len(audit)==comp['audit_total']; aliases=json.load(open(E/'equation_aliases.json'));assert set(audit)-set(new)==set(aliases)==set(comp['audit_only']) and set(new)<=set(audit)
old=cm.prior_rows(ROOT,base,oldtree)
for n,a in aliases.items():assert audit[n]==a['regenerated_in'] and old[n][3]==a['canonical_owner'],(n,a)
assert not set(new)&set(old);assert {n:r for n,r in raw.items() if r[3] in before}=={n:r for n,r in old.items() if r[3] in rawmods}
# source ranges and generated public probe endpoints, separated without inventing ranges.
meta=list(csv.DictReader((E/'scoped/decl_meta.tsv').open(),delimiter='\t'));rows=[];counts=collections.Counter();kinds=collections.Counter();endpoint_names=set(re.findall(r"^'([^']+)' (?:depends on axioms|does not depend on any axioms)",(E/'endpoint_probe.log').read_text(),re.M));assert len(endpoint_names)==comp['public_theorems']
meta_new={r['declaration']:r for r in meta if r['module'] in mods}
for r in meta:
 mod=r['module']; ident=r['declaration'];kind=r['kind']
 if mod not in mods or kind not in ('thm','def') or not r['start_line'] or not r['end_line']:continue
 assert ident in new and new[ident][3]==mod,(ident,mod)
 path=mods[mod];lines=Path(path).read_text().splitlines();a,bline=int(r['start_line']),int(r['end_line']);assert 0<a<=bline<=len(lines)
 k='theorem' if kind=='thm' else 'def';row=new[ident];rows.append([ident,'native',mod,path,sha(path),k,str(a),str(bline),r['statement'],'\\n'.join(lines[a-1:bline]),'CHATGPT_INTEGRATION_SOURCE_RANGE_BOUND',row[6],row[7],'CHATGPT_INTEGRATION_SCOPED_EXPORT_NONAUDIT_ALLOWED_AXIOMS',row[8],row[9]]);counts[mod]+=1;kinds[k]+=1
assert len(set(r[0] for r in rows))==len(rows);assert set(counts)==set(mods)
source_theorems={r[0] for r in rows if r[5]=='theorem'};assert source_theorems<=endpoint_names
unranged=sorted(endpoint_names-source_theorems);assert all(n in new and n in meta_new and not meta_new[n]['start_line'] and re.search(r'\.(?:eq_def|inj|injEq|sizeOf_spec)$',n) for n in unranged)
queue=[['native',m,p,sha(p),'NEW_INTEGRATED_MODULE',str(counts[m]),'PARTIAL_REFERENCES','false'] for m,p in mods.items()]
for r in rows:assert not db.execute('select 1 from anchors where anchor_id=?',(r[0],)).fetchone(),r[0]
for r in queue:assert not db.execute('select 1 from module_queue where module=?',(r[1],)).fetchone(),r[1]
# one migration and four (or group-specific count) distinct receipt overlays. Shared evidence stored once in first receipt folder.
mfolder=ROOT/f'knowledge/config_migrations/{seq:04d}';mfolder.mkdir(exist_ok=False)
for f in cm.FILES:shutil.copyfile(E/f,mfolder/f)
event=dict(schema=1,actor='chatgpt',sequence=seq,previous=sha(mfolder.parent/f'{seq-1:04d}.json'),baseline_sha256=sha('knowledge/BASELINE.json'),before_commit=base,host_commit=host,source_commit=source,modules=mods,old_hashes={p:digest(cm.blob(ROOT,base,p)) for p in (cm.LAKE,cm.EXPORTER)},new_hashes={p:sha(p) for p in (cm.LAKE,cm.EXPORTER)},evidence={f:sha(mfolder/f) for f in cm.FILES},note=f'Additive native registration follow-up group {group}, exact host source and unchanged predecessor. Candidate source bodies unchanged, import remapping only. Claude executed host; independent receipt verification pending.')
dump(mfolder.with_suffix('.json'),event)
shared=ROOT/'knowledge/integrations'/accepted[sorted(accepted)[0]]['claim_id'];shared.mkdir(exist_ok=False)
# Do not create another environment_added.tsv for shared group data: split once by assigned module ownership.
files={'AllConstants.lean':'AllConstants.lean.txt','EndpointProbe.lean':'EndpointProbe.lean.txt','all_constants.log':'all_constants.log','kernel.log':'kernel.log','comparison.json':'comparison.json','equation_aliases.json':'equation_aliases.json','decl_meta.log':'decl_meta.log','scoped/decl_meta.tsv':'decl_meta_scoped.tsv','commands.txt':'commands.txt','exits.txt':'exits.txt','prereq.txt':'prereq.txt','retained_modules.txt':'retained_modules.txt','SHA256SUMS':'HOST_SHA256SUMS.txt','prepare.log':'prepare.log','compare.log':'compare.log','run_batch.sh':'run_batch.sh.txt','compare.py':'compare.py.txt','owners.py':'owners.py.txt'}
for x,y in files.items():shutil.copyfile(E/x,shared/y)
shutil.copyfile(WS/'upload/FOLLOWUP_178_HOST_RUN_CLAUDE.md',shared/'HOST_RUN_CLAUDE.md')
(shared/'SOURCE.patch').write_bytes(subprocess.check_output(['git','diff','--binary',base,source]))
dump(shared/'GROUP_BINDINGS.json',dict(group=group,host_commit=host,source_commit=source,before_commit=base,source_mapping=b['source_mapping'],support_modules=support,host_archive_sha256=sha(WS/'upload/FOLLOWUP_178_HOST_EVIDENCE.tgz'),host_group_environment_added_sha256=sha(E/'environment_added.tsv'),source_ranges={'theorem':kinds['theorem'],'def':kinds['def']},generated_public_theorems_without_individual_range=[dict(name=n,module=new[n][3],kind=new[n][2],type_hash=new[n][6],value_hash=new[n][7]) for n in unranged],equation_aliases=aliases,scope='No full build/export; no new paper release. Host execution by Claude, independent of proof and integration but not independent of host run.'))
shared_files={str(p.relative_to(ROOT)):sha(p) for p in shared.iterdir() if p.is_file()}
shared_files.update({str(p.relative_to(ROOT)):sha(p) for p in [mfolder.with_suffix('.json'),*(mfolder/f for f in sorted(cm.FILES))]})
contexts={'CL-295':['P10','P03'],'CL-311':['P87','P10'],'CL-312':['PRE011:03','P87'],'CL-313':['P87','P164'],'CL-314':['P87'],'CL-315':['P44','P87'],'CL-319':['P60','P87'],'CL-328':['P60','P61'],'CL-329':['P61','P87'],'CL-316':['P87','P91'],'CL-317':['P87','P181'],'CL-318':['P68','P181'],'CL-320':['P61','P164'],'CL-326':['P61','P164'],'CL-330':['P61','P87'],'CL-332':['P68','P87'],'CL-300':['P10','P59'],'CL-301':['P10','P59'],'CL-302':['P10','P48'],'CL-303':['P60','P68'],'CL-304':['P10','P48'],'CL-305':['P10','P164'],'CL-306':['P10','P48'],'CL-321':['P68','P181']}
for cid,row in accepted.items():
 claim=row['claim_id'];folder=ROOT/'knowledge/integrations'/claim;folder.mkdir(exist_ok=True);mine={m:p for m,p in mods.items() if owners[m]==cid};mine_rows={n:r for n,r in new.items() if r[3] in mine};assert mine_rows
 # Exact original row ordering, split without loss. Preserve raw TSV rows and no duplicate names.
 (folder/'environment_added.tsv').write_text(cm.HEADER+'\n'+''.join('\t'.join(r)+'\n' for r in mine_rows.values()))
 candidate=ROOT/row['candidate_dir'];acc=ROOT/f"knowledge/events/claude/{row['latest']}.json";acceptance=json.load(open(acc));
 text=(candidate/'REPORT.md').read_text();scope=text.split('## Statement and scope',1)[-1].split('##',1)[0].strip();scope=scope[:6500]
 limits='Exact accepted scope and all premises/limitations of the sealed REPORT.md preserved; no autonomous physical geometry, clock, switching, detector or energy-source conclusion beyond the accepted candidate. No full Lake build or full export; unselected modules not re-exported. Claude executed the host evidence and is the only eligible reviewer outside proof authors and integrator; independent of proof/integration, not of host execution.'
 # Existing catalogue records are contextual references only, no modifications or release claims.
 records=contexts.get(cid,['P10','P87']);assert all(db.execute('select 1 from records where id=?',(r,)).fetchone() for r in records)
 report=dict(change_id=cid,claim_id=claim,actor='chatgpt',proof_authors=['chatgpt','dot'],eligible_independent_receipt_reviewers=['claude'],acceptance_event=str(acc.relative_to(ROOT)),acceptance_sha256=sha(acc),candidate_sha256=row['candidate_digest'],candidate_report_sha256=sha(candidate/'REPORT.md'),candidate_report_path=str((candidate/'REPORT.md').relative_to(ROOT)),scope=scope,limitations=limits,catalogue_context=records,catalogue_note='Context only; no existing record edit or release.',before_commit=base,source_commit=source,host_commit=host,migration=str(mfolder.with_suffix('.json').relative_to(ROOT)),modules=mine,source_mapping={m:b['source_mapping'][m] for m in mine},support_modules={m:support[m] for m in mine if m in support},shared_group_evidence=str(shared.relative_to(ROOT)),files={p:dict(old_sha256=None,new_sha256=sha(p)) for p in mine.values()}|{p:dict(old_sha256=event['old_hashes'][p],new_sha256=event['new_hashes'][p]) for p in (cm.LAKE,cm.EXPORTER)},anchor_counts={m:counts[m] for m in mine},source_range_anchors=sum(counts[m] for m in mine),evidence_level='scoped_export',evidence_levels=['targeted_build','endpoint_axioms','scoped_export'],integration_verification='pending',scoped_comparison=dict(canonical_new_constants=len(mine_rows),group_new_constants=len(new),group_retained_constants=comp['retained'],collision_count=0,source_range_theorems=sum(r[5]=='theorem' for r in rows if r[2] in mine),source_range_definitions=sum(r[5]=='def' for r in rows if r[2] in mine),generated_public_theorems_without_individual_range=[n for n in unranged if new[n][3] in mine],equation_aliases={n:a for n,a in aliases.items() if a['regenerated_in'] in mine},fresh_by_module=dict(collections.Counter(r[3] for r in mine_rows.values())),host_archive_sha256=sha(WS/'upload/FOLLOWUP_178_HOST_EVIDENCE.tgz'),host_report_sha256=sha(WS/'upload/FOLLOWUP_178_HOST_RUN_CLAUDE.md')))
 dump(folder/'INTEGRATION.json',report)
 evidence=shared_files|{str(p.relative_to(ROOT)):sha(p) for p in folder.iterdir() if p.is_file()}|{p:sha(p) for p in mine.values()}
 receipt=dict(schema=1,build_status='integrated_host_pass',candidate_sha256=row['candidate_digest'],catalogue_records=records,change_id=cid,documentation=f'Exact accepted sealed candidate {cid}, see INTEGRATION.json and bound candidate report. Context records only. '+limits,source_commit=source,evidence=evidence)
 dump(folder.with_suffix('.json'),receipt);validate_integration(ROOT,row,str(folder.with_suffix('.json').relative_to(ROOT)))
 print(cid,len(mine),len(mine_rows),report['source_range_anchors'],sha(folder.with_suffix('.json')),flush=True)
# Additive single catalogue delta.
def delta(t,r):return dict(columns=[x[1] for x in db.execute('pragma table_info('+t+')')],delete=[],insert=sorted(r,key=review.canonical))
eid=uuid.uuid4().hex;d=dict(schema=1,id=eid,actor='chatgpt',previous=head[1],base_sha256=head[0],note=f'Additive anchors with Lean source ranges, exact scoped kernel rows and module queue entries for follow-up group {group}; generated endpoints with no individual source range documented separately; no existing record edit/release.',tables={'anchors':delta('anchors',rows),'module_queue':delta('module_queue',queue)},created_utc=datetime.now(timezone.utc).isoformat())
dump(ROOT/'knowledge/catalogue_events/chatgpt'/f'{eid}.json',d)
print('group',group,'migration',seq,sha(mfolder.with_suffix('.json')),'delta',eid,'source range counts',kinds,'generated public',len(unranged),'aliases',len(aliases),flush=True)
print('canonical migration replay:',cm.active_hashes(ROOT,json.load(open('knowledge/BASELINE.json'))),flush=True)
