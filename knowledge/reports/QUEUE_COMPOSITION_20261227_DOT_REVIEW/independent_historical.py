import sys, pathlib,importlib.util,time,json,hashlib
W=pathlib.Path(__file__).parent
load=lambda name: __import__(name)
import proposed_queue as q, old_queue as old
root=pathlib.Path.cwd();g=q.Git(root);og=old.Git(root)
B='8d9aee45f4916318da2904c3c5ccb50fb9757c4d'; M='db8e1a05ad9233d49fe85fdf6833f9d380678f33'; C='ac84dac30fd158e323f7ec99a48d3ec1715bc178'; sealed='c7a112b09cc2afeced0a34ecd5f5e27e0f74acbe'; frozen='dd9403ac93a9ef3e700eee5dfe2a40bd005e3a1b'; T='d1af740351351bc11f01505ed02118a27f7ca6ac'; canon='eda8510be4d833160074837237d7131ce126ce08'
refs={q.MAIN:M,q.CONTROL:C,q.INBOX+'dot/89344521fd45479c8815119c1f1e6270':'2516452bb79e72aab2bb001d5f9e972b29112c53',q.INBOX+'chatgpt/9ef9d2a66ba54db4be4040d258ea0562':'6c589167fe44006cac4bdd1b69082118453c40f8'}
assert g.ancestor(C,'da3fcc6b681ca848c496780b3400a2345335587e'); assert g.ancestor(M,'870ed9a4e60888e19ef1befa745940151af3f216'); state=q.state_at(g,refs); assert state['phase']=='idle' and state['generation']==1103
x,y=[q.get_request(g,refs,k)[0] for k in refs if k.startswith(q.INBOX)]; assert x['base']==y['base']==B
checks=[]
def reject(name,fn,msg=None):
 try:fn()
 except (q.QueueError,old.QueueError) as e:
  if msg:assert msg in str(e),(name,str(e))
  print('PASS reject',name,str(e),flush=True); checks.append({'name':name,'decision':'reject','reason':str(e)})
 else:raise AssertionError('UNEXPECTED PASS '+name)
for z in [x,y]:
 reject('old classifier '+z['actor'],lambda:old.composition_allowed(og,z,M),'unsupported path')
 reject('no canonical context '+z['actor'],lambda:q.composition_allowed(g,z,M),'unsupported path')
 reject('full not yet published '+z['actor'],lambda:q.composition_allowed(g,z,M,{q.MAIN:B,q.CONTROL:sealed}),'no unique published full window')
 reject('duplicate candidate '+z['actor'],lambda:q.composition_allowed(g,z,canon,{q.MAIN:M,q.CONTROL:frozen}),'new candidate directory already exists')
reject('full kind not reduced',lambda:q.composition_allowed(g,{**x,'kind':'full'},M,refs),'only ancestor-based reduced')
reject('wrong ancestry',lambda:q.composition_allowed(g,x,g.parents(B)[0],refs),'only ancestor-based reduced')
# Local-only immutable test objects, not a single live reference update.
wrong=g.commit_files(M,{'PHASE_III/Phase3_0267/Writer.lean':g.file(M,'PHASE_III/Phase3_0267/Writer.lean')+b'\n'},'local negative changed existing registered source')
reject('intervening existing source changed',lambda:q.composition_allowed(g,x,wrong,refs),'requires regular additions')
log='gates/24bec6310187491baac6cd4b14b27907.log'; altered=g.commit_files(C,{log:g.file(C,log)+b'\n'},'local negative retained full gate log tampered')
reject('retained gate log changed',lambda:q.composition_allowed(g,x,M,{**refs,q.CONTROL:altered}),'retained full gate evidence mismatch')
start=time.monotonic(); p=q.compose(g,x,M,refs); q.check_composition(g,{**x,'parent':M,'composed':p},refs); assert g.tree(p)==g.tree(g.parents(T)[0]); print('PASS original dot sequence, exact tree',g.tree(p),time.monotonic()-start,flush=True)
start=time.monotonic(); t=q.compose(g,y,p,refs); q.check_composition(g,{**y,'parent':p,'composed':t},refs); assert g.tree(t)==g.tree(T); print('PASS original chatgpt sequence, exact final bundle tree',g.tree(t),time.monotonic()-start,flush=True)
# Compare every changed row, not just totals; compare canonical author refresh candidate bytes and scientific decision binding.
assert g.changes(M,t)==g.changes(M,T); assert len(g.changes(M,t))==95
orig_paths={p for p,_,_,_ in g.changes(M,T)}; refreshed_paths={p for p,_,_,_ in g.changes(M,canon)}; candidates={p for p in orig_paths if p.startswith('candidates/')}; assert candidates=={p for p in refreshed_paths if p.startswith('candidates/')} and len(candidates)==93; assert all(g.file(T,p)==g.file(canon,p) for p in candidates)
events={}
for h in (T,canon):
 events[h]={}
 for path,_,_,_ in g.changes(M,h):
  if q.EVENT.fullmatch(path):
   e=q.read_json(g.file(h,path),path);events[h][e['change_id']]=e
keys=['type','actor','change_id','state','previous','resolution_revision','claim_id','task_protocol','proof_authors','candidate_dir','schema'];
for cl in ('CL-277','CL-327'):
 assert all(events[T][cl].get(k)==events[canon][cl].get(k) for k in keys),(cl,[k for k in keys if events[T][cl].get(k)!=events[canon][cl].get(k)]); print('PASS original vs canonically refreshed scientific binding',cl,flush=True)
assert set(events[canon]) - set(events[T])=={'CR-chatgpt-d885a546ed604ed0be1469024fc4caec'}
print('PASS 93/93 candidate bytes; canonical refresh contains one separate new reservation not in originals',flush=True)
result={'base':B,'published_migration':M,'historical_control':C,'patch':'ec9e08f68f160456e5c430c686d60dbe870e55d0','old_tickets':[x['ticket'],y['ticket']],'actual_original_composed_target':T,'independent_tree':g.tree(t),'new_local_objects':[p,t],'negative_checks':checks,'candidate_count':len(candidates),'scientific_event_binding_keys':keys,'canonical_refresh_comparison':canon}; (W/'independent-historical-result.json').write_text(json.dumps(result,indent=2)+'\n')
