import json,pathlib,hashlib,time
import proposed_queue as q
W=pathlib.Path(__file__).parent; g=q.Git(pathlib.Path.cwd()); B='8d9aee45f4916318da2904c3c5ccb50fb9757c4d'; M='db8e1a05ad9233d49fe85fdf6833f9d380678f33'; C='ac84dac30fd158e323f7ec99a48d3ec1715bc178'; ref=q.INBOX+'dot/89344521fd45479c8815119c1f1e6270'; refs={q.MAIN:M,q.CONTROL:C,ref:'2516452bb79e72aab2bb001d5f9e972b29112c53'}; x,_=q.get_request(g,refs,ref); state=q.state_at(g,refs); out=[]
def reject(name,fn,msg):
 try:fn()
 except q.QueueError as e:
  assert msg in str(e),(name,str(e)); print('PASS reject',name,str(e),flush=True);out.append({'name':name,'decision':'reject','reason':str(e)})
 else:raise AssertionError(name)
# Tampered latest history does not match the first-parent publication receipt.
s=json.loads(q.encode(state)); s['history'][-1]['review_note']+=' changed in local test'; c=g.commit_files(C,{q.STATE:q.encode(s)},'local negative historical receipt mutation');reject('forged current history entry',lambda:q.composition_allowed(g,x,M,{**refs,q.CONTROL:c}),'gate receipt not a canonical publication')
reject('control published but main not advanced',lambda:q.composition_allowed(g,x,M,{**refs,q.MAIN:B}),'no unique published full window')
files={p:g.file(x['target'],p) for p,_,_,_ in g.changes(B,x['target'])}; candidate=next(p for p in files if p.endswith('/src/SharedArchive.lean')); bad=dict(files);bad[candidate]+=b'\n'; t=g.commit_files(B,bad,'local negative candidate bytes modified'); reject('incoming seal altered',lambda:q.composition_allowed(g,{**x,'target':t},M,refs),'manifest file digests differ')
# Compose independent local objects with net-equal but modified original bytes and commit split.
changed_event=next(p for p in files if q.EVENT.fullmatch(p)); altered=dict(files); ev=q.read_json(altered[changed_event],changed_event);ev['note']+=' local altered';altered[changed_event]=q.encode(ev); ct=g.commit_files(M,altered,'local negative changed composed event');reject('altered composed event bytes',lambda:q.check_composition(g,{**x,'parent':M,'composed':ct},refs),'composed event/candidate bytes or paths changed')
first={changed_event:files[changed_event]}; rest={p:b for p,b in files.items() if p!=changed_event}; c1=g.commit_files(M,first,'local negative split authored sequence part 1');c2=g.commit_files(c1,rest,'local negative split authored sequence part 2');reject('same final tree but split commits',lambda:q.check_composition(g,{**x,'parent':M,'composed':c2},refs),'composed commit sequence changed')
assert g.tree(c2)==g.tree(g.parents('d1af740351351bc11f01505ed02118a27f7ca6ac')[0]);print('PASS exact final tree insufficient to hide split',flush=True)
(W/'independent-tamper-result.json').write_text(json.dumps(out,indent=2)+'\n')
