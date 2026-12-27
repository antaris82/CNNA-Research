from pathlib import Path
import hashlib,json,sqlite3,time
from validate_review import change_args, run_review, git, require
from task_workflow import validate_integration
base='32a653f0b03e4c86e3cc51fbbd5326c7922a2591'
tasks=[{'id': 'CL-301', 'receipt': 'knowledge/integrations/89ec7f8ea0cc4331be1954e74e4ce420.json', 'sha256': 'f251814264da004b46062c521e2aaec3f9c26e1c143aaad226bb8dc4c8b152ee', 'claim': '89ec7f8ea0cc4331be1954e74e4ce420', 'acceptance': '765bdb8f142b4b4597c4616490becb3c', 'candidate': '33298f15c6995edda4d98dcc8935bc0631685f33c1bb3f538c7a26925fda0f2d', 'authors': ['chatgpt', 'dot'], 'acceptor': 'claude', 'source': 'f4aedb81593b0fcf565c09ade866e8fc3e1db3f7', 'evidence': 37}, {'id': 'CL-302', 'receipt': 'knowledge/integrations/5857bb50864a4ec49a077c1c270b8233.json', 'sha256': '1a795e38b8bdd0c9f76665e6f3d1279b1a222485069c5e51832c40f081ea3cb7', 'claim': '5857bb50864a4ec49a077c1c270b8233', 'acceptance': '9fe85f75a6274423bf45b0355e9d510a', 'candidate': '860ce23d795d8e11ad4feb20394fd0fdd413c912312524fb4c802241786691cb', 'authors': ['chatgpt', 'dot'], 'acceptor': 'claude', 'source': 'f4aedb81593b0fcf565c09ade866e8fc3e1db3f7', 'evidence': 40}, {'id': 'CL-303', 'receipt': 'knowledge/integrations/4f509d89d3ae486f9e9bdbd95f8512ed.json', 'sha256': '0982a06c8910cc3d23166bb5f9347fedb26b2a1960cd40c89f2715d8a11addf9', 'claim': '4f509d89d3ae486f9e9bdbd95f8512ed', 'acceptance': '45c97a057ad94d488dca40e4b9b14bfc', 'candidate': '93829c53bbecb37a5d0999de98882f24a757fc434ef9d6aae9bb314de390696c', 'authors': ['chatgpt', 'dot'], 'acceptor': 'claude', 'source': 'f4aedb81593b0fcf565c09ade866e8fc3e1db3f7', 'evidence': 40}, {'id': 'CL-304', 'receipt': 'knowledge/integrations/8f54fa7eed7741908701b0c5827164c6.json', 'sha256': 'a638754348fe565fbbccae8b5fc20594425f2f26cf0246ae5757581bfbf228d3', 'claim': '8f54fa7eed7741908701b0c5827164c6', 'acceptance': 'd0cbc635af1d4c878260b2f87a657cd0', 'candidate': '2fd0d1f92c44b119f58af2cfc17b24d56aa108b3c385556fa3da1779d22beb43', 'authors': ['chatgpt', 'dot'], 'acceptor': 'claude', 'source': 'f4aedb81593b0fcf565c09ade866e8fc3e1db3f7', 'evidence': 34}, {'id': 'CL-305', 'receipt': 'knowledge/integrations/e32c6921eddb4d2bbf0233df143ec5cc.json', 'sha256': '0cf2980b984b3804bf3ddfde26d234db053df08df77b26b09b7dc82c0125b63f', 'claim': 'e32c6921eddb4d2bbf0233df143ec5cc', 'acceptance': '98ca91b673cb4c828979e66f275ebedb', 'candidate': 'e399ec7bbba39502906fb2575711df6d7a66d615762366c38cf183632e13b0ef', 'authors': ['chatgpt', 'dot'], 'acceptor': 'claude', 'source': 'f4aedb81593b0fcf565c09ade866e8fc3e1db3f7', 'evidence': 34}, {'id': 'CL-306', 'receipt': 'knowledge/integrations/4fa66db7f3f04bdcbf9db96afe9c272f.json', 'sha256': 'bf6936febd1b662340e5e159204bfc840b63129b6520600203590015d3e126ae', 'claim': '4fa66db7f3f04bdcbf9db96afe9c272f', 'acceptance': '62e705462c7947d4a5f41f7efbdede0c', 'candidate': 'c55a01c16be306f87ade157fb70b353a1eb3df67c2d6e393b08e120a07ed2b3b', 'authors': ['chatgpt', 'dot'], 'acceptor': 'claude', 'source': 'f4aedb81593b0fcf565c09ade866e8fc3e1db3f7', 'evidence': 34}]
sha=lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
require(git('rev-parse','HEAD')==base,'exact base drift')
require(not git('status','--porcelain'),'unclean base')
commands=[]
with sqlite3.connect('knowledge/RESEARCH.sqlite') as c:
 c.row_factory=sqlite3.Row
 require(not c.execute('SELECT 1 FROM _review_conflicts').fetchone(),'catalogue conflicts')
 for t in tasks:
  old=c.execute('SELECT * FROM _review_changes WHERE id=?',(t['id'],)).fetchone()
  require(old and old['status']=='candidate_accepted' and old['claim_id']==t['claim'] and old['candidate_digest']==t['candidate'] and old['latest']==t['acceptance'] and old['baseline_matches']==1 and old['candidate_verifier']==old['candidate_acceptor']=='claude' and set(old['proof_authors'].split(','))=={'chatgpt','dot'},'accepted candidate drift '+t['id'])
  p=Path(t['receipt']);r=json.loads(p.read_bytes());require(sha(p)==t['sha256'] and r['source_commit']==t['source'] and r['candidate_sha256']==t['candidate'] and r['change_id']==t['id'],'receipt drift '+t['id'])
  require(git('merge-base','--is-ancestor',t['source'],base)=='','source ancestry')
  require(all(sha(path)==digest for path,digest in r['evidence'].items()),'evidence mismatch '+t['id'])
  require(validate_integration(Path.cwd(),old,t['receipt'],t['sha256'])==t['sha256'],'integration binding')
  require(json.loads((p.with_suffix('')/'INTEGRATION.json').read_text())['actor']=='chatgpt','role provenance')
  note=f"Canonical migration 0029 (db8e1a05), exact authorship and receipt digest {t['sha256']}; {t['evidence']} evidence paths rehashed on base {base}; exact accepted candidate {t['candidate']}, acceptance {t['acceptance']}. Claude generated the host evidence as disclosed. Integration report only; no new proof, independent verification, closure or expanded claim. Independent non-author/non-integrator review remains required."
  commands.append((t,change_args('chatgpt',t['id'],'resolved_pending_review',note=note,resolution_revision=t['sha256'],integration=t['receipt'])))
for t,args in commands:
 start=time.monotonic();run_review(*args)
 with sqlite3.connect('knowledge/RESEARCH.sqlite') as c:
  require(c.execute('SELECT status,integrator,integration_receipt FROM _review_changes WHERE id=?',(t['id'],)).fetchone()==('resolved_pending_review','chatgpt',t['receipt']),'projected decision mismatch')
  require(c.execute('SELECT count(*) FROM _review_conflicts').fetchone()[0]==0,'catalogue conflicts')
 print('CNNA_AUTHOR_PASS',t['id'],round(time.monotonic()-start,3),flush=True)
run_review('conflicts','--assert-clear')
paths=git('ls-files','--others','--exclude-standard').splitlines()
require(len(paths)==len(tasks) and all(x.startswith('knowledge/events/chatgpt/') and x.endswith('.json') for x in paths),'unrelated changes')
for path in paths:
 print('CNNA_PUBLISH_FILE '+json.dumps({'path':path,'content':Path(path).read_text(),'sha256':sha(path)},ensure_ascii=False),flush=True)
print('CNNA_AUTHOR_BATCH_READY',base,len(paths),flush=True)
