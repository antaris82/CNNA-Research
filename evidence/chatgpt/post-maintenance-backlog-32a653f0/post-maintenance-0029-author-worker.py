"""Generate only actual ChatGPT integration decisions using the unmodified canonical CLI.
Run serially in a clean worktree on read-back current main; no publication or gate bypass.
The plan is read-only preflight, not a proof or accepted integration decision.
"""
from pathlib import Path
import hashlib,json,sqlite3,subprocess,sys,time
root=Path.cwd()
plan=json.loads(Path(sys.argv[1]).read_text())
base=sys.argv[2]
ids=sys.argv[3:] or [x['id'] for x in plan['tasks']]
assert len(ids)==len(set(ids))
git=lambda *a:subprocess.check_output(['git',*a],text=True).strip()
assert git('rev-parse','HEAD')==base
assert git('ls-remote','origin','refs/heads/main').split()==[base,'refs/heads/main']
assert not git('status','--porcelain','--untracked-files=all')
sys.path.insert(0,str(root/'knowledge'))
import validate_review as v
sha=lambda name:hashlib.sha256((root/name).read_bytes()).hexdigest()
tasks={x['id']:x for x in plan['tasks']}
arglist=[]
for cid in ids:
 t=tasks[cid];r=json.loads((root/t['receipt']).read_bytes())
 assert sha(t['receipt'])==t['sha256']
 assert r['change_id']==cid and r['candidate_sha256']==t['candidate']
 assert r['source_commit']==t['source'] and git('merge-base','--is-ancestor',t['source'],base)==''
 assert all(sha(path)==digest for path,digest in r['evidence'].items())
 note=(f'Canonical additive migration 0029 published (db8e1a05). Exact current base {base}; receipt SHA-256 {t["sha256"]}; all {t["evidence"]} bound evidence paths rehashed, exact accepted candidate digest {t["candidate"]} and canonical acceptance {t["acceptance"]}. Host execution by Claude disclosed in receipt, no independent host replay claimed. Integration only, existing accepted scope unchanged, no proof verification or closure. Independent non-author/non-integrator review remains required.')
 args=v.change_args('chatgpt',cid,'resolved_pending_review',note=note,
    resolution_revision=t['sha256'],integration=t['receipt'])
 arglist.append((cid,args))
for cid,args in arglist:
 # Canonical CLI itself performs its own pre- and post-rebuild on every mutation.
 print("START",cid,flush=True)
 start=time.monotonic()
 v.run_review(*args)
 with sqlite3.connect('knowledge/RESEARCH.sqlite') as c:
  state=c.execute("SELECT status,integrator,integration_receipt FROM _review_changes WHERE id=?",(cid,)).fetchone()
  assert state==('resolved_pending_review','chatgpt',tasks[cid]['receipt']),state
  assert c.execute("SELECT COUNT(*) FROM _review_conflicts").fetchone()[0]==0
 print("PASS_AUTHOR_CLI",cid,round(time.monotonic()-start,3),flush=True)
