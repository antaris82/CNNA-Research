"""Local author worker: generate 0028 integration events using the canonical CLI.
Do not run before exact target is actually published. Does not publish or push.
Run in a clean worktree of current canonical main, with the binding JSON as input.
"""
from pathlib import Path
import hashlib, json, subprocess, sys
root=Path.cwd()
base=sys.argv[1]; bindings=json.load(open(sys.argv[2])); ids=sys.argv[3:]
assert ids and len(ids)==len(set(ids)) and set(ids)<=set(bindings)
git=lambda *a: subprocess.check_output(['git',*a],text=True).strip()
assert git('rev-parse','HEAD')==base
assert not git('status','--porcelain','--untracked-files=all')
remote=subprocess.check_output(['git','ls-remote','origin','refs/heads/main'],text=True).split()
assert remote==[base,'refs/heads/main'], 'main advanced or unavailable'
assert subprocess.run(['git','merge-base','--is-ancestor','2538ee2b1c0bf8586c533edfc027b0eea9254abd',base]).returncode==0
sys.path.insert(0,str(root/'knowledge')); import validate_review as v
sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
for cid in ids:
 d=bindings[cid]; p=root/d['receipt']; assert sha(p)==d['digest']; r=json.load(open(p))
 assert r['change_id']==cid and len(r['evidence'])==d['bound_files']
 assert all(sha(root/k)==h for k,h in r['evidence'].items())
 assert subprocess.run(['git','merge-base','--is-ancestor',r['source_commit'],base]).returncode==0
 note=(f'Canonical migration 0028 published; integration receipt {d["digest"]}: all {d["bound_files"]} bound evidence paths SHA-256 verified; integration source is ancestor of pinned canonical main {base}. Original sealed candidate and independent acceptance unchanged. Claude executed the host runs; independent verification of proof/integration remains separate, not independent host execution. Scope and limitations unchanged; no full build or export claimed. Integrator event only, not verification or closure.')
 print('emit',cid,flush=True)
 args=v.change_args('chatgpt',cid,'resolved_pending_review',note=note,integration=d['receipt'],resolution_revision=d['digest'])
 subprocess.run([sys.executable,'-E','-s','-B','knowledge/review.py',*args],check=True)
