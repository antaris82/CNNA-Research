#!/usr/bin/env python3
"""Task claims and immutable candidate submissions; no Lean proof or audit runner."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sqlite3

ROOT = Path(__file__).resolve().parent.parent
FIELDS = ('description', 'assignee', 'claim_id', 'base_commit', 'claim_baseline',
          'candidate_dir', 'candidate_digest', 'candidate_build_status', 'parent_id',
          'blocking', 'integration_receipt', 'integrator', 'receipt_unverified_paths', 'author')
# Owner decision 2026-12-13 (later): Claude may also reserve and submit candidates. Each author
# holds at most one active claim; a candidate is never verified by its own author. Dot's
# candidates are verified by Claude, Claude's candidates by ChatGPT; ChatGPT accepts both.
AUTHORS = ('dot', 'claude')
VERIFIER = {'dot': 'claude', 'claude': 'chatgpt'}
READY = {'isolated_pass', 'no_lean_change'}
BUILD_STATES = READY | {'not_run', 'failed', 'resource_stop'}
REPORT_HEADINGS = ('Statement and scope', 'Reuse and dependencies',
                   'Derivation and countercheck', 'Primary sources',
                   'Implementation and build evidence', 'Result and remaining obligations',
                   'Integration and paper placement')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def hex_id(s, n=64):
    return isinstance(s, str) and bool(re.fullmatch(r'[0-9a-f]{'+str(n)+r'}', s))


def safe_path(root, value):
    require(isinstance(value, str) and value, 'missing evidence path')
    p = Path(value)
    require(not p.is_absolute() and '..' not in p.parts and p.as_posix()==value, 'unsafe evidence path')
    q = root / p
    require(q.resolve().is_relative_to(root.resolve()) and not any((root / Path(*p.parts[:i])).is_symlink() for i in range(1,len(p.parts)+1)), 'symlink or escaping evidence path')
    return q


def init_change(old):
    old.setdefault('description', old['note'])
    for key in FIELDS[1:]:
        old.setdefault(key, 0 if key=='blocking' else None)
    return old


def candidate_dir(old):
    require(re.fullmatch(r'(?:CL-[0-9]+[a-z]?|CR-[a-z]+-[0-9a-f]{32})',old['id']) and hex_id(old['claim_id'],32), 'invalid task or claim ID')
    return f"candidates/{old['id']}/{old['claim_id']}"


def candidate_files(root, directory):
    folder = safe_path(root, directory)
    require(folder.is_dir(), 'candidate directory missing')
    files = {}
    for p in sorted(folder.rglob('*')):
        require(not p.is_symlink(), 'candidate symlink forbidden')
        if p.is_file():
            name=p.relative_to(folder).as_posix()
            if name=='MANIFEST.json':
                continue
            require(p.suffix in {'.lean','.md','.txt','.log','.json','.tsv','.csv','.py','.tex','.bib'}, f'unsupported candidate file: {name}')
            files[name]=digest(p)
    return files


def validate_candidate(root, old, directory, expected=None, ready=False):
    require(directory==candidate_dir(old), 'candidate must belong to active claim')
    p = safe_path(root, directory+'/MANIFEST.json')
    m = json.loads(p.read_text())
    require(m.get('schema')==1 and m.get('change_id')==old['id'] and m.get('claim_id')==old['claim_id'], 'candidate identity mismatch')
    require(m.get('base_commit')==old['base_commit'] and m.get('baseline_sha256')==old['claim_baseline'], 'candidate source binding mismatch')
    status=m.get('build_status'); require(status in BUILD_STATES, 'unknown candidate build status')
    require(not ready or status in READY, 'unbuilt, failed or resource-limited candidate cannot be ready')
    files=candidate_files(root,directory)
    require(files==m.get('files') and 'REPORT.md' in files, 'candidate content or report mismatch')
    report=(p.parent/'REPORT.md').read_text()
    require(all(re.search(r'^## '+re.escape(h)+r'\s*\n\s*\S',report,re.M) for h in REPORT_HEADINGS), 'candidate report lacks required sections')
    lean=any(n.endswith('.lean') for n in files)
    if status=='isolated_pass':
        require(lean and {'build.log','axioms.log'}<=files.keys(), 'isolated PASS requires Lean source and build/axiom evidence')
    if status=='no_lean_change':
        require(not lean, 'no_lean_change cannot contain Lean candidates')
    if expected is not None:
        require(digest(p)==expected, 'candidate manifest digest mismatch')
    return digest(p),status


def seal(root, old, build_status):
    require(old['status']=='in_progress' and old['assignee'] in AUTHORS, 'only active author claims may be sealed')
    directory=candidate_dir(old);p=safe_path(root,directory+'/MANIFEST.json')
    require(not p.exists(), 'manifest already sealed; never overwrite published evidence')
    m=dict(schema=1,change_id=old['id'],claim_id=old['claim_id'],base_commit=old['base_commit'],baseline_sha256=old['claim_baseline'],build_status=build_status,files=candidate_files(root,directory))
    p.write_text(json.dumps(m,indent=2,sort_keys=True)+'\n')
    try:
        h,_=validate_candidate(root,old,directory)
    except Exception:
        p.unlink();raise
    return directory,h


def _committed_digest(root, commit, path):
    # Content of path at an immutable commit; None if the object is not available (e.g. shallow clone).
    import subprocess
    try:
        blob=subprocess.run(['git','-C',str(root),'show',f'{commit}:{path}'],capture_output=True,check=True).stdout
    except (OSError,subprocess.CalledProcessError):
        return None
    return hashlib.sha256(blob).hexdigest()


def validate_integration(root, old, receipt, expected=None, historical=False, info=None):
    """Check a receipt. At emission (historical=False) every evidence path must match the
    working tree. During replay (historical=True) a published receipt stays replayable after
    later legitimate edits: files under knowledge/integrations/ are immutable and must still
    match; any other bound path (e.g. a Lean source) is checked against the receipt's
    immutable source_commit, falling back to the working tree, and is recorded as
    unverifiable when neither is available (shallow clone) instead of failing replay."""
    require(receipt==f"knowledge/integrations/{old['claim_id']}.json", 'invalid integration receipt path')
    p=safe_path(root,receipt);m=json.loads(p.read_text())
    require(m.get('schema')==1 and m.get('change_id')==old['id'] and m.get('candidate_sha256')==old['candidate_digest'], 'integration receipt must bind accepted candidate')
    require(hex_id(m.get('source_commit'),40), 'integration source commit required')
    require(isinstance(m.get('catalogue_records'),list) and m['catalogue_records'] and all(isinstance(s,str) and s.strip() for s in m['catalogue_records']), 'documented catalogue IDs required')
    require(isinstance(m.get('documentation'),str) and m['documentation'].strip(), 'release documentation required')
    status=m.get('build_status')
    require(status in {'integrated_host_pass','existing_result_confirmed'}, 'integrated build or existing result evidence required')
    if old['candidate_build_status']=='isolated_pass':
        require(status=='integrated_host_pass', 'new Lean code requires integrated host PASS')
    evidence=m.get('evidence');require(isinstance(evidence,dict) and evidence, 'build evidence hashes required')
    unverified=[]
    for path,h in evidence.items():
        require(hex_id(h), 'integration evidence hash required')
        q=safe_path(root,path)
        if not historical or path.startswith('knowledge/integrations/'):
            require(q.is_file() and digest(q)==h, 'integration evidence mismatch')
        elif not (q.is_file() and digest(q)==h):
            committed=_committed_digest(root,m['source_commit'],path)
            if committed is None:
                unverified.append(path)
            else:
                require(committed==h, f'integration evidence mismatch at source commit: {path}')
    if info is not None: info['unverified']=unverified
    if expected is not None:
        require(digest(p)==expected, 'integration receipt digest mismatch')
    return digest(p)


def validate_scope_extension(old, e):
    """Only add work to a never-claimed follow-up; bind the ordinary change chain."""
    allowed = {'type','actor','state','change_id','previous','note',
               'scope_extension_reason','schema','id','created_utc'}
    require(set(e) <= allowed and e['type']=='change' and e['state']=='open'
            and e['actor'] in {'chatgpt','claude'}, 'invalid follow-up extension event')
    require(old['id']==e['change_id'] and old['latest']==e.get('previous'),
            'follow-up extension requires current predecessor')
    require(old['parent_id'] and old['status']=='open'
            and all(old.get(key) is None for key in
                    ('assignee','author','claim_id','base_commit','claim_baseline',
                     'candidate_dir','candidate_digest','candidate_build_status',
                     'resolution_revision','integration_receipt','integrator')),
            'only a never-claimed open follow-up may be extended')
    require(all(isinstance(e.get(k),str) and e[k].strip()
                for k in ('note','scope_extension_reason')), 'missing extension or reason')


def transition(root, changes, old, e):
    """Apply task-specific transitions, or return False for legacy review transitions."""
    actor,state,prior=e['actor'],e['state'],old['status']
    if 'scope_extension_reason' in e:
        validate_scope_extension(old,e)
        addition = ('\n\n[Scope extension '+e['id']+' by '+actor+
                    '; reason: '+e['scope_extension_reason']+']\n'+e['note'])
        old['description'] += addition
        old.update(latest=e['id'],note=old['description'])
        return True
    if state=='in_progress':
        require(actor in AUTHORS and prior in {'open','partial','in_progress'}, 'invalid claim/progress transition')
        if prior=='in_progress':
            require(old['assignee']==actor and e.get('claim_id')==old['claim_id'], 'progress must bind active claim')
        else:
            require(not any(v['status']=='in_progress' and v['assignee']==actor for v in changes.values()), ('Dot' if actor=='dot' else actor.capitalize())+' already has an active claim')
            require(hex_id(e.get('base_commit'),40) and hex_id(e.get('claim_baseline')), 'claim source revision missing')
            old.update(assignee=actor,author=actor,claim_id=e['id'],base_commit=e['base_commit'],claim_baseline=e['claim_baseline'],candidate_dir=None,candidate_digest=None,candidate_build_status=None,resolution_revision=None,integration_receipt=None)
    elif prior=='in_progress':
        require(actor==old['assignee'] and e.get('claim_id')==old['claim_id'] and state in {'open','partial','blocked','candidate_ready'}, 'active claim cannot be changed by another role')
        if state=='candidate_ready' or e.get('candidate_dir'):
            h,b=validate_candidate(root,old,e.get('candidate_dir'),e.get('resolution_revision'),ready=state=='candidate_ready')
            require(e.get('resolution_revision')==h,'candidate digest required')
            old.update(candidate_dir=e['candidate_dir'],candidate_digest=h,candidate_build_status=b,resolution_revision=h)
        old['assignee']=None
    elif state=='candidate_verified':
        verifier=VERIFIER[old.get('author') or 'dot']
        require(actor==verifier and prior=='candidate_ready' and e.get('resolution_revision')==old['candidate_digest'], f'{verifier} must verify the exact submitted candidate (never its author)')
    elif state=='candidate_accepted':
        # Re-acceptance after an integration block (owner decision 2026-12-13) binds the same candidate.
        require(actor=='chatgpt' and prior in {'candidate_verified','integration_blocked'} and e.get('resolution_revision')==old['candidate_digest'], 'ChatGPT must countercheck the exact verified candidate')
    elif state=='integration_blocked':
        # Owner decision 2026-12-13: the integrator returns an accepted candidate to ChatGPT when a
        # gate outside the candidate (baseline/configuration migration, build budget, missing tool)
        # prevents integration. The mathematical acceptance and the candidate digest are retained.
        require(actor in {'claude','chatgpt'} and prior=='candidate_accepted' and e.get('resolution_revision')==old['candidate_digest'], 'integration block must bind the exact accepted candidate')
        require(len((e.get('note') or '').strip())>=40, 'integration block requires the specific gate and requested decision')
    elif prior in {'candidate_ready','candidate_verified','candidate_accepted','integration_blocked','blocked'}:
        if state=='open':
            require(actor in {'claude','chatgpt'}, 'reviewer must reopen with reasons')
            old['resolution_revision']=None
        elif prior=='candidate_accepted' and state=='resolved_pending_review':
            # Owner decision 2026-12-13: Claude integrates; ChatGPT's integration remains valid history.
            require(actor in {'chatgpt','claude'},'only ChatGPT or Claude integrates an accepted candidate')
            info={}
            h=validate_integration(root,old,e.get('integration_receipt'),e.get('resolution_revision'),historical=True,info=info)
            require(e.get('resolution_revision')==h,'integration receipt digest required')
            old.update(resolution_revision=h,integration_receipt=e['integration_receipt'],integrator=actor,receipt_unverified_paths=' '.join(info.get('unverified',[])) or None)
        else:
            raise ValueError(f'invalid candidate transition {actor}: {prior} -> {state}')
    else:
        return False
    old.update(status=state,latest=e['id'],note=e['note'])
    return True


def followup(changes, e):
    old=changes.get(e.get('change_id'))
    require(old and old['status']=='in_progress' and old['assignee'] in AUTHORS and e['actor']==old['assignee'] and e.get('previous')==old['latest'] and e.get('claim_id')==old['claim_id'], 'follow-up requires active parent claim')
    require(e['state']=='open' and type(e.get('blocking')) is bool, 'invalid follow-up state')
    cid=f"CR-{e['actor']}-"+e['id'];require(cid not in changes,'duplicate follow-up')
    changes[cid]=init_change(dict(id=cid,status='open',note=e['note'],target_kind=None,target_id=None,latest=e['id'],resolution_revision=None,parent_id=old['id'],blocking=int(e['blocking'])))
    old['latest']=e['id']


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('command',choices=['seal']);p.add_argument('change_id');p.add_argument('--build-status',choices=sorted(BUILD_STATES),required=True);a=p.parse_args()
    with sqlite3.connect(ROOT/'knowledge/RESEARCH.sqlite') as c:
        c.row_factory=sqlite3.Row;r=c.execute('SELECT * FROM _review_changes WHERE id=?',(a.change_id,)).fetchone()
        require(r is not None,'unknown task');old=dict(r)
    directory,h=seal(ROOT,old,a.build_status)
    print(json.dumps({'candidate_dir':directory,'resolution_revision':h}))


if __name__=='__main__':main()
