#!/usr/bin/env python3
"""Task claims and immutable candidate submissions; no Lean proof or audit runner."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sqlite3
import subprocess

ROOT = Path(__file__).resolve().parent.parent
FIELDS = ('description', 'assignee', 'claim_id', 'base_commit', 'claim_baseline',
          'candidate_dir', 'candidate_digest', 'candidate_build_status', 'parent_id',
          'blocking', 'integration_receipt', 'integrator', 'receipt_unverified_paths', 'author', 'proof_authors', 'candidate_verifier', 'candidate_acceptor', 'resolution_verifier')
# Owner decision 2026-12-13 (later): Claude may also reserve and submit candidates. Each author
# holds at most one active claim; a candidate is never verified by its own author. Dot's
# candidates are verified by Claude, Claude's candidates by ChatGPT; ChatGPT accepts both.
LEGACY_AUTHORS = ('dot', 'claude')
VERIFIER = {'dot': 'claude', 'claude': 'chatgpt'}  # historical replay only
AUTHORS = ('dot', 'claude', 'chatgpt')
TASK_PROTOCOL = 2
# Exact pre-activation history. Only task events existing byte-for-byte at this commit may use v1.
LEGACY_TASK_BASE = '8153c436d4bb58479c3dbe0129af27e1074e769a'
PROVENANCE_TABLE = 'knowledge/task_provenance.json'
PROVENANCE_SHA256 = 'c5f825770b04d9e17cd9a45fbed3ad19a86d71f8e0d266fb043791cfe7a5eb67'
TASK_EVENTS = {'change', 'followup_change'}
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


def proof_author_list(value):
    require(isinstance(value,list) and bool(value) and all(x in AUTHORS for x in value)
            and value==sorted(set(value)), 'proof_authors must be a nonempty sorted unique actor list')
    require(len(value)<len(AUTHORS), 'no independent actor remains for review')
    return value


def provenance_table(root):
    p=safe_path(root,PROVENANCE_TABLE)
    require(p.is_file() and digest(p)==PROVENANCE_SHA256, 'legacy provenance table missing or altered')
    data=json.loads(p.read_text())
    require(data.get('schema')==1 and hex_id(data.get('review_base'),40), 'invalid provenance table')
    entries=data.get('entries')
    require(isinstance(entries,list), 'invalid provenance entries')
    seen=set()
    for r in entries:
        require(re.fullmatch(r'CL-[0-9]+[a-z]?',r['id']) and hex_id(r['claim_id'],32)
                and hex_id(r['base_commit'],40) and all(hex_id(r[k]) for k in ('candidate_digest','draft_sha256','support_sha256','report_sha256')),
                'invalid historical candidate identity')
        require(r['id'] not in seen and proof_author_list(r['proof_authors'])==['chatgpt','dot'],
                'duplicate or invalid historical proof authors')
        require(r['draft_path'].startswith('knowledge/reports/') and r['draft_path'].endswith('.lean'), 'invalid original draft path')
        seen.add(r['id'])
    return data


def legacy_provenance_row(root,old):
    # Identity of an actual sealed attempt, not merely a CL number, actor or task text.
    if not old.get('candidate_digest'):
        return None
    for r in provenance_table(root)['entries']:
        if all(r[k]==old.get(k) for k in ('id','claim_id','candidate_digest','base_commit')):
            return r
    return None


def effective_proof_authors(root,old):
    if old.get('proof_authors'):
        return set(proof_author_list(old['proof_authors'].split(',')))
    row=legacy_provenance_row(root,old)
    return set(row['proof_authors']) if row else None


def bind_proof_authors(root,old,e,required=None,established=None):
    known=effective_proof_authors(root,old)
    declared=e.get('proof_authors')
    if established is not None:
        value=set(proof_author_list(established))
        require(known is None or known==value, 'proof authorship cannot change within a sealed attempt')
    else:
        require(known is not None, 'unmapped historical proof provenance; reopen and seal a new attempt')
        value=known
    if declared is not None:
        require(set(proof_author_list(declared))==value, 'proof authorship cannot change within a sealed attempt')
    if required:
        require(required in value, 'proof authorship must include the responsible author')
    old['proof_authors']=','.join(sorted(value))
    return value


def require_provenance_check(e):
    require(e.get('provenance_checked') is True, 'independent provenance check required; inspect original sources and record findings')


def check_known_draft_reuse(root,directory,files,authors):
    # A known reused, still-unintegrated proof cannot lose its author by resealing.
    known=provenance_table(root)['entries']
    support=safe_path(root,directory+'/support.tsv')
    lines=set(support.read_text().splitlines()) if support.is_file() else set()
    for r in known:
        if r['draft_sha256'] in files.values() or r['draft_path']+'\t'+r['draft_sha256'] in lines:
            require('chatgpt' in authors,'known ChatGPT proof draft reused without attributed author')


def verify_legacy_provenance_table(root):
    data=provenance_table(root)
    review_base=data['review_base']
    subprocess.run(['git','-C',str(root),'merge-base','--is-ancestor',review_base,LEGACY_TASK_BASE],check=True)
    def read(rev,path):
        return subprocess.check_output(['git','-C',str(root),'show',f'{rev}:{path}'])
    def sha(raw):
        return hashlib.sha256(raw).hexdigest()
    for r in data['entries']:
        directory=f"candidates/{r['id']}/{r['claim_id']}"
        raw=read(review_base,directory+'/MANIFEST.json')
        require(sha(raw)==r['candidate_digest'], 'historical manifest digest mismatch')
        m=json.loads(raw)
        require(m.get('change_id')==r['id'] and m.get('claim_id')==r['claim_id'] and m.get('base_commit')==r['base_commit']
                and m.get('build_status') in READY and 'proof_authors' not in m, 'historical manifest identity mismatch')
        support=read(review_base,directory+'/support.tsv')
        report=read(review_base,directory+'/REPORT.md')
        require(sha(support)==r['support_sha256']==m['files']['support.tsv'] and sha(report)==r['report_sha256']==m['files']['REPORT.md'],
                'historical manifest support/report digest mismatch')
        source=read(r['base_commit'],r['draft_path'])
        require(sha(source)==r['draft_sha256'] and (r['draft_path']+'\t'+r['draft_sha256']) in support.decode().splitlines(),
                'historical reused draft digest mismatch')
        claim=json.loads(read(review_base,f"knowledge/events/dot/{r['claim_id']}.json"))
        require(claim['actor']=='dot' and claim['id']==r['claim_id'] and claim['change_id']==r['id'] and
                claim['state']=='in_progress' and claim['base_commit']==r['base_commit'], 'historical reservation identity mismatch')
    return len(data['entries'])


def legacy_event_blobs(root):
    # Check actual immutable Git objects, never a timestamp supplied in an event.
    try:
        raw=subprocess.check_output(['git','-C',str(root),'ls-tree','-r','-z',LEGACY_TASK_BASE,'--','knowledge/events'])
    except (OSError,subprocess.CalledProcessError) as err:
        raise ValueError('exact pre-activation task history missing; restore Git objects') from err
    result={}
    for line in raw.split(b'\0'):
        if line:
            header,path=line.split(b'\t',1)
            mode,kind,blob=header.decode().split()
            if mode=='100644' and kind=='blob':
                result[path.decode()]=blob
    return result


def event_protocol(root,p,e,legacy=None):
    if e.get('type') not in TASK_EVENTS:
        return legacy
    if e.get('task_protocol')==TASK_PROTOCOL:
        return legacy
    require('task_protocol' not in e, 'unsupported task protocol')
    if legacy is None:
        legacy=legacy_event_blobs(root)
    path=f"knowledge/events/{e['actor']}/{e['id']}.json"
    raw=p.read_bytes()
    blob=hashlib.sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest()
    require(legacy.get(path)==blob, 'new or altered task event cannot use historical protocol')
    return legacy


def manifest_proof_authors(root,directory):
    m=json.loads(safe_path(root,directory+'/MANIFEST.json').read_text())
    return proof_author_list(m['proof_authors']) if 'proof_authors' in m else None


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


def seal(root, old, build_status, proof_authors):
    require(old['status']=='in_progress' and old['assignee'] in AUTHORS, 'only active author claims may be sealed')
    directory=candidate_dir(old);p=safe_path(root,directory+'/MANIFEST.json')
    require(not p.exists(), 'manifest already sealed; never overwrite published evidence')
    authors=proof_author_list(proof_authors)
    require(old['assignee'] in authors, 'proof authorship must include claim author')
    files=candidate_files(root,directory)
    check_known_draft_reuse(root,directory,files,authors)
    m=dict(schema=1,change_id=old['id'],claim_id=old['claim_id'],base_commit=old['base_commit'],baseline_sha256=old['claim_baseline'],build_status=build_status,proof_authors=authors,files=files)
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


def transition_v1(root, changes, old, e):
    """Apply task-specific transitions, or return False for legacy review transitions."""
    actor,state,prior=e['actor'],e['state'],old['status']
    if state=='in_progress':
        require(actor in LEGACY_AUTHORS and prior in {'open','partial','in_progress'}, 'invalid claim/progress transition')
        if prior=='in_progress':
            require(old['assignee']==actor and e.get('claim_id')==old['claim_id'], 'progress must bind active claim')
        else:
            require(not any(v['status']=='in_progress' and v['assignee']==actor for v in changes.values()), ('Dot' if actor=='dot' else actor.capitalize())+' already has an active claim')
            require(hex_id(e.get('base_commit'),40) and hex_id(e.get('claim_baseline')), 'claim source revision missing')
            old.update(assignee=actor,author=actor,claim_id=e['id'],base_commit=e['base_commit'],claim_baseline=e['claim_baseline'],candidate_dir=None,candidate_digest=None,candidate_build_status=None,resolution_revision=None,integration_receipt=None,proof_authors=None,candidate_verifier=None,candidate_acceptor=None,resolution_verifier=None)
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
        old['candidate_verifier']=actor
    elif state=='candidate_accepted':
        # Re-acceptance after an integration block (owner decision 2026-12-13) binds the same candidate.
        require(actor=='chatgpt' and prior in {'candidate_verified','integration_blocked'} and e.get('resolution_revision')==old['candidate_digest'], 'ChatGPT must countercheck the exact verified candidate')
        old['candidate_acceptor']=actor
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


def transition(root,changes,old,e):
    if 'task_protocol' not in e:
        return transition_v1(root,changes,old,e)
    require(e['task_protocol']==TASK_PROTOCOL, 'unsupported task protocol')
    actor,state,prior=e['actor'],e['state'],old['status']
    require(actor in AUTHORS, 'unknown task actor')
    if state=='in_progress':
        require(prior in {'open','partial','in_progress'}, 'invalid claim/progress transition')
        if prior=='in_progress':
            require(old['assignee']==actor and e.get('claim_id')==old['claim_id'], 'progress must bind active claim')
        else:
            require(not any(v['status']=='in_progress' and v['assignee']==actor for v in changes.values()), actor.capitalize()+' already has an active claim')
            require(hex_id(e.get('base_commit'),40) and hex_id(e.get('claim_baseline')), 'claim source revision missing')
            old.update(assignee=actor,author=actor,claim_id=e['id'],base_commit=e['base_commit'],claim_baseline=e['claim_baseline'],
                       candidate_dir=None,candidate_digest=None,candidate_build_status=None,resolution_revision=None,
                       integration_receipt=None,integrator=None,receipt_unverified_paths=None,proof_authors=None,
                       candidate_verifier=None,candidate_acceptor=None,resolution_verifier=None)
    elif prior=='in_progress':
        require(actor==old['assignee'] and e.get('claim_id')==old['claim_id'] and state in {'open','partial','blocked','candidate_ready'}, 'active claim cannot be changed by another role')
        if state=='candidate_ready' or e.get('candidate_dir'):
            h,b=validate_candidate(root,old,e.get('candidate_dir'),e.get('resolution_revision'),ready=state=='candidate_ready')
            require(e.get('resolution_revision')==h,'candidate digest required')
            authors=manifest_proof_authors(root,e['candidate_dir'])
            require(authors is not None and authors==e.get('proof_authors'), 'new submission must seal and bind explicit proof authorship')
            check_known_draft_reuse(root,e['candidate_dir'],candidate_files(root,e['candidate_dir']),authors)
            bind_proof_authors(root,old,e,old['author'],established=authors)
            old.update(candidate_dir=e['candidate_dir'],candidate_digest=h,candidate_build_status=b,resolution_revision=h)
        old['assignee']=None
    elif state=='candidate_verified':
        require(prior in {'candidate_ready','candidate_verified','candidate_accepted','integration_blocked'} and e.get('resolution_revision')==old['candidate_digest'], 'verify exact sealed candidate')
        authors=bind_proof_authors(root,old,e,old.get('author'))
        require(actor not in authors, 'proof author may not verify own candidate')
        require_provenance_check(e)
        old.update(candidate_verifier=actor,candidate_acceptor=None)
    elif state=='candidate_accepted':
        require(prior in {'candidate_verified','candidate_accepted','integration_blocked'} and e.get('resolution_revision')==old['candidate_digest'], 'accept exact independently verified candidate')
        authors=bind_proof_authors(root,old,e,old.get('author'))
        require(old.get('candidate_verifier') in AUTHORS and old['candidate_verifier'] not in authors and actor not in authors, 'acceptance requires independent verification and non-author acceptance')
        require_provenance_check(e)
        old['candidate_acceptor']=actor
    elif state=='integration_blocked':
        require(prior=='candidate_accepted' and e.get('resolution_revision')==old['candidate_digest'], 'integration block must bind exact accepted candidate')
        require(len((e.get('note') or '').strip())>=40, 'integration block requires specific gate and decision')
    elif state=='resolved_pending_review':
        if prior=='candidate_accepted':
            authors=bind_proof_authors(root,old,e,old.get('author'))
            require(all(old.get(k) in AUTHORS and old[k] not in authors for k in ('candidate_verifier','candidate_acceptor')), 'integration requires independently verified and accepted candidate')
            require(set(AUTHORS)-authors-{actor}, 'integration would leave no independent verifier; choose an author as integrator or another eligible actor')
            info={}
            h=validate_integration(root,old,e.get('integration_receipt'),e.get('resolution_revision'),historical=True,info=info)
            require(e.get('resolution_revision')==h,'integration receipt digest required')
            old.update(resolution_revision=h,integration_receipt=e['integration_receipt'],integrator=actor,
                       receipt_unverified_paths=' '.join(info.get('unverified',[])) or None,resolution_verifier=None)
        else:
            require(prior in {'open','partial','needs_triage'} and old.get('target_kind') in {'record','anchor','module'}, 'new proof obligations require a sealed candidate; only direct review corrections use direct resolution')
            require(hex_id(e.get('resolution_revision')), 'corrected revision or evidence digest required')
            old.update(proof_authors=None,author=actor,claim_id=None,base_commit=None,claim_baseline=None,candidate_dir=None,candidate_digest=None,candidate_build_status=None,candidate_verifier=None,candidate_acceptor=None,integration_receipt=None,receipt_unverified_paths=None)
            authors=bind_proof_authors(root,old,e,actor,established=proof_author_list(e.get('proof_authors')))
            require(set(AUTHORS)-authors-{actor}, 'resolution has no independent verifier')
            old.update(resolution_revision=e['resolution_revision'],integrator=actor,resolution_verifier=None)
    elif state in {'verified','closed'}:
        require(prior in ({'resolved_pending_review','verified'} if state=='verified' else {'verified'}) and hex_id(e.get('resolution_revision')) and e['resolution_revision']==old['resolution_revision'], 'verification/closure must bind identical resolution and prior state')
        integrator=old.get('integrator') or 'chatgpt'  # historical direct resolutions
        authors=bind_proof_authors(root,old,e,old.get('author') or integrator)
        if old.get('candidate_digest'):
            require(all(old.get(k) in AUTHORS and old[k] not in authors for k in ('candidate_verifier','candidate_acceptor')), 'historical candidate requires independent verification and acceptance; reopen if necessary')
        require(not old.get('receipt_unverified_paths'),'integration evidence paths unverified')
        if state=='verified':
            require(actor!=integrator and actor not in authors, 'never verify own proof or integration')
            require_provenance_check(e)
            old['resolution_verifier']=actor
        else:
            require(old.get('resolution_verifier') in AUTHORS and old['resolution_verifier'] not in authors|{integrator}, 'closure requires independent verification of identical resolution')
            require(not any(v.get('parent_id')==old['id'] and v.get('blocking') and v['status']!='closed' for v in changes.values()),'blocking follow-up remains open')
    elif state=='open':
        require(prior in {'open','partial','needs_triage','blocked','candidate_ready','candidate_verified','candidate_accepted','integration_blocked','resolved_pending_review','verified'}, 'invalid reopen')
        old.update(resolution_revision=None,resolution_verifier=None)
    elif state in {'partial','needs_triage','blocked'}:
        require(prior in {'open','partial','needs_triage','blocked'},'invalid non-claim progress')
    else:
        raise ValueError(f'invalid task transition {actor}: {prior} -> {state}')
    old.update(status=state,latest=e['id'],note=e['note'])
    return True


def followup(changes, e):
    old=changes.get(e.get('change_id'))
    require(old and old['status']=='in_progress' and old['assignee'] in (AUTHORS if e.get('task_protocol')==TASK_PROTOCOL else LEGACY_AUTHORS) and e['actor']==old['assignee'] and e.get('previous')==old['latest'] and e.get('claim_id')==old['claim_id'], 'follow-up requires active parent claim')
    require(e['state']=='open' and type(e.get('blocking')) is bool, 'invalid follow-up state')
    cid=f"CR-{e['actor']}-"+e['id'];require(cid not in changes,'duplicate follow-up')
    changes[cid]=init_change(dict(id=cid,status='open',note=e['note'],target_kind=None,target_id=None,latest=e['id'],resolution_revision=None,parent_id=old['id'],blocking=int(e['blocking'])))
    old['latest']=e['id']


def main():
    import sys
    if sys.argv[1:]==['check-legacy-provenance']:
        print(json.dumps({'status':'LEGACY_PROVENANCE_PASS','entries':verify_legacy_provenance_table(ROOT)}));return
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('command',choices=['seal']);p.add_argument('change_id');p.add_argument('--build-status',choices=sorted(BUILD_STATES),required=True);p.add_argument('--proof-author',action='append',choices=AUTHORS,required=True);a=p.parse_args()
    with sqlite3.connect(ROOT/'knowledge/RESEARCH.sqlite') as c:
        c.row_factory=sqlite3.Row;r=c.execute('SELECT * FROM _review_changes WHERE id=?',(a.change_id,)).fetchone()
        require(r is not None,'unknown task');old=dict(r)
    directory,h=seal(ROOT,old,a.build_status,sorted(set(a.proof_author)))
    print(json.dumps({'candidate_dir':directory,'resolution_revision':h}))


if __name__=='__main__':main()
