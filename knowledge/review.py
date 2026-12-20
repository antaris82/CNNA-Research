#!/usr/bin/env python3
"""Materialize the catalogue and its append-only, revision-bound review decisions."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import shutil
import sqlite3
import tempfile
import uuid
from collections import Counter
from contextlib import closing
import re
from datetime import datetime, timezone
import subprocess
import tomllib
import task_workflow as tasks
import config_migrations
import paper_scope
import review_identity
import review_conflicts as forks
import review_notes

KB = Path(__file__).resolve().parent
ROOT = KB.parent
BASE = KB / 'catalogue.sqlite.gz'
DB = KB / 'RESEARCH.sqlite'
EVENTS = KB / 'events'
CATALOGUE_ROOT = KB / 'catalogue_events'
CATALOGUE_EVENTS = CATALOGUE_ROOT / 'chatgpt'  # legacy name: ChatGPT author deltas
# Owner decision 2026-12-13: Claude maintains integration-related catalogue rows only.
CATALOGUE_ACTORS = {'chatgpt': None, 'claude': {'module_queue', 'anchors', 'record_anchor_links'}, 'dot': {'module_queue', 'anchors', 'record_anchor_links'}}
CONFLICT_REPAIRS = KB / 'conflict_repairs'
PROTECTED_TABLES = {'workflow_initial_revisions','workflow_legacy_changes','workflow_legacy_change_document'}
META = KB / 'BASELINE.json'
DOT_ASSIGNMENTS = KB / 'dot_assignments.json'  # owner assignments to Dot (any layer)
ROLES = {'chatgpt': {'initial': {'submitted'}, 'countercheck': {'confirmed', 'changes_requested'}},
         'claude': {'review': {'approved', 'partial', 'changes_requested'}},
         'dot': {'survey': {'observed', 'partial', 'changes_requested'}}}
PREFIX = '_review_'
# Event-id invariant (owner/ChatGPT request 2026-12-14): every published event id is 32 lowercase
# hex digits, as produced by emit(). Enforced in read_events(), the common entry of rebuild, emit,
# repair and CI, so hand-written or connector-published events are covered too. Closed list of the
# six historical 33-hex ChatGPT events, each bound to actor and exact file SHA-256; they stay valid
# as events, references, predecessors and erratum targets and are never renamed.
EVENT_ID = re.compile(r'[0-9a-f]{32}')
LEGACY_EVENT_IDS = {
    'a754c7f53804cfda6d5f735ef95a12101': ('chatgpt', 'f7b1a5a5d12d77a695fbf44742af15df61444dadb7ec5727c1fe3f4aa2fa32e5'),
    'a754c7f53804cfda6d5f735ef95a12102': ('chatgpt', '59a06ce02f05563ef146742564a6859b15251bd19cd2291bc210d97fc06ee49f'),
    'a754c7f53804cfda6d5f735ef95a12103': ('chatgpt', 'c913df9415a355df548eef7ab1c02ccbba1269c39d52890985f50d0771bdc40f'),
    'a754c7f53804cfda6d5f735ef95a12104': ('chatgpt', '31114497219a4abfafc09d4745ce0db9311d7744c04551871de3b998432bc797'),
    'a754c7f53804cfda6d5f735ef95a12105': ('chatgpt', 'da082eb24d9af3dc9d61be58b1e6fa984b9817ccff0612c1f917d1dd44bf8924'),
    'a754c7f53804cfda6d5f735ef95a12201': ('chatgpt', '527af9c046eeb3ae79748ca6af630a5802b49f5ee427bb424774012bdd3ea099'),
}
# Owner decision 2026-12-14: published event notes must be correctable without rewriting
# history. An erratum is an append-only event of the original actor that supersedes only the
# note text of one earlier event; state, revisions, digests and receipts are not touchable.
ERRATUM_KEYS = {'type','actor','state','target_event','previous','note','reason','schema','id','created_utc'}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def canonical(x):
    return json.dumps(x, ensure_ascii=False, sort_keys=True, separators=(',', ':'))


def rev(x):
    return hashlib.sha256(canonical(x).encode()).hexdigest()


def rows(c, q, args=()):
    return [dict(r) for r in c.execute(q, args)]


def unpack(path):
    with gzip.open(BASE, 'rb') as f, path.open('wb') as g:
        shutil.copyfileobj(f, g)
    meta=json.loads(META.read_text())
    require(sha(BASE)==meta['catalogue_gzip_sha256'] and sha(path)==meta['database_sha256'], 'catalogue snapshot digest mismatch')


def table_columns(c):
    return {n: [x[1] for x in c.execute('PRAGMA table_info("'+n+'")')] for (n,) in c.execute("SELECT name FROM sqlite_master WHERE type='table' AND name NOT LIKE 'sqlite_%'") if not n.startswith(PREFIX)}


def catalogue_events():
    events={}
    for p in sorted(CATALOGUE_ROOT.glob('*/*.json')):
        e=json.loads(p.read_text()); eid=e['id']
        require(eid==p.stem and eid not in events and e['actor']==p.parent.name and e['actor'] in CATALOGUE_ACTORS and e['schema']==1, f'invalid catalogue event {p}')
        allowed=CATALOGUE_ACTORS[e['actor']]
        require(allowed is None or set(e['tables'])<=allowed, f'catalogue tables not permitted for {e["actor"]}: {p}')
        require(e['base_sha256']==json.loads(META.read_text())['catalogue_gzip_sha256'], f'wrong base for {eid}')
        events[eid]=e
    ordered=[];prev=None
    while events:
        candidates=[e for e in events.values() if e.get('previous')==prev]
        require(len(candidates)==1,'catalogue event fork or missing predecessor')
        e=candidates[0];prev=e['id'];ordered.append(events.pop(prev))
    return ordered


def apply_catalogue(c):
    tables=table_columns(c)
    for e in catalogue_events():
        for t,ops in e['tables'].items():
            require(t in tables and t not in PROTECTED_TABLES, f'forbidden catalogue table {t}')
            cols=tables[t];require(cols==ops['columns'],f'column mismatch {t}')
            where=' AND '.join('"'+n+'" IS ?' for n in cols)
            for row in ops.get('delete',[]):
                require(len(row)==len(cols),f'bad deleted row {t}')
                hit=c.execute(f'SELECT rowid FROM "{t}" WHERE {where} LIMIT 1',row).fetchone()
                require(hit is not None, f'catalogue deletion precondition failed: {e["id"]} {t}')
                c.execute(f'DELETE FROM "{t}" WHERE rowid=?',(hit[0],))
            add=ops.get('insert',[])
            c.executemany(f'INSERT INTO "{t}" VALUES ('+','.join('?' for _ in cols)+')',add)
    for t,k in [('records','id'),('anchors','anchor_id'),('module_queue','module'),('proof_obligations','id')]:
        a,b=c.execute(f'SELECT count(*),count(DISTINCT {k}) FROM {t}').fetchone();require(a==b,f'duplicate canonical ID in {t}')
    require(not c.execute('SELECT 1 FROM record_anchor_links l LEFT JOIN records r ON r.id=l.record_id LEFT JOIN anchors a ON a.anchor_id=l.anchor_id WHERE r.id IS NULL OR a.anchor_id IS NULL LIMIT 1').fetchone(),'dangling record-anchor link')
    c.commit()


def publish_delta(edited, note, tables_requested, actor='chatgpt'):
    # Compare an explicitly edited local DB against the current canonical projection.
    # The editor is responsible for a fresh checkout. Git retains concurrent reviewer events.
    require(edited.is_file() and note.strip(),'edited database and evidence note required')
    require(actor in CATALOGUE_ACTORS,'unknown catalogue actor')
    with tempfile.TemporaryDirectory(dir=KB) as d:
        p=Path(d)/'canonical.sqlite';unpack(p);old=sqlite3.connect(p);new=None
        try:
            apply_catalogue(old)
            new=sqlite3.connect(f'file:{edited}?mode=ro',uri=True)
            chain=catalogue_events(); head=chain[-1]['id'] if chain else ''
            stamp=new.execute('SELECT base_sha256,head FROM _review_catalogue_head').fetchone()
            require(stamp==(json.loads(META.read_text())['catalogue_gzip_sha256'],head),'edited database was not copied from the current canonical head')
            tc=table_columns(old);require(tc==table_columns(new),'catalogue schema changed; explicit migration required')
            delta={}
            selected=set(tables_requested or tc)
            require(selected<=tc.keys(),'unknown table in --table')
            for t in sorted(selected):
                x=Counter(old.execute(f'SELECT * FROM "{t}"'));y=Counter(new.execute(f'SELECT * FROM "{t}"'))
                if x!=y:
                    require(t not in PROTECTED_TABLES,f'protected baseline evidence {t}')
                    delta[t]={'columns':tc[t],'delete':sorted((list(v) for v in (x-y).elements()),key=canonical),'insert':sorted((list(v) for v in (y-x).elements()),key=canonical)}
        finally:
            old.close()
            if new is not None:new.close()
    require(delta,'no catalogue delta')
    allowed=CATALOGUE_ACTORS[actor]
    if allowed is not None:
        require(set(delta)<=allowed, f'{actor} may only change {sorted(allowed)}; delta touches {sorted(delta)}')
    prev=catalogue_events();require((prev[-1]['id'] if prev else '')==head,'catalogue advanced during editing; reconcile first');eid=uuid.uuid4().hex
    e=dict(schema=1,id=eid,actor=actor,previous=prev[-1]['id'] if prev else None,base_sha256=json.loads(META.read_text())['catalogue_gzip_sha256'],note=note,tables=delta,created_utc=datetime.now(timezone.utc).isoformat())
    d=CATALOGUE_ROOT/actor;d.mkdir(parents=True,exist_ok=True);p=d/(eid+'.json');p.write_text(json.dumps(e,ensure_ascii=False,indent=2)+'\n')
    try:rebuild()
    except Exception:p.unlink();raise
    print(p.relative_to(ROOT))


def entities(c):
    result = {}
    modules = {r['module']: r for r in rows(c, 'SELECT * FROM module_queue')}
    anchors = {r['anchor_id']: r for r in rows(c, 'SELECT * FROM anchors')}
    actual = {}
    for key, r in modules.items():
        p = ROOT / r['path']
        actual[key] = sha(p) if p.is_file() else 'MISSING'
    source_ok=all(actual[k]==r['source_sha256'] for k,r in modules.items())
    cfgs=['lean-toolchain','lakefile.toml','lake-manifest.json','CONTINUUM_RESEARCH/MATHLIB_BRIDGE/lean-toolchain','CONTINUUM_RESEARCH/MATHLIB_BRIDGE/lakefile.toml','CONTINUUM_RESEARCH/MATHLIB_BRIDGE/lake-manifest.json']
    meta=json.loads(META.read_text()); config_actual={f:sha(ROOT/f) if (ROOT/f).is_file() else 'MISSING' for f in cfgs}
    active_config=config_migrations.active_hashes(ROOT,meta)
    source_ok=source_ok and all(config_actual[f]==active_config[f] for f in cfgs)
    source_ok=source_ok and (ROOT/config_migrations.EXPORTER).is_file() and sha(ROOT/config_migrations.EXPORTER)==active_config[config_migrations.EXPORTER]
    if source_ok:
        actual_native=config_migrations.module_paths(tomllib.loads((ROOT/'lakefile.toml').read_text()))
        source_ok=actual_native=={n:r['path'] for n,r in modules.items() if r['layer']=='native'}
    host_actual={f:sha(KB/'host0206'/f) if (KB/'host0206'/f).is_file() else 'MISSING' for f in meta['host_exports']}
    source_ok=source_ok and all(host_actual[f]==v['sha256_gzip'] for f,v in meta['host_exports'].items())
    epoch=rev([sorted(actual.items()),config_actual,host_actual])
    for key, r in modules.items():
        bound = {k: r[k] for k in ('module', 'layer', 'path', 'source_sha256')}
        result['module', key] = (rev([bound, epoch]), source_ok and actual[key] == r['source_sha256'], 'legacy_inventory')
    for key, a in anchors.items():
        m = modules.get(a['module'])
        valid = bool(source_ok and m and actual[a['module']] == a['source_sha256'] == m['source_sha256'])
        result['anchor', key] = (rev([a, epoch]), valid, 'legacy_reference')
    links = {}
    for r in rows(c, 'SELECT * FROM record_anchor_links'):
        links.setdefault(r['record_id'], []).append(r)
    lit = {}
    for t in ('literature_evidence', 'literature_links', 'novelty_ledger_record_links'):
        for r in rows(c, f'SELECT * FROM {t}'):
            lit.setdefault(r['record_id'], []).append([t, r])
    ledger = {r['ledger_id']: r for r in rows(c, 'SELECT * FROM novelty_ledger_v2')}
    bibliography = {r['reference_id']: r for r in rows(c, 'SELECT * FROM bibliography')}
    for r in rows(c, 'SELECT * FROM records'):
        key = r['id']; ll = links.get(key, [])
        aa = [(x['anchor_id'], result.get(('anchor', x['anchor_id']))) for x in ll]
        l = lit.get(key, [])
        detail = [ledger.get(x[1].get('ledger_id')) if x[0] == 'novelty_ledger_record_links' else bibliography.get(x[1].get('reference_id')) for x in l]
        valid = source_ok and all(a and a[1] for _, a in aa)
        result['record', key] = (rev([epoch,r, sorted(ll, key=canonical), sorted(aa, key=canonical), sorted(l,key=canonical), sorted(detail,key=canonical)]), valid, 'unsubmitted')
    return review_identity.apply_scopes(c,result,ROOT,META)


def read_events():
    out = {}
    legacy_tasks = None
    for p in sorted(EVENTS.rglob('*.json')):
        e = json.loads(p.read_text()); eid = e['id']
        require(eid == p.stem and e['actor'] == p.parent.name, f'event path mismatch: {p}')
        legacy = LEGACY_EVENT_IDS.get(eid)
        require(EVENT_ID.fullmatch(eid) or (legacy and legacy == (e['actor'], sha(p))), f'invalid event id {eid!r}: 32 lowercase hex required')
        require(eid not in out, f'duplicate event {eid}')
        require(e['actor'] in ROLES and e['schema'] == 1, f'invalid event {eid}')
        require(isinstance(e.get('note'), str) and e['note'].strip(), f'missing evidence note {eid}')
        legacy_tasks=tasks.event_protocol(ROOT,p,e,legacy_tasks)
        out[eid] = e
    return out


def replay(c, ent, events):
    # Old decisions remain in history even after a record revision changes.
    legacy = {r['id']: r for r in rows(c, 'SELECT * FROM workflow_legacy_changes')}
    changes = {key: {'id':key, 'status':r['initial_status'], 'note':r['description'], 'target_kind':None, 'target_id':None, 'latest':None, 'resolution_revision':None} for key,r in legacy.items()}
    for r in rows(c,'SELECT * FROM proof_obligations'):
        if r['id'] not in changes:
            changes[r['id']]={'id':r['id'],'status':'open','note':r['problem']+' | '+r['target'],'target_kind':None,'target_id':None,'latest':None,'resolution_revision':None}
    for v in changes.values(): tasks.init_change(v)
    history, latest = {}, {}
    legacy_initial={(r['target_kind'],r['target_id'],r['revision']) for r in rows(c,'SELECT * FROM workflow_initial_revisions')}
    active, conflicts, blocked_targets, blocked_changes, worker_blocked = forks.partition(events, CONFLICT_REPAIRS)
    pending = dict(active)
    worker_head=None
    errata_head={}
    while pending:
        ready = [i for i,e in pending.items() if all(not e.get(k) or e[k] in history for k in forks.REFS) and all(k in history for k in e.get('blocking_dependencies',[]))]
        require(ready, 'missing event reference or cycle: ' + ', '.join(sorted(pending)[:5]))
        for eid in sorted(ready):
            e = pending.pop(eid); actor=e['actor']; typ=e['type']; state=e['state']
            if actor=='dot' and typ in ('change','followup_change'):
                require(e.get('worker_previous')==worker_head,'conflicting Dot worker events')
                worker_head=eid
            if typ == 'review':
                phase=e['phase']; key=(e['target_kind'],e['target_id'],e['revision'],phase)
                require(e['target_kind'] in ('record','anchor','module') and len(e['revision'])==64, 'invalid target revision')
                require(state in ROLES[actor].get(phase,set()), 'role cannot perform this review')
                require(latest.get(key)==e.get('previous'), f'conflicting review decisions for {key}')
                if phase=='review' and state=='approved':
                    sub=history.get(e.get('submission'))
                    valid_sub=sub and sub['type']=='review' and sub['phase']=='initial' and sub['state']=='submitted' and all(sub[k]==e[k] for k in ('target_kind','target_id','revision'))
                    require(valid_sub or (e['target_kind'],e['target_id'],e['revision']) in legacy_initial,'Claude approval requires a submitted revision')
                if phase=='countercheck':
                    approved=history.get(e.get('approval'))
                    require(approved and approved['type']=='review' and approved['phase']=='review' and approved['state']=='approved' and all(approved[k]==e[k] for k in ('target_kind','target_id','revision')), 'countercheck requires exact Claude approval')
                elif e.get('approval'):
                    raise ValueError('approval reference only valid for countercheck')
                latest[key]=eid
                if state=='changes_requested':
                    cid='CR-'+actor+'-'+eid
                    require(cid not in changes,'duplicate change request')
                    changes[cid]={'id':cid,'status':'open','note':e['note'],'target_kind':e['target_kind'],'target_id':e['target_id'],'latest':eid,'resolution_revision':None}
                if state=='changes_requested': tasks.init_change(changes[cid])
            elif typ == 'open_change':
                require(state=='open' and e['target_kind'] in ('record','anchor','module') and len(e['revision'])==64, 'invalid new change')
                cid='CR-'+actor+'-'+eid
                changes[cid]={'id':cid,'status':'open','note':e['note'],'target_kind':e['target_kind'],'target_id':e['target_id'],'latest':eid,'resolution_revision':None}
                tasks.init_change(changes[cid])
            elif typ == 'followup_change':
                tasks.followup(changes,e)
            elif typ == 'erratum':
                require(set(e)<=ERRATUM_KEYS and state=='recorded' and isinstance(e.get('reason'),str) and e['reason'].strip(), 'invalid erratum: only a corrected note and a reason may be recorded')
                target=history.get(e.get('target_event'))
                require(target is not None and target['type']!='erratum', 'erratum must name a published non-erratum event')
                require(target['actor']==actor, 'only the original actor may correct an event note')
                require(errata_head.get(e['target_event'])==e.get('previous'), 'conflicting errata for one event')
                errata_head[e['target_event']]=eid
            elif typ == 'change':
                cid=e['change_id']; old=changes.get(cid)
                require(old is not None, f'unknown change {cid}')
                require(old['latest']==e.get('previous'), f'conflicting change decisions {cid}')
                if state=='closed':
                    require(not any(v['parent_id']==cid and v['blocking'] and v['status']!='closed' for v in changes.values()), 'blocking follow-up remains open')
                if tasks.transition(ROOT,changes,old,e):
                    history[eid]=e
                    continue
                # The integrator (default ChatGPT, as in all pre-2026-12-13 history) may not
                # verify its own resolution; the other reviewer verifies; the integrator closes.
                integrator=old.get('integrator') or 'chatgpt'
                allowed = {'chatgpt': {'partial':{'open','needs_triage','partial','resolved_pending_review'},'resolved_pending_review':{'open','partial','needs_triage'}},'claude':{'open':{'partial','resolved_pending_review','verified','closed','needs_triage','open'}}}
                other={'chatgpt':'claude','claude':'chatgpt'}[integrator]
                allowed.setdefault(other,{})['verified']={'resolved_pending_review'}
                allowed.setdefault(integrator,{})['closed']={'verified'}
                if integrator=='claude': allowed['chatgpt']['open']={'resolved_pending_review','verified'}
                require(old['status'] in allowed.get(actor,{}).get(state,set()), f'invalid change transition {actor}: {old["status"]} -> {state}')
                if state=='resolved_pending_review':
                    require(bool(re.fullmatch(r'[0-9a-f]{64}',e.get('resolution_revision') or '')), 'resolution must name corrected revision or evidence SHA-256')
                    old['resolution_revision']=e['resolution_revision'];old['integrator']=actor
                if state in ('verified','closed'):
                    require(e.get('resolution_revision')==old['resolution_revision'], 'verification must reference identical resolution')
                    if state=='verified': old['resolution_verifier']=actor
                old.update(status=state,latest=eid,note=e['note'])
            else:
                raise ValueError(f'unknown event type {typ}')
            history[eid]=e
    # Corrected notes are shown with a visible marker; the original stays in _review_events.
    c.execute('CREATE TABLE _review_event_notes (event_id TEXT PRIMARY KEY, actor TEXT, original_note TEXT, corrected_note TEXT, corrected_by TEXT, reason TEXT, corrections INTEGER)')
    for target,head in sorted(errata_head.items()):
        x=history[head];n=1;p=x
        while p.get('previous'): p=history[p['previous']];n+=1
        c.execute('INSERT INTO _review_event_notes VALUES (?,?,?,?,?,?,?)',(target,x['actor'],history[target]['note'],x['note'],head,x['reason'],n))
    for v in changes.values():
        head=errata_head.get(v['latest'])
        if head: v['note']=f"[corrected by erratum {head}; original note kept in event {v['latest']}] {history[head]['note']}"
    c.execute('CREATE TABLE _review_events (id TEXT PRIMARY KEY, actor TEXT, type TEXT, payload TEXT)')
    c.executemany('INSERT INTO _review_events VALUES (?,?,?,?)', [(i,e['actor'],e['type'],canonical(e)) for i,e in sorted(events.items())])
    c.execute('CREATE TABLE _review_conflicts (id TEXT PRIMARY KEY, payload TEXT)')
    c.executemany('INSERT INTO _review_conflicts VALUES (?,?)',[(x['id'],canonical(x)) for x in conflicts])
    c.execute('CREATE TABLE _review_conflict_state (dot_worker_blocked INTEGER)')
    c.execute('INSERT INTO _review_conflict_state VALUES (?)',(int(worker_blocked),))
    for cid in blocked_changes:
        if cid in changes: changes[cid]['status']='conflict'

    extra=', '.join(k+(' INTEGER' if k=='blocking' else ' TEXT') for k in tasks.FIELDS)
    c.execute('CREATE TABLE _review_changes (id TEXT PRIMARY KEY, status TEXT, note TEXT, target_kind TEXT, target_id TEXT, latest TEXT, resolution_revision TEXT, '+extra+', baseline_matches INTEGER)')
    fields=('id','status','note','target_kind','target_id','latest','resolution_revision')+tasks.FIELDS
    c.executemany('INSERT INTO _review_changes VALUES ('+','.join('?' for _ in range(len(fields)+1))+')', [tuple(v[k] for k in fields)+(int(not v['claim_baseline'] or v['claim_baseline']==sha(META)),) for v in changes.values()])
    c.execute('''CREATE TABLE _review_status (target_kind TEXT,target_id TEXT,revision TEXT,source_matches INTEGER,chatgpt_initial TEXT,claude_status TEXT,chatgpt_countercheck TEXT,dot_status TEXT,release_status TEXT,claude_event TEXT,initial_event TEXT,catalogue_review_status TEXT,paper_status TEXT,paper_scope_note TEXT,PRIMARY KEY(target_kind,target_id))''')
    dot_modules={r['module'] for r in rows(c,'SELECT module FROM dot_module_coverage')}
    record_kinds={r['id']:r['kind'] for r in rows(c,'SELECT id,kind FROM records')}
    dot_records={key for key,kind in record_kinds.items() if kind=='dot_review_group'}
    paper_policy=paper_scope.load()
    paper_links={}
    for obligation in rows(c,'SELECT id,problem,target FROM proof_obligations'):
        for profile in paper_scope.profile_ids(obligation['problem']):
            paper_links.setdefault(profile,{})[obligation['id']]=obligation['target']
    for cid,ch in changes.items():
        if ch['target_kind']=='record':
            paper_links.setdefault(ch['target_id'],{})[cid]=ch['description']
    c.execute('CREATE TABLE _review_paper_obligations (record_id TEXT,change_id TEXT,claim_scope TEXT,link_role TEXT,scope_reason TEXT,PRIMARY KEY(record_id,change_id))')
    values=[]
    for (kind,key),(revision,valid,initial) in ent.items():
        def decision(phase):
            return history.get(latest.get((kind,key,revision,phase)),{})
        a,b,d,f=map(decision,('initial','review','survey','countercheck'))
        initial_state=a.get('state','legacy_initial_recorded' if (kind,key,revision) in legacy_initial else initial)
        initial_ok=initial_state in ('submitted','legacy_initial_recorded')
        block=any(v['target_kind']==kind and v['target_id']==key and v['status']!='closed' for v in changes.values())
        final=f.get('state','pending') if f.get('approval')==b.get('id') else 'pending'
        if (kind,key) in blocked_targets: release='conflict'
        elif not valid: release='source_mismatch'
        elif block or b.get('state')=='changes_requested' or final=='changes_requested' or d.get('state')=='changes_requested': release='not_released'
        elif b.get('state')=='approved' and final=='confirmed' and initial_ok: release='released'
        elif b.get('state')=='approved': release='awaiting_countercheck'
        elif initial_ok: release='awaiting_review'
        else:
            # Unsubmitted evidence and inventory are not a mathematical release backlog.
            # Conflicts, invalid sources, blocking changes and explicit reviews take precedence.
            if kind=='record' and key in record_kinds and record_kinds[key]!='problem_profile':
                release='archived'
            elif kind in ('anchor','module'):
                release='inventory_only'
            else:
                release='awaiting_initial'
        dot_legacy='legacy_review_reported' if (kind=='module' and key in dot_modules) or (kind=='record' and key in dot_records) else 'pending'
        catalogue_status='review_confirmed' if release=='released' else release
        paper_status='not_a_paper_profile'
        paper_note=None
        if kind=='record' and record_kinds.get(key)=='problem_profile':
            paper_status,links,paper_note=paper_scope.assessment(
                key,revision,release,review_identity.LAST_MODES.get((kind,key),()),
                paper_policy,paper_links.get(key,{}),changes)
            _,extensions=paper_scope.extension_links(
                key,revision,paper_policy,paper_links.get(key,{}),changes)
            c.executemany('INSERT INTO _review_paper_obligations VALUES (?,?,?,?,?)',
                          [(key,cid,claim,'open_extension' if cid in extensions else 'required_proof',
                            extensions.get(cid)) for cid,claim in sorted(links.items())])
            if release=='released':
                release=paper_status
        values.append((kind,key,revision,int(valid),initial_state,b.get('state','pending'),final,d.get('state',dot_legacy),release,b.get('id'),a.get('id'),catalogue_status,paper_status,paper_note))
    c.executemany('INSERT INTO _review_status VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?)',values)
    c.execute('CREATE TABLE _review_identity (target_kind TEXT, target_id TEXT, identity_mode TEXT, binding_completeness TEXT, PRIMARY KEY(target_kind,target_id))')
    c.executemany('INSERT INTO _review_identity VALUES (?,?,?,?)',[(k,i,m[0],m[1] if len(m)==2 else m[1]) for (k,i),m in review_identity.LAST_MODES.items()])
    c.execute("CREATE VIEW _review_publication_status AS SELECT *, 'not_peer_reviewed' AS external_peer_review_status FROM _review_status")
    c.execute("CREATE VIEW _review_change_publication_status AS SELECT *, 'not_peer_reviewed' AS external_peer_review_status FROM _review_changes")
    # The canonical record payload (including old status text) is preserved verbatim.
    c.execute("CREATE VIEW _review_catalogue_records AS SELECT r.*, r.status AS historical_status, s.revision, s.source_matches, s.release_status AS current_release_status, s.catalogue_review_status, s.paper_status, s.paper_scope_note, s.claude_status AS current_claude_status, s.chatgpt_countercheck AS current_countercheck, CASE WHEN r.kind='problem_profile' THEN 'mathematical_profile' WHEN r.kind='proof_obligation' THEN 'historical_obligation_reference' ELSE 'evidence_or_archive' END AS record_role FROM records r JOIN _review_status s ON s.target_kind='record' AND s.target_id=r.id")


def rebuild():
    # Never overwrite the previous local projection if replay fails.
    with tempfile.TemporaryDirectory(dir=KB) as d:
        p=Path(d)/'working.sqlite';unpack(p)
        c=sqlite3.connect(p);c.row_factory=sqlite3.Row
        try:
            apply_catalogue(c); ent=entities(c); replay(c,ent,read_events())
            chain=catalogue_events();c.execute('CREATE TABLE _review_catalogue_head (base_sha256 TEXT,head TEXT)')
            c.execute('INSERT INTO _review_catalogue_head VALUES (?,?)',(json.loads(META.read_text())['catalogue_gzip_sha256'],chain[-1]['id'] if chain else ''));c.commit()
            require(c.execute('PRAGMA integrity_check').fetchone()[0]=='ok','SQLite integrity failure')
            counts=rows(c,'SELECT release_status,count(*) AS count FROM _review_status GROUP BY release_status')
            change_counts=rows(c,'SELECT status,count(*) AS count FROM _review_changes GROUP BY status')
            conflict_count=c.execute('SELECT count(*) FROM _review_conflicts').fetchone()[0]
        finally:c.close()
        p.replace(DB)
    with closing(sqlite3.connect(DB)) as c, c:
        lines=['# CNNA change list (generated; do not edit)','', 'Canonical decisions: catalogue plus knowledge/events. Legacy descriptions: workflow_legacy_changes and proof_obligations.', '', '| ID | Status | Assignee | Parent | Task | Latest evidence note |','|---|---|---|---|---|---|']
        for cid,state,assignee,parent,description,note in c.execute('SELECT id,status,assignee,parent_id,description,note FROM _review_changes ORDER BY id'):
            def cell(s): return (s or '').replace('|','\\|').replace('\n',' ')[:1000]
            lines.append(f'| {cid} | {state} | {cell(assignee)} | {cell(parent)} | {cell(description)} | {cell(note)} |')
        (KB/'CNNA_CHANGE_LIST.md').write_text('\n'.join(lines)+'\n')
    print(canonical({'status':counts,'changes':change_counts,'conflicts':conflict_count}))


def emit(e):
    e.update(schema=1,id=uuid.uuid4().hex,created_utc=datetime.now(timezone.utc).isoformat())
    if e['type'] in tasks.TASK_EVENTS:
        e['task_protocol']=tasks.TASK_PROTOCOL
    if e['actor']=='dot' and e['type'] in ('change','followup_change'):
        active,_,_,_,worker_blocked=forks.partition(read_events(),CONFLICT_REPAIRS)
        require(not worker_blocked,'Dot worker conflict requires explicit repair')
        es=[x for x in active.values() if x['actor']=='dot' and x['type'] in ('change','followup_change')]
        heads={x['id'] for x in es}-{x.get('worker_previous') for x in es}
        require(len(heads)<=1,'Dot worker fork')
        e['worker_previous']=next(iter(heads),None)
    p=EVENTS/e['actor']/(e['id']+'.json');p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(json.dumps(e,ensure_ascii=False,indent=2)+'\n')
    try:
        active,_,_,_,_=forks.partition(read_events(),CONFLICT_REPAIRS)
        require(e['id'] in active,'new event would be quarantined')
        rebuild()
    except Exception:
        p.unlink();raise
    print(p.relative_to(ROOT))


def repair_conflict(group_id,replacement_path,note):
    # The responsible actor supplies a fresh non-releasing decision in JSON.
    # Both files are published together; neither original branch is deleted.
    rebuild()
    with closing(sqlite3.connect(DB)) as c, c:
        c.row_factory=sqlite3.Row
        row=c.execute('SELECT payload FROM _review_conflicts WHERE id=?',(group_id,)).fetchone()
        require(row is not None,'unknown unresolved conflict')
        group=json.loads(row[0]);e=json.loads(replacement_path.read_text())
        require(e.get('schema')==1 and e.get('actor') in ROLES and re.fullmatch(r'[0-9a-f]{32}',e.get('id','')) and isinstance(e.get('note'),str) and e['note'].strip() and note.strip(),'invalid replacement metadata')
        require(e['id'] not in read_events(),'replacement must be a fresh event')
        require(tuple(group['slot']) in forks.slots(e),'replacement must occupy the conflicting slot')
        if e['type']=='review':
            require(e['state'] in {'submitted','partial','changes_requested','observed'},'repair may not grant a release/approval')
            row=c.execute('SELECT revision,source_matches FROM _review_status WHERE target_kind=? AND target_id=?',(e['target_kind'],e['target_id'])).fetchone()
            require(row and row[0]==e['revision'] and row[1],'replacement review must bind current target')
        elif e['type']=='erratum':
            require(set(e)<=ERRATUM_KEYS and e['state']=='recorded' and isinstance(e.get('reason'),str) and e['reason'].strip(), 'invalid erratum replacement')
            active,_,_,_,_=forks.partition(read_events(),CONFLICT_REPAIRS)
            target=active.get(e.get('target_event'))
            require(target is not None and target['type']!='erratum' and target['actor']==e['actor'], 'erratum replacement requires the original actor and active non-erratum target')
        else:
            require(e['type'] in {'change','followup_change'} and e['state'] in {'open','partial','blocked','in_progress'} and e.get('task_protocol')==tasks.TASK_PROTOCOL,'repair may not accept or close a candidate and must use current task protocol')
            if e['state']=='in_progress':
                require(e.get('claim_baseline')==sha(META) and not c.execute('SELECT 1 FROM _review_status WHERE source_matches=0 LIMIT 1').fetchone(),'replacement claim baseline mismatch')
    rp=CONFLICT_REPAIRS/(group_id+'.json');ep=EVENTS/e['actor']/(e['id']+'.json')
    require(not rp.exists() and not ep.exists(),'repair already exists')
    rp.parent.mkdir(parents=True,exist_ok=True);ep.parent.mkdir(parents=True,exist_ok=True)
    rp.write_text(json.dumps(dict(schema=1,actor='chatgpt',slot=group['slot'],heads=group['heads'],replacement=e['id'],note=note),indent=2)+'\n')
    ep.write_text(json.dumps(e,ensure_ascii=False,indent=2)+'\n')
    try:
        active,_,_,_,_=forks.partition(read_events(),CONFLICT_REPAIRS)
        require(e['id'] in active,'replacement is quarantined by another conflict')
        rebuild()
    except Exception:
        rp.unlink();ep.unlink();raise
    print(rp.relative_to(ROOT));print(ep.relative_to(ROOT))


def build_parser():
    p=argparse.ArgumentParser(description=__doc__);sub=p.add_subparsers(dest='cmd',required=True)
    sub.add_parser('rebuild');s=sub.add_parser('publish-delta');s.add_argument('edited_database',type=Path);s.add_argument('--note',required=True);s.add_argument('--table',action='append');s.add_argument('--actor',choices=sorted(CATALOGUE_ACTORS),default='chatgpt')
    s=sub.add_parser('status');s.add_argument('kind',choices=['record','anchor','module']);s.add_argument('id')
    s=sub.add_parser('queue');s.add_argument('--status',default='awaiting_review');s.add_argument('--kind',default='record');s.add_argument('--limit',type=int,default=30)
    s=sub.add_parser('changes');s.add_argument('--status')
    s=sub.add_parser('review');s.add_argument('actor',choices=ROLES);s.add_argument('phase');s.add_argument('kind',choices=['record','anchor','module']);s.add_argument('id');s.add_argument('revision');s.add_argument('state');s.add_argument('--note',required=True);s.add_argument('--approval')
    s=sub.add_parser('open-change');s.add_argument('actor',choices=ROLES);s.add_argument('kind',choices=['record','anchor','module']);s.add_argument('id');s.add_argument('revision');s.add_argument('--note',required=True)
    s=sub.add_parser('change');s.add_argument('actor',choices=ROLES);s.add_argument('id');s.add_argument('state');s.add_argument('--note',required=True);s.add_argument('--resolution-revision');s.add_argument('--candidate');s.add_argument('--integration');s.add_argument('--proof-author',action='append',choices=tasks.AUTHORS);s.add_argument('--provenance-checked',action='store_true')
    s=sub.add_parser('followup');s.add_argument('actor',choices=tasks.AUTHORS);s.add_argument('id');s.add_argument('--note',required=True);s.add_argument('--blocking',action='store_true')
    s=sub.add_parser('dot-queue');s.add_argument('--limit',type=int,default=30)
    s=sub.add_parser('task-queue');s.add_argument('actor',choices=tasks.AUTHORS);s.add_argument('--limit',type=int,default=30)
    s=sub.add_parser('conflicts');s.add_argument('--assert-clear',action='store_true')
    s=sub.add_parser('erratum');s.add_argument('actor',choices=ROLES);s.add_argument('event');s.add_argument('--note',required=True,help='complete corrected note text');s.add_argument('--reason',required=True)
    s=sub.add_parser('notes')
    s=sub.add_parser('repair-conflict');s.add_argument('id');s.add_argument('replacement',type=Path);s.add_argument('--note',required=True)
    return p


def main():
    a=build_parser().parse_args()
    if a.cmd=='rebuild':rebuild();return
    if a.cmd=='repair-conflict':repair_conflict(a.id,a.replacement,a.note);return
    if a.cmd=='publish-delta':publish_delta(a.edited_database,a.note,a.table,a.actor);return
    if a.cmd in ('review','change','open-change','followup','erratum'):rebuild()
    require(DB.exists(),'run review.py rebuild first')
    c=sqlite3.connect(DB);c.row_factory=sqlite3.Row
    try:
        if a.cmd=='status':
            out=rows(c,'SELECT * FROM _review_publication_status WHERE target_kind=? AND target_id=?',(a.kind,a.id))
            for r in out:
                r['event_note_errata']=review_notes.for_target(c,a.kind,a.id)
                if a.kind=='record':
                    r['linked_obligations']=rows(c,"SELECT p.change_id AS id,COALESCE(ch.status,'missing') AS status,p.claim_scope AS target,p.link_role,p.scope_reason FROM _review_paper_obligations p LEFT JOIN _review_changes ch ON ch.id=p.change_id WHERE p.record_id=? ORDER BY p.change_id",(a.id,))
        elif a.cmd=='queue':out=rows(c,'SELECT * FROM _review_status WHERE target_kind=? AND release_status=? ORDER BY target_id LIMIT ?',(a.kind,a.status,a.limit))
        elif a.cmd=='changes':
            out=rows(c,'SELECT * FROM _review_change_publication_status'+(' WHERE status=?' if a.status else '')+' ORDER BY id',(a.status,) if a.status else ())
            notes=review_notes.all_notes(c)
            for r in out:
                r['event_note_errata']=review_notes.for_change(notes,r['id'])
        elif a.cmd=='conflicts':
            out=[json.loads(r[0]) for r in c.execute('SELECT payload FROM _review_conflicts ORDER BY id')]
            if a.assert_clear: require(not out,'unresolved published event forks; inspect conflicts')
        elif a.cmd in ('dot-queue','task-queue'):
            actor='dot' if a.cmd=='dot-queue' else a.actor
            if actor=='dot': require(not c.execute('SELECT dot_worker_blocked FROM _review_conflict_state').fetchone()[0],'Dot worker conflict requires explicit repair')
            # Owner assignments (knowledge/dot_assignments.json) put listed open/partial tasks of any
            # layer ahead of ordinary native work, in the owner's priority order.
            assigned={t['id']:t for t in (json.loads(DOT_ASSIGNMENTS.read_text())['tasks'] if actor=='dot' and DOT_ASSIGNMENTS.is_file() else [])}
            layer_filter=" AND (p.layer='NATIVE' OR ch.parent_id IS NOT NULL)" if a.cmd=='dot-queue' else ""
            out=rows(c,f"SELECT ch.*,p.layer,p.target,p.reuse,p.evidence_and_scope FROM _review_changes ch LEFT JOIN proof_obligations p ON p.id=ch.id WHERE (ch.status='in_progress' AND ch.assignee=?) OR (ch.status IN ('open','partial'){layer_filter}) ORDER BY CASE WHEN ch.status='in_progress' THEN 0 WHEN p.layer='NATIVE' THEN 1 ELSE 2 END,ch.id",(actor,))
            seen={r['id'] for r in out}
            if assigned:
                q=','.join('?' for _ in assigned)
                out+=[r for r in rows(c,f"SELECT ch.*,p.layer,p.target,p.reuse,p.evidence_and_scope FROM _review_changes ch LEFT JOIN proof_obligations p ON p.id=ch.id WHERE ch.status IN ('open','partial') AND ch.id IN ({q})",tuple(assigned)) if r['id'] not in seen]
            for r in out:
                if r['id'] in assigned: r['owner_assignment']=assigned[r['id']]
            out.sort(key=lambda r:(0 if r['status']=='in_progress' else 1 if r['id'] in assigned else 2 if r.get('layer')=='NATIVE' else 3, assigned.get(r['id'],{}).get('priority',0), r['id']))
            out=out[:a.limit]
        elif a.cmd=='notes':out=review_notes.all_notes(c)
        elif a.cmd=='erratum':
            active,_,_,_,_=forks.partition(read_events(),CONFLICT_REPAIRS)
            target=active.get(a.event)
            require(target is not None and target['type']!='erratum','erratum must name an active published non-erratum event')
            require(target['actor']==a.actor,'only the original actor may correct an event note')
            es=[e for e in active.values() if e['type']=='erratum' and e['target_event']==a.event]
            heads=set(e['id'] for e in es)-set(e.get('previous') for e in es);require(len(heads)<=1,'erratum fork')
            c.close();emit(dict(type='erratum',actor=a.actor,state='recorded',target_event=a.event,previous=next(iter(heads),None),note=a.note,reason=a.reason));return
        elif a.cmd=='open-change':
            r=rows(c,'SELECT * FROM _review_status WHERE target_kind=? AND target_id=?',(a.kind,a.id));require(r and r[0]['revision']==a.revision,'stale target')
            c.close();emit(dict(type='open_change',actor=a.actor,state='open',target_kind=a.kind,target_id=a.id,revision=a.revision,note=a.note));return
        elif a.cmd=='review':
            r=rows(c,'SELECT * FROM _review_status WHERE target_kind=? AND target_id=?',(a.kind,a.id));require(r and r[0]['revision']==a.revision and r[0]['source_matches'],'stale or unbound review target')
            # Determine previous head by replay references, not by timestamps.
            require(r[0]['release_status']!='conflict','target conflict requires explicit repair')
            if a.phase=='initial' and a.kind=='record':
                record=c.execute('SELECT kind FROM records WHERE id=?',(a.id,)).fetchone()
                require(record and record['kind']=='problem_profile','only mathematical problem profiles enter the record release workflow; create a scoped profile for a new mathematical claim')
            active,_,_,_,_=forks.partition(read_events(),CONFLICT_REPAIRS)
            es=[e for e in active.values() if e['type']=='review' and (e['target_kind'],e['target_id'],e['revision'],e['phase'])==(a.kind,a.id,a.revision,a.phase)]
            heads=set(e['id'] for e in es)-set(e.get('previous') for e in es);require(len(heads)<=1,'review fork')
            if a.phase=='review' and a.state=='approved':require(r[0]['chatgpt_initial'] in ('submitted','legacy_initial_recorded'),'initial submission required')
            if a.phase=='countercheck':require(a.approval==r[0]['claude_event'] and r[0]['claude_status']=='approved' and r[0]['chatgpt_initial'] in ('submitted','legacy_initial_recorded'),'initial submission and latest Claude approval required')
            c.close();emit(dict(type='review',actor=a.actor,phase=a.phase,target_kind=a.kind,target_id=a.id,revision=a.revision,state=a.state,note=a.note,previous=next(iter(heads),None),approval=a.approval,submission=r[0]['initial_event'] if a.phase=='review' else None));return
        else:
            r=rows(c,'SELECT * FROM _review_changes WHERE id=?',(a.id,));require(r,'unknown change');old=r[0]
            require(old['status']!='conflict','change conflict requires explicit repair')
            if a.cmd=='followup':
                c.close();emit(dict(type='followup_change',actor=a.actor,change_id=a.id,state='open',note=a.note,previous=old['latest'],claim_id=old['claim_id'],blocking=a.blocking));return
            e=dict(type='change',actor=a.actor,change_id=a.id,state=a.state,note=a.note,previous=old['latest'],resolution_revision=a.resolution_revision,claim_id=old['claim_id'],task_protocol=tasks.TASK_PROTOCOL)
            if a.proof_author: e['proof_authors']=sorted(set(a.proof_author))
            if a.provenance_checked: e['provenance_checked']=True
            if a.actor in tasks.AUTHORS and a.state=='in_progress' and old['status']!='in_progress':
                require(not c.execute("SELECT 1 FROM _review_status WHERE source_matches=0 LIMIT 1").fetchone(),'source baseline mismatch')
                e.update(base_commit=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),claim_baseline=sha(META))
                if a.actor!='dot':
                    # Non-Dot authors have no worker chain; replay is topological, so a new claim must
                    # follow the latest event of every earlier claim by the same author (serial-claim check).
                    e['blocking_dependencies']=[x['latest'] for x in rows(c,'SELECT latest FROM _review_changes WHERE author=? AND latest IS NOT NULL ORDER BY id',(a.actor,))]
            if a.state in ('candidate_ready','candidate_verified','candidate_accepted') or (a.state in ('resolved_pending_review','verified','closed') and old.get('candidate_digest')):
                require(old['baseline_matches'] and not c.execute("SELECT 1 FROM _review_status WHERE source_matches=0 LIMIT 1").fetchone(),'stale candidate baseline; reopen and revalidate')
            if a.candidate:
                h,_=tasks.validate_candidate(ROOT,old,a.candidate,a.resolution_revision,ready=a.state=='candidate_ready');e.update(candidate_dir=a.candidate,resolution_revision=h)
                authors=tasks.manifest_proof_authors(ROOT,a.candidate)
                if authors is not None:
                    require(not a.proof_author or e['proof_authors']==authors,'declared authors differ from sealed provenance')
                    e['proof_authors']=authors
            if a.state=='closed':
                children=rows(c,'SELECT latest,status FROM _review_changes WHERE parent_id=? AND blocking=1',(a.id,))
                require(all(x['status']=='closed' for x in children),'blocking follow-up remains open')
                e['blocking_dependencies']=[x['latest'] for x in children]
            if a.integration:
                h=tasks.validate_integration(ROOT,old,a.integration,a.resolution_revision);e.update(integration_receipt=a.integration,resolution_revision=h)
                receipt=json.loads((ROOT/a.integration).read_text())
                require(all(c.execute('SELECT 1 FROM records WHERE id=?',(rid,)).fetchone() for rid in receipt['catalogue_records']),'integration catalogue records missing')
            c.close();emit(e);return
        c.close();print(json.dumps(out,ensure_ascii=False,indent=2))
    finally:
        c.close()


if __name__=='__main__':main()
