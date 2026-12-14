"""Fail-closed, target-local event fork quarantine; published events stay immutable."""
import hashlib
import json
import re
from pathlib import Path


REFS = ('previous','approval','submission','worker_previous','target_event')


def require(ok,message):
    if not ok: raise ValueError(message)


def canonical(x):
    return json.dumps(x,ensure_ascii=False,sort_keys=True,separators=(',',':'))


def slots(e):
    t=e['type'];p=e.get('previous');out=[]
    if t=='review':
        out.append(('review',e['target_kind'],e['target_id'],e['revision'],e['phase'],p))
    elif t in ('change','followup_change'):
        out.append(('change',e['change_id'],p))
        if e['actor']=='dot': out.append(('dot_worker',e.get('worker_previous')))
    elif t=='erratum':
        # One correction chain per published event; parallel errata are a fork.
        out.append(('erratum',e['target_event'],p))
    return out


def dependencies(e):
    return {e[k] for k in REFS if e.get(k)} | set(e.get('blocking_dependencies',[]))


def descendants(events, roots):
    dead=set(roots)
    while True:
        add={i for i,e in events.items() if i not in dead and dependencies(e)&dead}
        if not add: return dead
        dead.update(add)


def group_id(slot,heads):
    return hashlib.sha256(canonical([list(slot),sorted(heads)]).encode()).hexdigest()


def malformed_revision_repair(events, descriptor, path):
    """Quarantine an exact malformed ChatGPT countercheck, never a valid event.
    The replacement remains an ordinary event and must pass ordinary replay.
    """
    d=descriptor; bad=d.get('event')
    require(d.get('schema')==1 and d.get('actor')=='chatgpt' and
            isinstance(d.get('note'),str) and d['note'].strip() and
            isinstance(bad,dict), 'invalid malformed revision repair metadata')
    eid=bad.get('id'); replacement=d.get('replacement')
    require(isinstance(eid,str) and re.fullmatch(r'[0-9a-f]{32}',eid) and
            path.stem=='malformed-'+eid and events.get(eid)==bad,
            'malformed revision repair payload mismatch')
    require(bad.get('schema')==1 and bad.get('type')=='review' and
            bad.get('actor')=='chatgpt' and bad.get('phase')=='countercheck' and
            bad.get('state')=='confirmed' and bad.get('target_kind')=='record' and
            re.fullmatch(r'[0-9a-f]{63}',bad.get('revision','')),
            'repair may quarantine only an invalid 63-hex record countercheck')
    a=events.get(bad.get('approval'),{})
    rev=a.get('revision','')
    require(a.get('type')=='review' and a.get('actor')=='claude' and
            a.get('phase')=='review' and a.get('state')=='approved' and
            re.fullmatch(r'[0-9a-f]{64}',rev) and
            all(a.get(k)==bad.get(k) for k in ('target_kind','target_id')) and
            any(rev[:i]+rev[i+1:]==bad['revision'] for i in range(64)),
            'malformed revision repair must bind the exact Claude approval')
    require(descendants(events,{eid})=={eid}, 'malformed event has dependent events')
    good=events.get(replacement,{})
    require(replacement!=eid and re.fullmatch(r'[0-9a-f]{32}',replacement or '') and
            good.get('id')==replacement and good.get('revision')==rev and
            all(good.get(k)==bad.get(k) for k in
                ('schema','type','actor','phase','state','target_kind','target_id',
                 'previous','approval','submission')),
            'malformed revision repair requires a fresh exact ordinary countercheck')
    return eid


def partition(events, directory):
    # Repair files must specify competing siblings AND a fresh replacement in
    # the same slot. The ordinary replay validates the replacement's authority
    # and state transition. No published history is rewritten.
    discarded=set(); repairs=[]
    for p in sorted(Path(directory).glob('*.json')):
        d=json.loads(p.read_text())
        if d.get('kind')=='malformed_review_revision':
            eid=malformed_revision_repair(events,d,p)
            require(eid not in discarded,'overlapping repair roots')
            discarded.add(eid)
            continue
        heads=d['heads'];slot=tuple(d['slot']);replacement=d['replacement']
        require(d.get('schema')==1 and d.get('actor')=='chatgpt' and isinstance(d.get('note'),str) and d['note'].strip(),'invalid repair metadata')
        require(len(set(heads))==len(heads)>=2 and p.stem==group_id(slot,heads),'invalid repair group identity')
        require(all(h in events and slot in slots(events[h]) for h in heads),'repair heads are not competing siblings')
        require(replacement in events and replacement not in heads and slot in slots(events[replacement]),'repair requires a replacement in the same slot')
        require(not (set(heads)&discarded),'overlapping repair roots')
        require(not (dependencies(events[replacement]) & descendants(events,heads)),'replacement refers to discarded branch')
        discarded.update(heads);repairs.append((d,slot))
    dead=descendants(events,discarded)
    # An already superseded replacement may itself be the root of a later
    # repair. If a repair discards a replacement indirectly, fail closed.
    for d,slot in repairs:
        require(d['replacement'] not in dead or d['replacement'] in discarded,'repair replacement lost through unrelated discarded branch')
    active={i:e for i,e in events.items() if i not in dead}
    by_slot={}
    for i,e in active.items():
        for s in slots(e): by_slot.setdefault(s,[]).append(i)
    conflicts=[];roots=set()
    for slot,heads in by_slot.items():
        if len(heads)>1:
            roots.update(heads)
            conflicts.append(dict(id=group_id(slot,heads),slot=list(slot),heads=sorted(heads)))
    quarantine=descendants(active,roots)
    blocked_targets=set();blocked_changes=set();worker_blocked=False
    for i in quarantine:
        e=active[i]
        if e.get('target_kind') and e.get('target_id'):
            blocked_targets.add((e['target_kind'],e['target_id']))
        if e.get('change_id'): blocked_changes.add(e['change_id'])
        if e['actor']=='dot' and e['type'] in ('change','followup_change'): worker_blocked=True
    return ({i:e for i,e in active.items() if i not in quarantine},conflicts,blocked_targets,blocked_changes,worker_blocked)
