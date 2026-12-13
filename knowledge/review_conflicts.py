"""Fail-closed, target-local event fork quarantine; published events stay immutable."""
import hashlib
import json
from pathlib import Path


REFS = ('previous','approval','submission','worker_previous')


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


def partition(events, directory):
    # Repair files must specify competing siblings AND a fresh replacement in
    # the same slot. The ordinary replay validates the replacement's authority
    # and state transition. No published history is rewritten.
    discarded=set(); repairs=[]
    for p in sorted(Path(directory).glob('*.json')):
        d=json.loads(p.read_text());heads=d['heads'];slot=tuple(d['slot']);replacement=d['replacement']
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
