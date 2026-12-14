import json, sqlite3, shutil, subprocess, uuid, datetime, re, sys
from pathlib import Path
sys.path.insert(0,'knowledge')
import review
targets=json.loads(Path('initial_profile_input.json').read_text())
review.rebuild()
db=Path('knowledge/RESEARCH.sqlite')
edited=Path('knowledge/RESEARCH.initial-edit.sqlite')
shutil.copy2(db,edited)
with sqlite3.connect(edited) as c:
    c.row_factory=sqlite3.Row
    all_tasks=[dict(r) for r in c.execute('SELECT * FROM _review_changes')]
    print('CNNA_INIT_REUSE '+json.dumps([{'id':r['id'],'description':r['description'],'status':r['status']} for r in all_tasks if re.search(r'Gibbs|KMS|Toeplitz|averag|harmonic|prefix|channel|P06|P23',r['description'],re.I)],ensure_ascii=False,separators=(',',':')))
    ids={r['id'] for r in all_tasks}
    maxn=max(int(m[1]) for k in ids if (m:=re.fullmatch(r'CL-(\d+)[a-z]?',k)))
    for p,d in targets.items():
        row=c.execute("SELECT * FROM _review_status WHERE target_kind='record' AND target_id=?",(p,)).fetchone()
        assert row and row['revision']==d['old'] and row['release_status']=='awaiting_initial' and row['source_matches']==1,(p,dict(row) if row else None)
        for a in c.execute('SELECT a.* FROM record_anchor_links l JOIN anchors a ON l.anchor_id=a.anchor_id WHERE l.record_id=?',(p,)):
            assert review.sha(Path(a['path']))==a['source_sha256'],(p,a['anchor_id'],'source mismatch')
        if d['text'] is not None:
            c.execute('UPDATE records SET text=?, scope=? WHERE id=?',(d['text'],d['scope'],p))
        if 'task' in d:
            t=d['task']
            maxn+=1
            cid='CL-'+str(maxn)
            assert cid not in ids
            ids.add(cid)
            # New task targets only the missing comparison, not any already reserved native task.
            c.execute('INSERT INTO proof_obligations (id,problem,target,reuse,evidence_and_scope,layer,status,implementation) VALUES (?,?,?,?,?,?,?,?)',(cid,t['problem'],t['target'],t['reuse'],t['evidence'],t['layer'],'COLLECTED_REUSE_CHECK_PENDING','NOT_STARTED'))
            d['links'][cid]=t['target']
        for cid in d['links']:
            assert cid in ids,(p,cid)
    c.commit()
before=set(Path('knowledge/catalogue_events/chatgpt').glob('*.json'))
review.publish_delta(edited,'Source-checked initial review batch P06/P22/P23/P34/P38/P39/P40. Correct scoped wording (P22 nested label set and exclude unverified singular extension; P38 actual conditional branches), retain all research obligations, register specific missing comparison targets for P06 and P23. No productive source change.',['records','proof_obligations'])
delta=list(set(Path('knowledge/catalogue_events/chatgpt').glob('*.json'))-before)
assert len(delta)==1
policy_path=Path('knowledge/paper_scope.json')
policy=json.loads(policy_path.read_text())
events=[]
with sqlite3.connect(db) as c:
    c.row_factory=sqlite3.Row
    for p,d in targets.items():
        row=c.execute("SELECT * FROM _review_status WHERE target_kind='record' AND target_id=?",(p,)).fetchone()
        assert row and row['source_matches']==1 and row['release_status']=='awaiting_initial',(p,dict(row) if row else None)
        policy['profiles'][p]={'revision':row['revision'],'classification':'open_proof_obligation','obligations':d['links'],'note':d['note']}
        eid=uuid.uuid4().hex
        e={'schema':1,'actor':'chatgpt','created_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'id':eid,'type':'review','phase':'initial','target_kind':'record','target_id':p,'revision':row['revision'],'state':'submitted','note':d['note']+' This is an analytical/mixed scoped catalogue submission, not a completed-result paper release.','previous':None,'approval':None,'submission':None}
        path=Path('knowledge/events/chatgpt')/(eid+'.json')
        path.write_text(json.dumps(e,ensure_ascii=False,indent=2)+'\n')
        events.append(path)
policy_path.write_text(json.dumps(policy,ensure_ascii=False,indent=2)+'\n')
review.rebuild()
subprocess.run(['python3','knowledge/review.py','conflicts','--assert-clear'],check=True)
with sqlite3.connect(db) as c:
    c.row_factory=sqlite3.Row
    for p in targets:
        row=c.execute("SELECT * FROM _review_status WHERE target_kind='record' AND target_id=?",(p,)).fetchone()
        assert row['revision']==policy['profiles'][p]['revision'] and row['source_matches']==1 and row['release_status']=='awaiting_review',dict(row)
        print('CNNA_INIT_RESULT '+json.dumps({'id':p,'revision':row['revision'],'release_status':row['release_status']},ensure_ascii=False,separators=(',',':')))
    print('CNNA_INIT_COUNTS '+json.dumps([list(r) for r in c.execute("SELECT release_status,count(*) FROM _review_status GROUP BY release_status")],separators=(',',':')))
for p in delta+events:
    print('CNNA_INIT_FILE '+json.dumps({'path':str(p),'content':p.read_text()},ensure_ascii=False,separators=(',',':')))
print('CNNA_INIT_POLICY '+json.dumps({p:policy['profiles'][p] for p in targets},ensure_ascii=False,separators=(',',':')))
