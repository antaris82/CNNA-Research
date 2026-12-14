import json, sqlite3, shutil, subprocess, uuid, datetime
from pathlib import Path
import sys
sys.path.insert(0,'knowledge')
import review
targets=json.loads(Path('paper_reassessment_input.json').read_text())
def run(*a): subprocess.run(a,check=True)
run('python3','knowledge/review.py','rebuild')
db=Path('knowledge/RESEARCH.sqlite')
edited=Path('knowledge/RESEARCH.paper-edit.sqlite')
shutil.copy2(db,edited)
with sqlite3.connect(edited) as c:
    c.row_factory=sqlite3.Row
    for p,d in targets.items():
        row=c.execute("SELECT * FROM _review_status WHERE target_kind='record' AND target_id=?",(p,)).fetchone()
        assert row and row['revision']==d['old'] and row['release_status']=='awaiting_paper_reassessment' and row['source_matches']==1, (p,dict(row) if row else None)
        assert c.execute("SELECT status FROM _review_changes WHERE id=?",(d['cl'],)).fetchone()[0]=='closed'
        if d['text'] is not None:
            c.execute('UPDATE records SET text=?, scope=? WHERE id=?',(d['text'],d['scope'],p))
        else:
            c.execute('UPDATE records SET scope=? WHERE id=?',(d['scope'],p))
        for name in d['anchors']:
            fq='LocalStar.Rootless.'+name
            a=c.execute('SELECT * FROM anchors WHERE anchor_id=?',(fq,)).fetchone()
            assert a and a['layer']=='native' and a['type_hash'] and a['value_hash'], (p,fq)
            assert review.sha(Path(a['path']))==a['source_sha256'], (p,fq,'source mismatch')
            if not c.execute('SELECT 1 FROM record_anchor_links WHERE record_id=? AND anchor_id=?',(p,fq)).fetchone():
                c.execute('INSERT INTO record_anchor_links VALUES (?,?,?,?,?)',(p,fq,'curated_anchor',fq,a['path']+':'+str(a['line'])))
        assert c.execute("SELECT count(*) FROM record_anchor_links l JOIN anchors a ON l.anchor_id=a.anchor_id WHERE l.record_id=? AND a.layer!='native'",(p,)).fetchone()[0]==0
    c.commit()
before=set(Path('knowledge/catalogue_events/chatgpt').glob('*.json'))
review.publish_delta(edited,'Reassess five closed proof obligations: bind exact new native endpoints and claims; P97 classical CL85 bridge remains explicitly outside native scope. Existing approvals preserved as immutable history; require new exact-revision two-pass review.',['records','record_anchor_links'])
delta=list(set(Path('knowledge/catalogue_events/chatgpt').glob('*.json'))-before)
assert len(delta)==1
policy_path=Path('knowledge/paper_scope.json')
policy=json.loads(policy_path.read_text())
events=[]
with sqlite3.connect(db) as c:
    c.row_factory=sqlite3.Row
    for p,d in targets.items():
        row=c.execute("SELECT * FROM _review_status WHERE target_kind='record' AND target_id=?",(p,)).fetchone()
        assert row and row['revision']!=d['old'] and row['source_matches']==1, (p,dict(row) if row else None)
        # Rebuild has computed the actual source-bound revision; paper assessment enforces closure.
        policy['profiles'][p]={'revision':row['revision'],'classification':'native_complete','obligations':{},'note':d['note']}
        eid=uuid.uuid4().hex
        e={'schema':1,'actor':'chatgpt','created_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'id':eid,'type':'review','phase':'initial','target_kind':'record','target_id':p,'revision':row['revision'],'state':'submitted','note':d['note']+' Source-bound integrated endpoints and previous exact reviewed native claims checked; no new Lean run. New revision requires Claude approval and independent final countercheck.','previous':None,'approval':None,'submission':None}
        path=Path('knowledge/events/chatgpt')/(eid+'.json')
        path.write_text(json.dumps(e,ensure_ascii=False,indent=2)+'\n')
        events.append(path)
policy_path.write_text(json.dumps(policy,ensure_ascii=False,indent=2)+'\n')
review.rebuild()
run('python3','knowledge/review.py','conflicts','--assert-clear')
with sqlite3.connect(db) as c:
    c.row_factory=sqlite3.Row
    for p in targets:
        row=c.execute("SELECT * FROM _review_status WHERE target_kind='record' AND target_id=?",(p,)).fetchone()
        assert row['revision']==policy['profiles'][p]['revision'] and row['source_matches']==1 and row['release_status']=='awaiting_review',dict(row)
        print('CNNA_PREP_RESULT '+json.dumps({'id':p,'revision':row['revision'],'release_status':row['release_status']},ensure_ascii=False,separators=(',',':')))
    print('CNNA_PREP_COUNTS '+json.dumps([list(r) for r in c.execute("SELECT release_status,count(*) FROM _review_status GROUP BY release_status")],separators=(',',':')))
for p in delta+events:
    print('CNNA_PREP_FILE '+json.dumps({'path':str(p),'content':p.read_text()},ensure_ascii=False,separators=(',',':')))
print('CNNA_PREP_POLICY '+json.dumps({p:policy['profiles'][p] for p in targets},ensure_ascii=False,separators=(',',':')))
