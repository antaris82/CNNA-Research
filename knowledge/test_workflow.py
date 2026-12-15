"""Synthetic workflow regression tests; never write to repository event paths."""
import gzip
import json
from pathlib import Path
import sqlite3
import tempfile
import unittest
import review
import review_conflicts as forks
import review_identity as identity


class WorkflowTests(unittest.TestCase):
    def test_chatgpt_queue_claude_candidate_ready(self):
        import chatgpt_queue
        with sqlite3.connect(':memory:') as c:
            c.execute('CREATE TABLE _review_changes(id,status,author)')
            c.executemany('INSERT INTO _review_changes VALUES (?,?,?)',[
                ('CL-1','candidate_ready','dot'),
                ('CL-2','candidate_ready','claude'),
                ('CL-3','candidate_verified','dot'),
                ('CL-4','resolved_pending_review','dot'),
                ('CL-5','integration_blocked','dot'),
                ('CL-6','closed','claude')])
            self.assertEqual([r[0] for r in chatgpt_queue.select_changes(c)],
                             ['CL-2','CL-3','CL-4','CL-5'])

    def test_exact_malformed_revision_repair(self):
        with tempfile.TemporaryDirectory() as td:
            p=Path(td)
            rev='ab'*32
            approval=dict(id='1'*32,type='review',actor='claude',phase='review',
                          state='approved',target_kind='record',target_id='P116',
                          revision=rev,previous=None)
            bad=dict(id='2'*32,schema=1,type='review',actor='chatgpt',phase='countercheck',
                     state='confirmed',target_kind='record',target_id='P116',
                     revision=rev[:-1],previous=None,approval=approval['id'],
                     submission=None,note='Synthetic invalid revision')
            good=dict(bad,id='3'*32,revision=rev,note='Synthetic corrected revision')
            events={e['id']:e for e in (approval,bad,good)}
            d=dict(schema=1,kind='malformed_review_revision',actor='chatgpt',
                   event=bad,replacement=good['id'],note='Synthetic exact repair')
            path=p/('malformed-'+bad['id']+'.json')
            path.write_text(json.dumps(d))
            active,conflicts,_,_,_=forks.partition(events,p)
            self.assertEqual(set(active),{approval['id'],good['id']})
            self.assertEqual(conflicts,[])
            self.assertIn(bad['id'],events)
            for wrong in (dict(d,event=dict(bad,note='changed')),
                          dict(d,replacement=approval['id']),
                          dict(d,event=dict(bad,revision=rev))):
                path.write_text(json.dumps(wrong))
                with self.assertRaises(ValueError):forks.partition(events,p)
            path.write_text(json.dumps(d))
            dependent=dict(good,id='4'*32,previous=bad['id'])
            with self.assertRaisesRegex(ValueError,'dependent events'):
                forks.partition(dict(events,**{dependent['id']:dependent}),p)

    def test_scoped_graph(self):
        with tempfile.TemporaryDirectory() as td:
            p=Path(td)/'env.gz'
            header='record\tname\tkind\tmodule\tinternal\tlevelParams\ttypeHash\tvalueHash\ttypeDeps\tvalueDeps\tallTypeDeps\tallValueDeps\n'
            def row(n,deps,value='3'):
                return '\t'.join(['C',n,'def','M','false','[]','2',value,deps,'',deps,''])+'\n'
            def write(rows):
                with gzip.open(p,'wt') as f:f.write(header+''.join(rows))
                return identity.KernelClosure(p)
            rs=[row('A','B'),row('B','C'),row('C','B Core.x')]
            x=write(rs);y=write(list(reversed(rs))+[row('D','A')]);self.assertEqual(x.digest('A'),y.digest('A'))
            z=write([rs[0],rs[1],row('C','B Core.x','4')]);self.assertNotEqual(x.digest('A'),z.digest('A'))

    def test_fork_quarantine_and_repair(self):
        with tempfile.TemporaryDirectory() as td:
            old=review.CONFLICT_REPAIRS;review.CONFLICT_REPAIRS=Path(td)
            try:
                revision='a'*64
                def decision(i,key,phase,state,actor,**kw):
                    return dict(id=i,type='review',actor=actor,phase=phase,target_kind='record',target_id=key,revision=revision,state=state,note='Synthetic only',previous=None,**kw)
                a=decision('1'*32,'P1','review','approved','claude');b=decision('2'*32,'P1','review','changes_requested','claude');c=decision('3'*32,'P2','review','approved','claude');d=decision('4'*32,'P2','countercheck','confirmed','chatgpt',approval=c['id']);e=decision('5'*32,'P1','countercheck','confirmed','chatgpt',approval=a['id']);events={x['id']:x for x in (a,b,c,d,e)}
                def replay():
                    db=sqlite3.connect(':memory:');db.row_factory=sqlite3.Row
                    db.executescript('CREATE TABLE workflow_legacy_changes(id,initial_status,description);CREATE TABLE proof_obligations(id,problem,target);CREATE TABLE workflow_initial_revisions(target_kind,target_id,revision);CREATE TABLE dot_module_coverage(module);CREATE TABLE records(id,kind);')
                    db.executemany('INSERT INTO records VALUES (?,?)',[('P1','problem_profile'),('P2','problem_profile')])
                    db.executemany('INSERT INTO workflow_initial_revisions VALUES (?,?,?)',[('record','P1',revision),('record','P2',revision)])
                    review.replay(db,{('record',k):(revision,True,'unsubmitted') for k in ('P1','P2')},events)
                    statuses=dict(db.execute('SELECT target_id,release_status FROM _review_status'));count=db.execute('SELECT count(*) FROM _review_conflicts').fetchone()[0];history=db.execute('SELECT count(*) FROM _review_events').fetchone()[0];db.close();return statuses,count,history
                self.assertEqual(replay(),({'P1':'conflict','P2':'awaiting_paper_classification'},1,5))
                _,groups,_,_,_=forks.partition(events,review.CONFLICT_REPAIRS);g=groups[0]
                f=decision('6'*32,'P1','review','partial','claude');events[f['id']]=f
                (review.CONFLICT_REPAIRS/(g['id']+'.json')).write_text(json.dumps(dict(schema=1,actor='chatgpt',slot=g['slot'],heads=g['heads'],replacement=f['id'],note='Synthetic reconciliation')))
                self.assertEqual(replay(),({'P1':'awaiting_review','P2':'awaiting_paper_classification'},0,6))
            finally:review.CONFLICT_REPAIRS=old

    def test_unlimited_pending_candidates_serial_claim(self):
        # Exercise the actual CLI with more than three pending candidates.
        # Only the single active reservation remains a hard worker limit.
        from unittest.mock import patch
        from contextlib import redirect_stdout
        import io
        import sys
        with tempfile.TemporaryDirectory() as td:
            db=Path(td)/'queue.sqlite'
            meta=Path(td)/'BASELINE.json';meta.write_text('{}')
            with sqlite3.connect(db) as c:
                c.executescript("""
                    CREATE TABLE _review_changes(id,status,assignee,parent_id,latest,claim_id);
                    CREATE TABLE proof_obligations(id,layer,target,reuse,evidence_and_scope);
                    CREATE TABLE _review_conflict_state(dot_worker_blocked);
                    INSERT INTO _review_conflict_state VALUES (0);
                    CREATE TABLE _review_status(source_matches);
                    INSERT INTO _review_status VALUES (1);
                    """)
                for i,state in enumerate(('candidate_ready','candidate_verified','candidate_accepted','candidate_ready','candidate_accepted')):
                    c.execute('INSERT INTO _review_changes VALUES (?,?,NULL,NULL,NULL,NULL)',('CL-'+str(i+1),state))
                c.execute("INSERT INTO _review_changes VALUES ('CL-6','open',NULL,NULL,NULL,NULL)")
                c.execute("INSERT INTO proof_obligations VALUES ('CL-6','NATIVE','Test','Test','Test')")
            with patch.multiple(review,DB=db,META=meta,rebuild=lambda:None), patch.object(review.subprocess,'check_output',return_value='a'*40), patch.object(review,'emit') as emit:
                buf=io.StringIO()
                with patch.object(sys,'argv',['review.py','dot-queue']), redirect_stdout(buf):
                    review.main()
                self.assertEqual([r['id'] for r in json.loads(buf.getvalue())],['CL-6'])
                with patch.object(sys,'argv',['review.py','change','dot','CL-6','in_progress','--note','Synthetic reservation']):
                    review.main()
                e=emit.call_args.args[0]
                self.assertEqual(e['state'],'in_progress')
                self.assertEqual(e['claim_baseline'],review.sha(meta))
                e['id']='b'*32
                changes={'CL-6':review.tasks.init_change(dict(id='CL-6',status='open',note='Synthetic'))}
                changes.update({str(i):review.tasks.init_change(dict(id=str(i),status='candidate_ready',note='Synthetic')) for i in range(10)})
                self.assertTrue(review.tasks.transition(Path(td),changes,changes['CL-6'],e))
                other=review.tasks.init_change(dict(id='CL-7',status='open',note='Synthetic'));changes['CL-7']=other
                with self.assertRaisesRegex(ValueError,'already has an active claim'):
                    review.tasks.transition(Path(td),changes,other,dict(e,id='c'*32,change_id='CL-7'))
                # An unbound source and a worker fork still block new work.
                with sqlite3.connect(db) as c:
                    c.execute('UPDATE _review_status SET source_matches=0')
                    c.execute('UPDATE _review_conflict_state SET dot_worker_blocked=1')
                with patch.object(sys,'argv',['review.py','change','dot','CL-6','in_progress','--note','Synthetic reservation']):
                    with self.assertRaisesRegex(ValueError,'source baseline mismatch'):review.main()
                with patch.object(sys,'argv',['review.py','dot-queue']):
                    with self.assertRaisesRegex(ValueError,'Dot worker conflict'):review.main()

    def test_role_guards(self):
        with tempfile.TemporaryDirectory() as td:
            old=review.CONFLICT_REPAIRS;review.CONFLICT_REPAIRS=Path(td)
            try:
                c=sqlite3.connect(':memory:');c.row_factory=sqlite3.Row
                c.executescript('CREATE TABLE workflow_legacy_changes(id,initial_status,description);CREATE TABLE proof_obligations(id,problem,target);CREATE TABLE workflow_initial_revisions(target_kind,target_id,revision);CREATE TABLE dot_module_coverage(module);CREATE TABLE records(id,kind);')
                c.execute("INSERT INTO workflow_legacy_changes VALUES ('CL-1','open','synthetic')")
                e=dict(id='a'*32,type='change',actor='dot',state='in_progress',change_id='CL-1',note='Synthetic claim',previous=None,worker_previous=None,base_commit='a'*40,claim_baseline='a'*64)
                f=dict(id='b'*32,type='change',actor='claude',state='closed',change_id='CL-1',note='Synthetic forbidden close',previous=e['id'],resolution_revision='a'*64)
                with self.assertRaises(ValueError):review.replay(c,{},dict([(e['id'],e),(f['id'],f)]))
                c.close()
            finally:review.CONFLICT_REPAIRS=old

    def test_followup_scope_extension_replay(self):
        # The original creation event remains immutable; an addition shares
        # the ordinary change predecessor, and cannot change state/claim/scope
        # of an already claimed or sealed task.
        from unittest.mock import patch
        with tempfile.TemporaryDirectory() as td, patch.object(review,'CONFLICT_REPAIRS',Path(td)):
            parent=dict(id='a'*32,type='change',actor='claude',state='in_progress',
                        change_id='CL-1',note='Parent claim',previous=None,
                        base_commit='a'*40,claim_baseline='a'*64)
            child=dict(id='b'*32,type='followup_change',actor='claude',state='open',
                       change_id='CL-1',note='Original comparison obligation',
                       previous=parent['id'],claim_id=parent['id'],blocking=False)
            cid='CR-claude-'+child['id']
            add=dict(id='c'*32,type='change',actor='chatgpt',state='open',
                     change_id=cid,note='Additional weak limit',previous=child['id'],
                     scope_extension_reason='Owner requests additional scope')
            def replay(*events):
                with sqlite3.connect(':memory:') as db:
                    db.row_factory=sqlite3.Row
                    db.executescript('CREATE TABLE workflow_legacy_changes(id,initial_status,description);CREATE TABLE proof_obligations(id,problem,target);CREATE TABLE workflow_initial_revisions(target_kind,target_id,revision);CREATE TABLE dot_module_coverage(module);CREATE TABLE records(id,kind);')
                    db.execute("INSERT INTO workflow_legacy_changes VALUES ('CL-1','open','Parent')")
                    review.replay(db,{},{e['id']:e for e in (parent,child)+events})
                    row=dict(db.execute('SELECT * FROM _review_changes WHERE id=?',(cid,)).fetchone())
                    original=json.loads(db.execute('SELECT payload FROM _review_events WHERE id=?',(child['id'],)).fetchone()[0])
                    conflicts=db.execute('SELECT count(*) FROM _review_conflicts').fetchone()[0]
                    return row,original,conflicts
            row,original,conflicts=replay(add)
            self.assertEqual(original,child)
            self.assertEqual(conflicts,0)
            self.assertEqual((row['status'],row['latest'],row['parent_id'],row['blocking']),
                             ('open',add['id'],'CL-1',0))
            self.assertIsNone(row['claim_id'])
            self.assertTrue(row['description'].startswith(child['note']))
            self.assertIn(add['note'],row['description'])
            add2=dict(add,id='d'*32,actor='claude',previous=add['id'],note='Additional energy measure')
            row,_,_=replay(add,add2)
            self.assertIn(add['note'],row['description'])
            self.assertTrue(row['description'].endswith(add2['note']))
            claim=dict(id='e'*32,type='change',actor='dot',state='in_progress',
                       change_id=cid,note='Claim',previous=add2['id'],
                       worker_previous=None,base_commit='a'*40,claim_baseline='a'*64)
            row,_,_=replay(add,add2,claim)
            self.assertEqual(row['status'],'in_progress')
            self.assertIn(add2['note'],row['description'])
            with self.assertRaisesRegex(ValueError,'never-claimed'):
                replay(add,add2,claim,dict(add,id='f'*32,previous=claim['id']))
            for bad in (dict(add,state='closed'),dict(add,actor='dot'),
                        dict(add,resolution_revision='a'*64),
                        dict(add,scope_extension_reason=''),dict(add,note=''),
                        dict(add,change_id='CL-1',previous=child['id'])):
                with self.assertRaises(ValueError):replay(bad)
            # Concurrent claim and extension are competing siblings, never
            # silently rebased. The original follow-up still exists.
            concurrent=dict(claim,previous=child['id'])
            row,original,conflicts=replay(add,concurrent)
            self.assertEqual((row['status'],conflicts),('conflict',1))
            self.assertEqual(original,child)

    def test_followup_scope_extension_cli(self):
        from unittest.mock import patch
        import sys
        with tempfile.TemporaryDirectory() as td:
            db=Path(td)/'queue.sqlite'
            cid='CR-claude-'+'a'*32
            with sqlite3.connect(db) as c:
                c.execute('CREATE TABLE _review_changes(id,status,parent_id,latest,description,note)')
                c.execute('INSERT INTO _review_changes VALUES (?,?,?,?,?,?)',
                          (cid,'open','CL-1','a'*32,'Original','Original'))
            with patch.multiple(review,DB=db,rebuild=lambda:None), patch.object(review,'emit') as emit:
                with patch.object(sys,'argv',['review.py','extend-followup','chatgpt',cid,
                                              '--note','Extra target','--reason','Owner request']):
                    review.main()
                self.assertEqual(emit.call_args.args[0],
                    dict(type='change',actor='chatgpt',change_id=cid,state='open',
                         note='Extra target',previous='a'*32,scope_extension_reason='Owner request'))

    def test_erratum_append_only(self):
        # Owner decision 2026-12-14: a published note is corrected by an append-only erratum of
        # the original actor; the original event stays unchanged and visible.
        with tempfile.TemporaryDirectory() as td:
            old=review.CONFLICT_REPAIRS;review.CONFLICT_REPAIRS=Path(td)
            try:
                claim=dict(id='a'*32,type='change',actor='dot',state='in_progress',change_id='CL-1',note='Synthetic awkward note',previous=None,worker_previous=None,base_commit='a'*40,claim_baseline='a'*64)
                def erratum(i,actor='dot',previous=None,target=claim['id'],**kw):
                    return dict(id=i,type='erratum',actor=actor,state='recorded',target_event=target,previous=previous,note='Synthetic corrected note '+i[0],reason='Synthetic reason',**kw)
                def replay(*es):
                    db=sqlite3.connect(':memory:');db.row_factory=sqlite3.Row
                    db.executescript('CREATE TABLE workflow_legacy_changes(id,initial_status,description);CREATE TABLE proof_obligations(id,problem,target);CREATE TABLE workflow_initial_revisions(target_kind,target_id,revision);CREATE TABLE dot_module_coverage(module);CREATE TABLE records(id,kind);')
                    db.execute("INSERT INTO workflow_legacy_changes VALUES ('CL-1','open','synthetic')")
                    events={x['id']:x for x in (claim,)+es}
                    review.replay(db,{},events)
                    note=db.execute("SELECT note FROM _review_changes WHERE id='CL-1'").fetchone()[0]
                    notes=[tuple(r) for r in db.execute('SELECT event_id,original_note,corrected_by,corrections FROM _review_event_notes')]
                    payload=json.loads(db.execute('SELECT payload FROM _review_events WHERE id=?',(claim['id'],)).fetchone()[0])
                    conflicts=db.execute('SELECT count(*) FROM _review_conflicts').fetchone()[0]
                    db.close();return note,notes,payload,conflicts
                first=erratum('b'*32)
                note,notes,payload,conflicts=replay(first)
                self.assertTrue(note.startswith('[corrected by erratum '+first['id']) and note.endswith('Synthetic corrected note b'))
                self.assertEqual(notes,[(claim['id'],'Synthetic awkward note',first['id'],1)])
                self.assertEqual(payload['note'],'Synthetic awkward note')
                self.assertEqual(conflicts,0)
                second=erratum('c'*32,previous=first['id'])
                note,notes,_,_=replay(first,second)
                self.assertTrue(note.endswith('Synthetic corrected note c'));self.assertEqual(notes[0][2:],(second['id'],2))
                # Parallel errata on one event are a quarantined fork; nothing is corrected.
                note,notes,_,conflicts=replay(first,erratum('d'*32))
                self.assertEqual((note,notes,conflicts),('Synthetic awkward note',[],1))
                # Foreign actor, decision fields, and errata on errata are rejected.
                for bad in (erratum('e'*32,actor='claude'),erratum('e'*32,state_change='closed'),erratum('e'*32,target=first['id'])):
                    extra=(first,) if bad['target_event']==first['id'] else ()
                    with self.assertRaises(ValueError):replay(*extra,bad)
                bad=erratum('e'*32);bad['state']='closed'
                with self.assertRaises(ValueError):replay(bad)
            finally:review.CONFLICT_REPAIRS=old

    def test_erratum_repair_cli_and_projection(self):
        # Exercise the actual repair command and read-only note projection, not
        # only direct construction of a valid repair descriptor.
        from unittest.mock import patch
        from contextlib import redirect_stdout
        import io
        import review_notes
        with tempfile.TemporaryDirectory() as td:
            root=Path(td); events=root/'events'; repairs=root/'repairs'; db=root/'db.sqlite'
            rev='a'*64
            target=dict(schema=1,id='a'*32,type='open_change',actor='claude',state='open',
                        target_kind='record',target_id='P30',revision=rev,note='Original note')
            def correction(i,actor='claude',**kw):
                e=dict(schema=1,id=i,type='erratum',actor=actor,state='recorded',
                       target_event=target['id'],previous=None,note='Corrected note',reason='Reason')
                e.update(kw);return e
            first=correction('b'*32);second=correction('c'*32)
            def put(e):
                p=events/e['actor']/(e['id']+'.json');p.parent.mkdir(parents=True,exist_ok=True)
                p.write_text(json.dumps(e));return p
            original=put(target);original_bytes=original.read_bytes()
            put(first);put(second)
            def rebuild():
                if db.exists():db.unlink()
                with sqlite3.connect(db) as c:
                    c.row_factory=sqlite3.Row
                    c.executescript('CREATE TABLE workflow_legacy_changes(id,initial_status,description);CREATE TABLE proof_obligations(id,problem,target);CREATE TABLE workflow_initial_revisions(target_kind,target_id,revision);CREATE TABLE dot_module_coverage(module);CREATE TABLE records(id,kind);')
                    c.execute("INSERT INTO records VALUES ('P30','problem_profile')")
                    review.replay(c,{},review.read_events())
            with patch.multiple(review,ROOT=root,DB=db,EVENTS=events,CONFLICT_REPAIRS=repairs,rebuild=rebuild):
                rebuild()
                _,groups,_,_,_=forks.partition(review.read_events(),repairs)
                self.assertEqual(len(groups),1);group=groups[0]
                replacement=root/'replacement.json'
                for bad in (correction('d'*32,actor='chatgpt'),correction('d'*32,state='closed'),
                            correction('d'*32,resolution_revision=rev),correction('d'*32,reason='')):
                    replacement.write_text(json.dumps(bad))
                    with self.assertRaises(ValueError):
                        review.repair_conflict(group['id'],replacement,'Repair note fork')
                    self.assertFalse((repairs/(group['id']+'.json')).exists())
                good=correction('d'*32);replacement.write_text(json.dumps(good))
                with redirect_stdout(io.StringIO()):
                    review.repair_conflict(group['id'],replacement,'Repair note fork')
                with sqlite3.connect(db) as c:
                    c.row_factory=sqlite3.Row
                    self.assertEqual(c.execute('SELECT count(*) FROM _review_conflicts').fetchone()[0],0)
                    cid='CR-claude-'+target['id']
                    row=c.execute('SELECT status,latest,resolution_revision FROM _review_changes WHERE id=?',(cid,)).fetchone()
                    self.assertEqual(tuple(row),('open',target['id'],None))
                    notes=review_notes.for_target(c,'record','P30')
                    self.assertEqual(len(notes),1)
                    self.assertEqual((notes[0]['original_note'],notes[0]['corrected_note'],notes[0]['corrected_by']),('Original note','Corrected note',good['id']))
                    self.assertIn(good['id'],notes[0]['marker'])
                    self.assertEqual(review_notes.for_change(review_notes.all_notes(c),cid),notes)
                    self.assertEqual(review_notes.for_target(c,'record','P31'),[])
                    self.assertEqual(c.execute('SELECT count(*) FROM _review_events').fetchone()[0],4)
                self.assertEqual(original.read_bytes(),original_bytes)
                self.assertTrue((events/'claude'/(first['id']+'.json')).exists())
                self.assertTrue((events/'claude'/(second['id']+'.json')).exists())

    def test_event_id_invariant(self):
        # Published event ids are 32 lowercase hex digits; only the six historical 33-hex ChatGPT
        # events are accepted, bound to actor and exact file bytes, and still usable as references.
        import shutil
        with tempfile.TemporaryDirectory() as td:
            old=review.EVENTS;review.EVENTS=Path(td)
            try:
                def write(actor,eid,**kw):
                    d=Path(td)/actor;d.mkdir(exist_ok=True)
                    e=dict(schema=1,id=eid,actor=actor,type='change',state='open',change_id='CL-1',note='Synthetic',**{'previous':None,**kw})
                    f=d/(eid+'.json');f.write_text(json.dumps(e));return f
                def clear():
                    for d in Path(td).iterdir(): shutil.rmtree(d)
                write('claude','a'*32);self.assertIn('a'*32,review.read_events());clear()
                for bad in ('a'*31,'a'*33,'A'*32,'g'+'a'*31,'a'*31+'-'):
                    write('claude',bad)
                    with self.assertRaises(ValueError):review.read_events()
                    clear()
                legacy='a754c7f53804cfda6d5f735ef95a12201'
                src=review.KB/'events'/'chatgpt'/(legacy+'.json')
                (Path(td)/'chatgpt').mkdir();shutil.copy(src,Path(td)/'chatgpt'/src.name)
                write('claude','b'*32,previous=legacy)
                events=review.read_events();self.assertEqual(events['b'*32]['previous'],legacy)
                self.assertIn(legacy,forks.dependencies(events['b'*32]))
                f=Path(td)/'chatgpt'/src.name;f.write_text(f.read_text()+' ')
                with self.assertRaises(ValueError):review.read_events()
                clear()
                write('chatgpt','a754c7f53804cfda6d5f735ef95a12106')
                with self.assertRaises(ValueError):review.read_events()
                clear()
                self.assertEqual(len(review.LEGACY_EVENT_IDS),6)
                self.assertTrue(all(len(k)==33 and v[0]=='chatgpt' for k,v in review.LEGACY_EVENT_IDS.items()))
            finally:review.EVENTS=old

    def test_additive_integration_overlay(self):
        with tempfile.TemporaryDirectory() as td:
            header='record\tname\tkind\tmodule\tinternal\tlevelParams\ttypeHash\tvalueHash\ttypeDeps\tvalueDeps\tallTypeDeps\tallValueDeps\n'
            def row(n,deps,value='3'):
                return '\t'.join(['C',n,'theorem','M','false','[]','2',value,deps,'',deps,''])+'\n'
            base=Path(td)/'env.gz'
            with gzip.open(base,'wt') as f:f.write(header+row('A','B')+row('B',''))
            add=Path(td)/'environment_added.tsv';add.write_text(header+row('N','A'))
            g0=identity.KernelClosure(base);g=identity.KernelClosure(base,[add])
            self.assertEqual(g0.digest('A'),g.digest('A'));self.assertIn('N',g.added)
            bad=Path(td)/'bad.tsv';bad.write_text(header+row('A','B','9'))
            with self.assertRaises(ValueError):identity.KernelClosure(base,[bad])

    def test_catalogue_actor_scope(self):
        with tempfile.TemporaryDirectory() as td:
            old=review.CATALOGUE_ROOT;review.CATALOGUE_ROOT=Path(td)
            try:
                base=json.loads(review.META.read_text())['catalogue_gzip_sha256']
                d=Path(td)/'claude';d.mkdir()
                e=dict(schema=1,id='c'*32,actor='claude',previous=None,base_sha256=base,note='Synthetic',tables={'records':{'columns':[],'delete':[],'insert':[]}})
                (d/(e['id']+'.json')).write_text(json.dumps(e))
                with self.assertRaises(ValueError):review.catalogue_events()
                e['tables']={'anchors':{'columns':[],'delete':[],'insert':[]}};(d/(e['id']+'.json')).write_text(json.dumps(e))
                self.assertEqual([x['id'] for x in review.catalogue_events()],[e['id']])
                (Path(td)/'dot').mkdir();x=dict(e,id='d'*32,actor='dot',previous=e['id']);(Path(td)/'dot'/(x['id']+'.json')).write_text(json.dumps(x))
                with self.assertRaises(ValueError):review.catalogue_events()
            finally:review.CATALOGUE_ROOT=old

    def test_publish_delta_actor_scope(self):
        # Exercise the actual publisher, not only the catalogue-event reader.
        import shutil
        from unittest.mock import patch
        with tempfile.TemporaryDirectory() as td:
            root=Path(td);kb=root/'knowledge';kb.mkdir()
            cat=kb/'catalogue_events';cat.mkdir()
            meta=kb/'BASELINE.json';base='a'*64
            meta.write_text(json.dumps({'catalogue_gzip_sha256':base}))
            snapshot=kb/'snapshot.sqlite'
            with sqlite3.connect(snapshot) as c:
                c.executescript('CREATE TABLE records(id TEXT PRIMARY KEY, text TEXT);CREATE TABLE anchors(anchor_id TEXT);CREATE TABLE module_queue(module TEXT);CREATE TABLE proof_obligations(id TEXT);CREATE TABLE record_anchor_links(record_id,anchor_id);')
                c.execute("INSERT INTO records VALUES ('P1','old')")
            edited=kb/'edited.sqlite';shutil.copyfile(snapshot,edited)
            with sqlite3.connect(edited) as c:
                c.execute('CREATE TABLE _review_catalogue_head(base_sha256,head)')
                c.execute('INSERT INTO _review_catalogue_head VALUES (?,?)',(base,''))
                c.execute("UPDATE records SET text='new' WHERE id='P1'")
            with patch.multiple(review,ROOT=root,KB=kb,META=meta,CATALOGUE_ROOT=cat,unpack=lambda p:shutil.copyfile(snapshot,p),rebuild=lambda:None):
                with self.assertRaises(ValueError):
                    review.publish_delta(edited,'Synthetic forbidden record change',['records'],'claude')
                self.assertEqual(list(cat.glob('*/*.json')),[])
                review.publish_delta(edited,'Synthetic permitted record change',['records'],'chatgpt')
                self.assertEqual(len(review.catalogue_events()),1)
                with sqlite3.connect(snapshot) as c:
                    review.apply_catalogue(c)
                    self.assertEqual(c.execute("SELECT text FROM records WHERE id='P1'").fetchone()[0],'new')

    def test_inventory_archive_status_separation(self):
        with tempfile.TemporaryDirectory() as td:
            old=review.CONFLICT_REPAIRS;review.CONFLICT_REPAIRS=Path(td)
            try:
                c=sqlite3.connect(':memory:');c.row_factory=sqlite3.Row
                c.executescript('CREATE TABLE workflow_legacy_changes(id,initial_status,description);CREATE TABLE proof_obligations(id,problem,target);CREATE TABLE workflow_initial_revisions(target_kind,target_id,revision);CREATE TABLE dot_module_coverage(module);CREATE TABLE records(id,kind,status);')
                c.executemany('INSERT INTO records VALUES (?,?,?)',[('P1','problem_profile','CLAUDE_PENDING'),('E1','dot_review_group','CLAUDE_PENDING'),('E2','audit_group','historical')])
                revision='a'*64
                ent={('record','P1'):(revision,True,'unsubmitted'),('record','E1'):(revision,True,'unsubmitted'),('record','E2'):(revision,False,'unsubmitted'),('module','M'):(revision,True,'legacy_inventory'),('anchor','A'):(revision,True,'legacy_reference')}
                review.replay(c,ent,{})
                self.assertEqual(dict(c.execute('SELECT target_id,release_status FROM _review_status')),{'P1':'awaiting_initial','E1':'archived','E2':'source_mismatch','M':'inventory_only','A':'inventory_only'})
                self.assertEqual(tuple(c.execute("SELECT historical_status,current_release_status FROM _review_catalogue_records WHERE id='E1'").fetchone()),('CLAUDE_PENDING','archived'))
                c.close()
            finally:review.CONFLICT_REPAIRS=old

    def test_integration_blocked_roundtrip(self):
        import hashlib
        with tempfile.TemporaryDirectory() as td:
            root=Path(td);oldroot,oldrep=review.ROOT,review.CONFLICT_REPAIRS;review.ROOT=root;review.CONFLICT_REPAIRS=root/'repairs'
            try:
                claim='e'*32;cand=root/'candidates'/'CL-1'/claim;cand.mkdir(parents=True)
                report=''.join(f'## {h}\nSynthetic evidence.\n\n' for h in review.tasks.REPORT_HEADINGS)
                files={'REPORT.md':report,'X.lean':'theorem x : True := trivial\n','build.log':'ok\n','axioms.log':'ok\n'}
                for n,t in files.items():(cand/n).write_text(t)
                h=lambda b:hashlib.sha256(b).hexdigest()
                m=dict(schema=1,change_id='CL-1',claim_id=claim,base_commit='a'*40,baseline_sha256='a'*64,build_status='isolated_pass',files={n:h(t.encode()) for n,t in files.items()})
                (cand/'MANIFEST.json').write_text(json.dumps(m));md=h((cand/'MANIFEST.json').read_bytes())
                ev=root/'knowledge'/'integrations';ev.mkdir(parents=True);(ev/'log.txt').write_text('pass\n')
                rc=dict(schema=1,change_id='CL-1',candidate_sha256=md,source_commit='b'*40,catalogue_records=['P1'],documentation='Synthetic',build_status='integrated_host_pass',evidence={'knowledge/integrations/log.txt':h(b'pass\n')})
                rp=ev/(claim+'.json');rp.write_text(json.dumps(rc));rd=h(rp.read_bytes())
                def ch(i,actor,state,prev,**kw):return dict(id=i*32,type='change',actor=actor,state=state,change_id='CL-1',note='Synthetic',previous=prev,**kw)
                a=ch('e','dot','in_progress',None,worker_previous=None,base_commit='a'*40,claim_baseline='a'*64)
                b=ch('1','dot','candidate_ready',a['id'],worker_previous=a['id'],claim_id=claim,candidate_dir=f'candidates/CL-1/{claim}',resolution_revision=md)
                c=ch('2','claude','candidate_verified',b['id'],resolution_revision=md)
                d=ch('3','chatgpt','candidate_accepted',c['id'],resolution_revision=md)
                r=ch('4','claude','resolved_pending_review',d['id'],integration_receipt=f'knowledge/integrations/{claim}.json',resolution_revision=rd)
                def replay(*extra):
                    db=sqlite3.connect(':memory:');db.row_factory=sqlite3.Row
                    db.executescript('CREATE TABLE workflow_legacy_changes(id,initial_status,description);CREATE TABLE proof_obligations(id,problem,target);CREATE TABLE workflow_initial_revisions(target_kind,target_id,revision);CREATE TABLE dot_module_coverage(module);CREATE TABLE records(id,kind);')
                    db.execute("INSERT INTO workflow_legacy_changes VALUES ('CL-1','open','synthetic')")
                    review.replay(db,{},{x['id']:x for x in (a,b,c,d,r)+extra})
                    out=db.execute("SELECT status,integrator FROM _review_changes WHERE id='CL-1'").fetchone();db.close();return tuple(out)
                # Owner decision 2026-12-13: the integrator returns an accepted candidate when an
                # external gate blocks integration; only ChatGPT re-accepts the identical candidate.
                why='Baseline gate: lakefile.toml and exporter hashes are bound by BASELINE.json; migration needed.'
                blk=dict(ch('a','claude','integration_blocked',d['id'],resolution_revision=md),note=why)
                def replay2(*evs):
                    db=sqlite3.connect(':memory:');db.row_factory=sqlite3.Row
                    db.executescript('CREATE TABLE workflow_legacy_changes(id,initial_status,description);CREATE TABLE proof_obligations(id,problem,target);CREATE TABLE workflow_initial_revisions(target_kind,target_id,revision);CREATE TABLE dot_module_coverage(module);CREATE TABLE records(id,kind);')
                    db.execute("INSERT INTO workflow_legacy_changes VALUES ('CL-1','open','synthetic')")
                    review.replay(db,{},{x['id']:x for x in (a,b,c,d)+evs})
                    out=db.execute("SELECT status,resolution_revision FROM _review_changes WHERE id='CL-1'").fetchone();db.close();return tuple(out)
                self.assertEqual(replay2(blk),('integration_blocked',md))
                with self.assertRaises(ValueError):replay2(dict(blk,resolution_revision='f'*64))
                with self.assertRaises(ValueError):replay2(dict(blk,actor='dot',worker_previous=b['id']))
                with self.assertRaises(ValueError):replay2(dict(blk,note='too short'))
                re_acc=ch('b','chatgpt','candidate_accepted',blk['id'],resolution_revision=md)
                self.assertEqual(replay2(blk,re_acc),('candidate_accepted',md))
                with self.assertRaises(ValueError):replay2(blk,dict(re_acc,actor='claude'))
                with self.assertRaises(ValueError):replay2(blk,ch('c','claude','resolved_pending_review',blk['id'],integration_receipt=f'knowledge/integrations/{claim}.json',resolution_revision=rd))
                r2=ch('d','claude','resolved_pending_review',re_acc['id'],integration_receipt=f'knowledge/integrations/{claim}.json',resolution_revision=rd)
                self.assertEqual(replay2(blk,re_acc,r2),('resolved_pending_review',rd))
                self.assertEqual(replay2(blk,ch('9','chatgpt','open',blk['id']))[0],'open')
            finally:review.ROOT,review.CONFLICT_REPAIRS=oldroot,oldrep

    def test_integrator_separation(self):
        import hashlib
        with tempfile.TemporaryDirectory() as td:
            root=Path(td);oldroot,oldrep=review.ROOT,review.CONFLICT_REPAIRS;review.ROOT=root;review.CONFLICT_REPAIRS=root/'repairs'
            try:
                claim='e'*32;cand=root/'candidates'/'CL-1'/claim;cand.mkdir(parents=True)
                report=''.join(f'## {h}\nSynthetic evidence.\n\n' for h in review.tasks.REPORT_HEADINGS)
                files={'REPORT.md':report,'X.lean':'theorem x : True := trivial\n','build.log':'ok\n','axioms.log':'ok\n'}
                for n,t in files.items():(cand/n).write_text(t)
                h=lambda b:hashlib.sha256(b).hexdigest()
                m=dict(schema=1,change_id='CL-1',claim_id=claim,base_commit='a'*40,baseline_sha256='a'*64,build_status='isolated_pass',files={n:h(t.encode()) for n,t in files.items()})
                (cand/'MANIFEST.json').write_text(json.dumps(m));md=h((cand/'MANIFEST.json').read_bytes())
                ev=root/'knowledge'/'integrations';ev.mkdir(parents=True);(ev/'log.txt').write_text('pass\n')
                rc=dict(schema=1,change_id='CL-1',candidate_sha256=md,source_commit='b'*40,catalogue_records=['P1'],documentation='Synthetic',build_status='integrated_host_pass',evidence={'knowledge/integrations/log.txt':h(b'pass\n')})
                rp=ev/(claim+'.json');rp.write_text(json.dumps(rc));rd=h(rp.read_bytes())
                def ch(i,actor,state,prev,**kw):return dict(id=i*32,type='change',actor=actor,state=state,change_id='CL-1',note='Synthetic',previous=prev,**kw)
                a=ch('e','dot','in_progress',None,worker_previous=None,base_commit='a'*40,claim_baseline='a'*64)
                b=ch('1','dot','candidate_ready',a['id'],worker_previous=a['id'],claim_id=claim,candidate_dir=f'candidates/CL-1/{claim}',resolution_revision=md)
                c=ch('2','claude','candidate_verified',b['id'],resolution_revision=md)
                d=ch('3','chatgpt','candidate_accepted',c['id'],resolution_revision=md)
                r=ch('4','claude','resolved_pending_review',d['id'],integration_receipt=f'knowledge/integrations/{claim}.json',resolution_revision=rd)
                def replay(*extra):
                    db=sqlite3.connect(':memory:');db.row_factory=sqlite3.Row
                    db.executescript('CREATE TABLE workflow_legacy_changes(id,initial_status,description);CREATE TABLE proof_obligations(id,problem,target);CREATE TABLE workflow_initial_revisions(target_kind,target_id,revision);CREATE TABLE dot_module_coverage(module);CREATE TABLE records(id,kind);')
                    db.execute("INSERT INTO workflow_legacy_changes VALUES ('CL-1','open','synthetic')")
                    review.replay(db,{},{x['id']:x for x in (a,b,c,d,r)+extra})
                    out=db.execute("SELECT status,integrator FROM _review_changes WHERE id='CL-1'").fetchone();db.close();return tuple(out)
                self.assertEqual(replay(),('resolved_pending_review','claude'))
                with self.assertRaises(ValueError):replay(ch('5','claude','verified',r['id'],resolution_revision=rd))
                v=ch('6','chatgpt','verified',r['id'],resolution_revision=rd)
                self.assertEqual(replay(v),('verified','claude'))
                with self.assertRaises(ValueError):replay(v,ch('7','chatgpt','closed',v['id'],resolution_revision=rd))
                self.assertEqual(replay(v,ch('8','claude','closed',v['id'],resolution_revision=rd)),('closed','claude'))
                # A later legitimate edit of a bound non-evidence file must not break replay of the
                # published receipt (no git history here: recorded as unverifiable, not a failure).
                (root/'src.lean').write_text('v1\n');rc2=dict(rc,evidence=dict(rc['evidence'],**{'src.lean':h(b'v1\n')}))
                rp.write_text(json.dumps(rc2));rd2=h(rp.read_bytes())
                r2=dict(r,resolution_revision=rd2);(root/'src.lean').write_text('v2\n')
                self.assertEqual(replay(r2) if False else None,None)
                d2={x['id']:x for x in (a,b,c,d)};d2[r2['id']]=r2
                db=sqlite3.connect(':memory:');db.row_factory=sqlite3.Row
                db.executescript('CREATE TABLE workflow_legacy_changes(id,initial_status,description);CREATE TABLE proof_obligations(id,problem,target);CREATE TABLE workflow_initial_revisions(target_kind,target_id,revision);CREATE TABLE dot_module_coverage(module);CREATE TABLE records(id,kind);')
                db.execute("INSERT INTO workflow_legacy_changes VALUES ('CL-1','open','synthetic')")
                review.replay(db,{},d2)
                self.assertEqual(tuple(db.execute("SELECT status,receipt_unverified_paths FROM _review_changes WHERE id='CL-1'").fetchone()),('resolved_pending_review','src.lean'))
                # Immutable integration evidence must still match exactly.
                (ev/'log.txt').write_text('tampered\n')
                with self.assertRaises(ValueError):replay()
            finally:review.ROOT,review.CONFLICT_REPAIRS=oldroot,oldrep


    def test_claude_author_separation(self):
        # Owner decision 2026-12-13 (later): Claude may author candidates; ChatGPT verifies and
        # accepts them; Claude never verifies its own candidate; Dot and Claude claim independently.
        import hashlib
        with tempfile.TemporaryDirectory() as td:
            root=Path(td);oldroot,oldrep=review.ROOT,review.CONFLICT_REPAIRS;review.ROOT=root;review.CONFLICT_REPAIRS=root/'repairs'
            try:
                claim='c'*32;cand=root/'candidates'/'CL-1'/claim;cand.mkdir(parents=True)
                report=''.join(f'## {h}\nSynthetic evidence.\n\n' for h in review.tasks.REPORT_HEADINGS)
                files={'REPORT.md':report,'X.lean':'theorem x : True := trivial\n','build.log':'ok\n','axioms.log':'ok\n'}
                for n,t in files.items():(cand/n).write_text(t)
                h=lambda b:hashlib.sha256(b).hexdigest()
                m=dict(schema=1,change_id='CL-1',claim_id=claim,base_commit='a'*40,baseline_sha256='a'*64,build_status='isolated_pass',files={n:h(t.encode()) for n,t in files.items()})
                (cand/'MANIFEST.json').write_text(json.dumps(m));md=h((cand/'MANIFEST.json').read_bytes())
                def ch(i,actor,state,prev,cid='CL-1',**kw):return dict(id=i*32,type='change',actor=actor,state=state,change_id=cid,note='Synthetic',previous=prev,**kw)
                a=ch('c','claude','in_progress',None,base_commit='a'*40,claim_baseline='a'*64)
                b=ch('1','claude','candidate_ready',a['id'],claim_id=claim,candidate_dir=f'candidates/CL-1/{claim}',resolution_revision=md)
                def replay(*evs):
                    db=sqlite3.connect(':memory:');db.row_factory=sqlite3.Row
                    db.executescript('CREATE TABLE workflow_legacy_changes(id,initial_status,description);CREATE TABLE proof_obligations(id,problem,target);CREATE TABLE workflow_initial_revisions(target_kind,target_id,revision);CREATE TABLE dot_module_coverage(module);CREATE TABLE records(id,kind);')
                    for cid in ('CL-1','CL-2','CL-3'):db.execute("INSERT INTO workflow_legacy_changes VALUES (?,'open','synthetic')",(cid,))
                    review.replay(db,{},{x['id']:x for x in evs})
                    out={r[0]:(r[1],r[2]) for r in db.execute("SELECT id,status,author FROM _review_changes")};db.close();return out
                self.assertEqual(replay(a,b)['CL-1'],('candidate_ready','claude'))
                # The author cannot verify its own candidate; ChatGPT verifies and accepts.
                with self.assertRaisesRegex(ValueError,'never its author'):replay(a,b,ch('2','claude','candidate_verified',b['id'],resolution_revision=md))
                v=ch('3','chatgpt','candidate_verified',b['id'],resolution_revision=md)
                acc=ch('4','chatgpt','candidate_accepted',v['id'],resolution_revision=md)
                self.assertEqual(replay(a,b,v,acc)['CL-1'],('candidate_accepted','claude'))
                # Another role cannot touch Claude's active claim; Dot cannot take it over.
                with self.assertRaises(ValueError):replay(a,ch('5','dot','candidate_ready',a['id'],worker_previous=None,claim_id=claim))
                with self.assertRaises(ValueError):replay(a,ch('6','dot','in_progress',a['id'],worker_previous=None,base_commit='a'*40,claim_baseline='a'*64))
                # Serial claims per author; Dot and Claude may each hold one.
                d=ch('7','dot','in_progress',None,cid='CL-2',worker_previous=None,base_commit='a'*40,claim_baseline='a'*64)
                self.assertEqual(replay(a,d)['CL-2'],('in_progress','dot'))
                with self.assertRaisesRegex(ValueError,'Claude already has an active claim'):replay(a,ch('8','claude','in_progress',None,cid='CL-3',base_commit='a'*40,claim_baseline='a'*64))
            finally:review.ROOT,review.CONFLICT_REPAIRS=oldroot,oldrep

    def test_owner_assignment_queue(self):
        # Owner assignments (knowledge/dot_assignments.json) surface non-NATIVE tasks to Dot first.
        from unittest.mock import patch
        from contextlib import redirect_stdout
        import io
        import sys
        with tempfile.TemporaryDirectory() as td:
            db=Path(td)/'queue.sqlite';meta=Path(td)/'BASELINE.json';meta.write_text('{}')
            asg=Path(td)/'dot_assignments.json'
            asg.write_text(json.dumps({'schema':1,'tasks':[{'id':'CL-9','priority':2},{'id':'CL-8','priority':1},{'id':'CL-7','priority':3}]}))
            with sqlite3.connect(db) as c:
                c.executescript("""
                    CREATE TABLE _review_changes(id,status,assignee,parent_id,latest,claim_id);
                    CREATE TABLE proof_obligations(id,layer,target,reuse,evidence_and_scope);
                    CREATE TABLE _review_conflict_state(dot_worker_blocked);
                    INSERT INTO _review_conflict_state VALUES (0);
                    """)
                for cid,st,layer in (('CL-1','open','NATIVE'),('CL-7','closed','COMPARISON'),('CL-8','open','COMPARISON'),('CL-9','partial','NATIVE_AND_COMPARISON'),('CL-5','open','COMPARISON')):
                    c.execute('INSERT INTO _review_changes VALUES (?,?,NULL,NULL,NULL,NULL)',(cid,st))
                    c.execute('INSERT INTO proof_obligations VALUES (?,?,?,?,?)',(cid,layer,'t','r','e'))
            with patch.multiple(review,DB=db,META=meta,DOT_ASSIGNMENTS=asg,rebuild=lambda:None):
                buf=io.StringIO()
                with patch.object(sys,'argv',['review.py','dot-queue']), redirect_stdout(buf):
                    review.main()
                out=json.loads(buf.getvalue())
                self.assertEqual([r['id'] for r in out],['CL-8','CL-9','CL-1'])
                self.assertEqual(out[0]['owner_assignment']['priority'],1)

    def test_claude_claim_follows_previous_claims(self):
        # Replay is topological: a second Claude claim must depend on the latest event of the first
        # claim, otherwise the serial-claim check could see the first claim still in progress.
        import hashlib
        with tempfile.TemporaryDirectory() as td:
            root=Path(td);oldroot,oldrep=review.ROOT,review.CONFLICT_REPAIRS;review.ROOT=root;review.CONFLICT_REPAIRS=root/'repairs'
            try:
                claim='c'*32;cand=root/'candidates'/'CL-1'/claim;cand.mkdir(parents=True)
                report=''.join(f'## {h}\nSynthetic evidence.\n\n' for h in review.tasks.REPORT_HEADINGS)
                files={'REPORT.md':report,'X.lean':'theorem x : True := trivial\n','build.log':'ok\n','axioms.log':'ok\n'}
                for n,t in files.items():(cand/n).write_text(t)
                h=lambda b:hashlib.sha256(b).hexdigest()
                m=dict(schema=1,change_id='CL-1',claim_id=claim,base_commit='a'*40,baseline_sha256='a'*64,build_status='isolated_pass',files={n:h(t.encode()) for n,t in files.items()})
                (cand/'MANIFEST.json').write_text(json.dumps(m));md=h((cand/'MANIFEST.json').read_bytes())
                def ch(i,actor,state,prev,cid='CL-1',**kw):return dict(id=i*32,type='change',actor=actor,state=state,change_id=cid,note='Synthetic',previous=prev,**kw)
                a=ch('c','claude','in_progress',None,base_commit='a'*40,claim_baseline='a'*64)
                b=ch('f','claude','candidate_ready',a['id'],claim_id=claim,candidate_dir=f'candidates/CL-1/{claim}',resolution_revision=md)
                # The second claim sorts before b; without the dependency it would be replayed first.
                second=ch('0','claude','in_progress',None,cid='CL-2',base_commit='a'*40,claim_baseline='a'*64)
                def replay(*evs):
                    db=sqlite3.connect(':memory:');db.row_factory=sqlite3.Row
                    db.executescript('CREATE TABLE workflow_legacy_changes(id,initial_status,description);CREATE TABLE proof_obligations(id,problem,target);CREATE TABLE workflow_initial_revisions(target_kind,target_id,revision);CREATE TABLE dot_module_coverage(module);CREATE TABLE records(id,kind);')
                    for cid in ('CL-1','CL-2'):db.execute("INSERT INTO workflow_legacy_changes VALUES (?,'open','synthetic')",(cid,))
                    review.replay(db,{},{x['id']:x for x in evs})
                    out={r[0]:r[1] for r in db.execute("SELECT id,status FROM _review_changes")};db.close();return out
                with self.assertRaisesRegex(ValueError,'already has an active claim'):replay(a,b,second)
                self.assertEqual(replay(a,b,dict(second,blocking_dependencies=[b['id']])),{'CL-1':'candidate_ready','CL-2':'in_progress'})
            finally:review.ROOT,review.CONFLICT_REPAIRS=oldroot,oldrep

if __name__=='__main__':unittest.main(verbosity=2)
