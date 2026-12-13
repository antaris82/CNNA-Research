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
                    db.executemany('INSERT INTO workflow_initial_revisions VALUES (?,?,?)',[('record','P1',revision),('record','P2',revision)])
                    review.replay(db,{('record',k):(revision,True,'unsubmitted') for k in ('P1','P2')},events)
                    statuses=dict(db.execute('SELECT target_id,release_status FROM _review_status'));count=db.execute('SELECT count(*) FROM _review_conflicts').fetchone()[0];history=db.execute('SELECT count(*) FROM _review_events').fetchone()[0];db.close();return statuses,count,history
                self.assertEqual(replay(),({'P1':'conflict','P2':'released'},1,5))
                _,groups,_,_,_=forks.partition(events,review.CONFLICT_REPAIRS);g=groups[0]
                f=decision('6'*32,'P1','review','partial','claude');events[f['id']]=f
                (review.CONFLICT_REPAIRS/(g['id']+'.json')).write_text(json.dumps(dict(schema=1,actor='chatgpt',slot=g['slot'],heads=g['heads'],replacement=f['id'],note='Synthetic reconciliation')))
                self.assertEqual(replay(),({'P1':'awaiting_review','P2':'released'},0,6))
            finally:review.CONFLICT_REPAIRS=old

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


if __name__=='__main__':unittest.main(verbosity=2)
