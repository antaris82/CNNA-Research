from datetime import datetime, timedelta
from pathlib import Path
import tempfile, unittest, os, subprocess
import observe as o

t=o.timestamp('2027-01-03T04:00:00Z')
a,b,c,d,e,f=[s*40 for s in 'abcdef']
hist={a:t-o.DAY,b:t,c:t+timedelta(seconds=1),d:t-o.DAY*2,e:t-o.DAY,f:t}
rows=o.expected(hist,{a,f},{a,b,c},t)
def tsv(rr):
    return (o.HEADER+'\n'+''.join('\t'.join(r)+'\n' for r in rr)).encode()

class Contract(unittest.TestCase):
    def test_endpoints(self):
        self.assertEqual(set(rows),{b,d,e,f})
        self.assertEqual(rows[b][3:],('1','1','new'))
        self.assertEqual(rows[e][3:],('0','0','new'))
        self.assertEqual(rows[f][3:],('0','1','known'))
    def test_dst(self):
        for start,end,gap,overlap in [('2026-03-28','2026-03-29',0,3600),('2026-10-24','2026-10-25',3600,0)]:
            p,q=[datetime.fromisoformat(x+'T05:00:00').replace(tzinfo=o.BERLIN).astimezone(o.timezone.utc) for x in (start,end)]
            self.assertEqual(o.windows(q,p),dict(interval_seconds=86400+gap-overlap,gap_seconds=gap,overlap_seconds=overlap))
    def test_duplicate(self):
        with self.assertRaises(ValueError):o.compare_tsv(tsv([*rows.values(),rows[b]]),rows)
    def test_missing(self):
        with self.assertRaises(ValueError):o.compare_tsv(tsv([rows[b]]),rows)
    def test_each_field(self):
        for i in range(6):
            rr=list(rows[b])
            rr[i]+='x'
            with self.assertRaises(ValueError):o.compare_tsv(tsv([rr]),{b:rows[b]})
    def test_empty(self):
        o.compare_tsv(tsv([]),{})
        with self.assertRaises(ValueError):o.compare_tsv(b'',{})
    def test_archiveref(self):
        for r in (o.MAIN,o.ARCHIVE):
            with self.assertRaises(ValueError):o.refs(('# observed_utc\t'+o.z(t)+'\nref\tobject_sha\n'+o.MAIN+'\t'+a+'\n'+r+'\t'+b+'\n').encode())
    def test_time(self):
        with self.assertRaises(ValueError):o.windows(t,t)
        with self.assertRaises(ValueError):o.timestamp('2027-01-02T06:00:00+01:00')
    def test_observation(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp)
            env=dict(os.environ,GIT_AUTHOR_NAME='Fixture',GIT_COMMITTER_NAME='Fixture',
                GIT_AUTHOR_EMAIL='test@example.invalid',GIT_COMMITTER_EMAIL='test@example.invalid')
            def git(*args):
                return subprocess.check_output(['git','-C',tmp,*args],text=True,env=env).strip()
            git('init','-q','-b','main')
            def commit(at):
                env['GIT_AUTHOR_DATE']=env['GIT_COMMITTER_DATE']=o.z(at)
                git('commit','--allow-empty','-q','-m','test')
                return git('rev-parse','HEAD')
            first=commit(t-o.DAY*3)
            late=commit(t-o.DAY*2)
            fresh=commit(t)
            path=root/o.PREFIX
            (path/'refs').mkdir(parents=True)
            (path/'commits').mkdir()
            def ref(at,h):
                return '# observed_utc\t'+o.z(at)+'\nref\tobject_sha\n'+o.MAIN+'\t'+h+'\n'+o.SERIES+'\t'+h+'\n'
            (path/'refs/2027-01-02.tsv').write_text(ref(t-o.DAY,first))
            (path/'refs/2027-01-03.tsv').write_text(ref(t,fresh))
            out=path/'commits/2027-01-03.tsv'
            out.write_bytes(tsv([(late,o.z(t-o.DAY*2),o.URL+late,'1','0','new'),
                                 (fresh,o.z(t),o.URL+fresh,'1','1','new')]))
            initial=path/'refs/initial.tsv'
            initial.write_text(ref(t-o.DAY*2,first))
            prev=path/'2027-01-02.md'
            comm=path/'commits/2027-01-02.tsv'
            comm.write_bytes(tsv([]))
            def bound(day,previous):
                return ''.join(',"'+key+'":"'+o.digest((path/rel).read_bytes())+'"' for key,rel in [
                    ('refs_sha256','refs/'+day+'.tsv'),('commits_sha256','commits/'+day+'.tsv'),
                    ('previous_refs_sha256','refs/'+previous)])
            def previous_md():
                return (first+'\n[R](refs/2027-01-02.tsv) [C](commits/2027-01-02.tsv)\n'+
                    '<!-- X1-v1 {"status":"complete","previous":"initial.tsv","paper_ref":"'+
                    o.SERIES+'"'+bound('2027-01-02','initial.tsv')+'} -->\n')
            prev.write_text(previous_md())
            marker='<!-- X1-v1 {"status":"complete","previous":"2027-01-02.tsv","paper_ref":"'+o.SERIES+'"'+bound('2027-01-03','2027-01-02.tsv')+'} -->'
            report=path/'2027-01-03.md'
            report.write_text(fresh+'\n[R](refs/2027-01-03.tsv) [C](commits/2027-01-03.tsv)\n'+marker+'\n')
            def save():
                git('add','papers')
                return commit(t+timedelta(minutes=1))
            s=save()
            res=o.snapshot(root,s,'2027-01-03')
            self.assertEqual((res['new_in_window'],res['older_new'],res['commits_in_window'],res['on_main'],res['on_papers']),(1,1,1,1,1))
            self.assertIsNone(res['on_control'])
            self.assertEqual(res['ref_changes'],dict(added=0,removed=0,moved=2))
            with self.assertRaises(ValueError):o.snapshot(root,s[:8],'2027-01-03')
            prevtext=prev.read_text()
            for broken in [prevtext.replace('complete','partial'),None,prevtext.replace('initial.tsv','2027-01-01.tsv'),
                           prevtext.replace('refs/2027-01-02.tsv','refs/initial.tsv'),prevtext.replace(first,e),
                           prevtext.replace('refs_sha256','omitted'),prevtext.replace('X1-v1','X1-v2'),
                           prevtext+'<!-- X1-v1 {"status":"partial"} -->\n']:
                if broken is None: prev.unlink()
                else: prev.write_text(broken)
                with self.assertRaises(ValueError,msg=str(broken)[:132]): o.snapshot(root,save(),'2027-01-03')
            prev.write_text(prevtext)
            comm.write_bytes(tsv([(late,o.z(t-o.DAY*2),o.URL+late,'1','0','new')]))
            with self.assertRaises(ValueError):o.snapshot(root,save(),'2027-01-03')
            prev.write_text(previous_md())
            with self.assertRaises(ValueError):o.snapshot(root,save(),'2027-01-03')
            comm.write_bytes(tsv([]))
            prev.write_text(prevtext)
            for bad in ['','incomplete','wrong previous','wrong branch']:
                report.write_text(fresh+'\n[R](refs/2027-01-03.tsv) [C](commits/2027-01-03.tsv)\n'+
                    {'':'','incomplete':marker.replace('complete','partial'),'wrong previous':marker.replace('2027-01-02','initial'),
                     'wrong branch':marker.replace(o.SERIES,o.MAIN)}[bad]+'\n')
                with self.assertRaises(ValueError):o.snapshot(root,save(),'2027-01-03')
            self.assertEqual(o.snapshot(root,s,'2027-01-03'),res)

if __name__=='__main__':
    unittest.main(verbosity=2)
