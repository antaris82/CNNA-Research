import sys,datetime,os,tempfile,subprocess,pathlib,json
sys.path.insert(0,str(pathlib.Path.cwd()/'papers/X.1/Daily'))
import observe as o
T=o.timestamp('2026-12-31T04:00:00Z')
with tempfile.TemporaryDirectory() as d:
 root=pathlib.Path(d);env=dict(os.environ,GIT_AUTHOR_NAME='Fixture',GIT_COMMITTER_NAME='Fixture',GIT_AUTHOR_EMAIL='test@example.invalid',GIT_COMMITTER_EMAIL='test@example.invalid');
 def git(*args):return subprocess.check_output(['git','-C',d,*args],text=True,env=env).strip()
 git('init','-q','-b','main')
 def commit(t):
  env['GIT_AUTHOR_DATE']=env['GIT_COMMITTER_DATE']=o.z(t);git('commit','--allow-empty','-q','-m','synthetic');return git('rev-parse','HEAD')
 a=commit(T-o.DAY*4);b=commit(T-o.DAY*2);c=commit(T);f=commit(T+datetime.timedelta(seconds=1));
 path=root/o.PREFIX;(path/'refs').mkdir(parents=True);(path/'commits').mkdir()
 p=o.SERIES
 def refs(t,main,other): return '# observed_utc\t'+o.z(t)+'\nref\tobject_sha\n'+o.MAIN+'\t'+main+'\n'+p+'\t'+other+'\n'
 # b is already reachable on paper ref at old snapshot, newly appears on main; f is future time.
 (path/'refs/2026-12-30.tsv').write_text(refs(T-o.DAY,a,b));(path/'refs/2026-12-31.tsv').write_text(refs(T,c,f));
 (path/'commits/2026-12-31.tsv').write_text(o.HEADER+'\n'+'\t'.join([c,o.z(T),o.URL+c,'1','1','new'])+'\n');
 # deliberately invalid older report: a partial attempt incorrectly left a refs TSV.
 (path/'2026-12-30.md').write_text('partial\n<!-- X1-v1 {"status":"partial"} -->\n')
 (path/'2026-12-31.md').write_text(c+'\n'+f+'\n[A](refs/2026-12-31.tsv) [B](commits/2026-12-31.tsv)\n<!-- X1-v1 {"status":"complete","previous":"2026-12-30.tsv","paper_ref":"'+p+'"} -->\n')
 git('add','papers');s=commit(T+datetime.timedelta(minutes=1));r=o.snapshot(root,s,'2026-12-31');assert (r['commits_in_window'],r['on_main'],r['new_in_window'],r['older_new'],r['newly_reachable_on_main_older'],r['future_committer_times_excluded'])==(1,1,1,0,1,1);print('PASS independent fixture: shared known old commit newly on main; future excluded');print('COUNTERCHECK: prior explicitly partial report accepted as baseline if a TSV was mistakenly left:',r['previous'],r['status']);print('The writer contract forbids this situation; recommend reader fail closed too.')
