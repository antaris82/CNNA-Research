from pathlib import Path
import tempfile, os, sys, json,subprocess as sp,hashlib,datetime as dt
os.chdir(Path(__file__).parent.resolve())
repo=Path(os.environ['R'])
def digest(b):return hashlib.sha256(b).hexdigest()
rev='86df2c55a26c03a63b69128bd692952b0ee03d53'
program=Path('observe.py').resolve()
pilot='bbeeba2b3ba08aa85af945356c761bd6c27bf7da'
assert os.environ['GIT_NO_REPLACE_OBJECTS']=='1'
def git(*args,data=None,env=None):
    return sp.check_output(['git','-C',repo,*args],input=data,env=env)
def run(target,day,env):
    assert git('rev-parse',rev+'^{commit}').decode().strip()==rev
    assert program.read_bytes()==git('show',rev+':papers/X.1/Daily/observe.py')
    assert digest(program.read_bytes())=='d6b7a5727a8e934a76d3f3730b5d4fdab8f725155fe84c6a1d05747830fb0624'
    p=sp.run([sys.executable,'-I','-B',program,repo,target,day],env=env,stdout=sp.PIPE,stderr=sp.PIPE)
    assert p.returncode in (0,2),p.stderr[:120]
    return (p.returncode,json.loads(p.stdout if p.returncode==0 else p.stderr))
def fake(date,now,baseline,env,tables=None,mode=None):
    ids=dict(x.split('\t') for x in now.decode().splitlines()[2:])
    refs=now
    commits=tables
    obj={'status':'complete','previous':'2026-12-30.tsv','paper_ref':'refs/heads/evidence/chatgpt/series-s1-7ccf5859','refs_sha256':digest(refs),'commits_sha256':digest(commits),'previous_refs_sha256':digest(baseline)}
    if mode=='bad-digest':obj['refs_sha256']='a'*64
    if mode=='partial':obj={'status':'partial'}
    if mode=='wrong-previous':obj['previous']='initial.tsv'
    md=('# Synthetischer lokaler Test. Kein Tagesbericht.\n\n'+' '.join(ids[k] for k in ('refs/heads/main','refs/heads/publication/control','refs/heads/evidence/chatgpt/series-s1-7ccf5859'))+'\n\n[Referenzen](refs/'+date+'.tsv) · [Commits](commits/'+date+'.tsv)\n\n<!-- X1-v1 '+json.dumps(obj,separators=(',',':'))+' -->\n').encode()
    assert date=='2026-12-31'
    files={date+'.md':md,'refs/'+date+'.tsv':refs,'commits/'+date+'.tsv':commits}
    git('read-tree',pilot,env=env)
    for k,data in files.items():
        path='papers/reports/'+k
        assert not git('ls-tree',pilot,path,env=env)
        objid=git('hash-object','-w','--stdin',data=data,env=env).decode().strip()
        git('update-index','--add','--cacheinfo','100644',objid,path,env=env)
    tree=git('write-tree',env=env).decode().strip()
    c=git('commit-tree',tree,'-p',pilot,'-m','Ephemeral fixture for X.1 only',env=env).decode().strip()
    assert sorted(git('diff','--name-only',pilot,c,env=env).decode().splitlines())==sorted('papers/reports/'+k for k in files)
    return c
prev=Path('baseline').read_bytes()
live=Path('trial/refs/2026-12-30.tsv').read_bytes()
rows=Path('trial/commits/2026-12-30.tsv').read_bytes().splitlines(keepends=True)
# Synthetic archive cut uses exactly the frozen branches. Future changes are unknown.
d='2026-12-31'
t='2026-12-31T04:00:00Z'
a='2026-12-30T04:00:00Z'
ref=('# observed_utc\t'+t+'\n').encode()+live.split(b'\n',1)[1]
values=[x.split(b'\t') for x in rows[1:]]
assert all(x[1].decode()<=t for x in values)
keep=[x for x in values if a<x[1].decode()<=t or x[-1].strip()==b'new']
assert all(x[1].decode()>a for x in keep)
frozen=rows[0]+b''.join(b'\t'.join(x) for x in keep)
mutated=frozen.replace(b'\tnew\n',b'\tknown\n',1)
assert frozen!=mutated
with tempfile.TemporaryDirectory(prefix='x1-only-') as g:
    root=Path(g)
    env=dict(os.environ,GIT_INDEX_FILE=str(root/'index'),GIT_OBJECT_DIRECTORY=str(root/'objects'),GIT_ALTERNATE_OBJECT_DIRECTORIES=str(repo/'objects'),GIT_AUTHOR_NAME='Local',GIT_AUTHOR_EMAIL='local@example.invalid',GIT_COMMITTER_NAME='Local',GIT_COMMITTER_EMAIL='local@example.invalid')
    (root/'objects').mkdir()
    c=fake(d,ref,prev,env,frozen)
    rc,result=run(c,d,env)
    assert rc==0,result
    assert result['commits_in_window']==len(keep) and result['new_in_window']==31
    assert result['comparison']['overlap_seconds']==5905.0 and result['comparison']['gap_seconds']==0
    assert result['reachable']==3919
    assert result['window_set_sha256']==digest(b''.join(k+b'\n' for k in sorted(x[0] for x in keep)))
    assert result['heads']==981 and result['previous']=='2026-12-30.tsv' and result['format']=='tsv'
    print('Synthetic next-date wire format only:',len(keep),'rows,',result['new_in_window'],'new, overlap',result['comparison']['overlap_seconds'])
    wrong=[]
    for mode,reason in [('same-day','use the original pilot commit'),('changed-with-updated-hash','unexpected SHA, time, URL or flag'),('bad-digest','table fingerprint mismatch'),('partial','incomplete report or wrong baseline'),('wrong-previous','incomplete report or wrong baseline')]:
        h=c if mode=='same-day' else fake(d,ref,prev,env,mutated if mode=='changed-with-updated-hash' else frozen,mode)
        rc,v=run(h,'2026-12-30' if mode=='same-day' else d,env)
        assert rc==2 and v['status']=='unknown' and v['reason']==reason,(mode,v)
        wrong.append([mode,v['reason']])
    print('PINNED CLI rejected:',wrong)
    Path('simulation.json').write_text(json.dumps({'synthetic_only':True,'fresh_refs_frozen':True,'positive':result,'rejections':wrong},indent=2)+'\n')

