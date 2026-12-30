"""Reproduce the 30 December dry run. The source repository is read only."""
import csv, hashlib, io, json, os, re, shutil, subprocess as sp, sys, tempfile, zipfile
from pathlib import Path
if not __debug__ or sys.version_info < (3,11):
    raise SystemExit('Use Python 3.11+ without optimization.')
base=Path(__file__).resolve().parent
repo=Path(sys.argv[1] if len(sys.argv)>1 else '.').resolve()
pilot='bbeeba2b3ba08aa85af945356c761bd6c27bf7da'
reader='86df2c55a26c03a63b69128bd692952b0ee03d53'
paper='3aff4e7fa449e3f7ec472530beaca3a37aa12909'
pin='d6b7a5727a8e934a76d3f3730b5d4fdab8f725155fe84c6a1d05747830fb0624'
day='2026-12-30'
env={k:v for k,v in os.environ.items() if not k.startswith('GIT_')}
env.update(GIT_NO_REPLACE_OBJECTS='1',GIT_NO_LAZY_FETCH='1',GIT_TERMINAL_PROMPT='0',GIT_CONFIG_NOSYSTEM='1',GIT_CONFIG_GLOBAL=os.devnull)
def git(*args,data=None,root=repo):
    return sp.check_output(['git','-C',root,*args],input=data,env=env)
def digest(b):
    return hashlib.sha256(b).hexdigest()
def show(h,p):
    return git('show',h+':'+p)
def verify(data,manifest):
    pairs=[s.split('  ',1) for s in manifest.decode().splitlines()]
    assert len(pairs)==len(data) and set(k for _,k in pairs)==set(data)
    for h,k in pairs:
        assert digest(data[k])==h,k
def table(b):
    return list(csv.DictReader(io.StringIO(b.decode()),delimiter='\t'))
def register(h):
    rows=[r for r in table(show(h,'papers/SERIES.tsv')) if r['status']=='review']
    result={r['number']:r for r in rows}
    assert len(rows)==len(result)==14 and not set(result)&{'X.1','Y.1'}
    for r in rows:
        for t in ('source','pdf'):
            assert digest(show(h,'papers/'+r[t]))==r[t+'_sha256']
    return result
def check_votes(d):
    entries=table(d['Votumsnachtraege.tsv'])
    assert len(entries)==22
    expected=set()
    for before,after,n in [('0c1fe65fb3afc9f486e49d81ba0518066d697922','8b8feea6ef0542fe9a27aa6d439d9690ffe8348d',20),
                          ('6e37090cf3bb15df38602b7bb014c483576c91b8','097792eb07b0985eae5f72de8cab01fa537fd8b1',2)]:
        assert git('rev-parse',after+'^').decode().strip()==before
        x,y=register(before),register(after)
        assert x.keys()==y.keys()
        changed={(k,v) for k in x for v in x[k] if x[k][v]!=y[k][v]}
        assert len(changed)==n
        for k,key in changed:
            assert key in ('claude_vote','dot_vote') and x[k][key]=='PENDING'
            expected.add((before,after,k,key,y[k][key],x[k]['source_sha256'],x[k]['pdf_sha256']))
    actual={(r['before_commit'],r['after_commit'],r['paper'],r['role'].lower()+'_vote',r['after_field'],r['tex_sha256_at_both'],r['pdf_sha256_at_both']) for r in entries}
    for r in entries:
        assert r['before_field']=='PENDING' and '#76/'+r['vote_url'].split('-')[-1] in r['after_field']
    assert expected==actual
    z=register(paper)
    pending={(k,role) for k in z for role in ('claude','dot') if z[k][role+'_vote']=='PENDING'}
    observed=table(d['Voten_und_Register.tsv'])
    assert len(observed)==len(pending)==10
    assert {(r['paper'],r['role'].lower()) for r in observed}==pending
    for r in observed:
        entry=z[r['paper']]
        assert r['observed_paper_commit']==paper and r['registered_value']=='PENDING'
        assert r['vote_url'].endswith({'Claude':'#issuecomment-8216897159','Dot':'#issuecomment-8216586717'}[r['role']])
        assert r['review_commit']=='3522bb4096c74e17b59b7586e79c1976931410f0'
        assert r['pair_commit']==entry['source_commit']==entry['pdf_evidence']
        for field,label in (('source','tex'),('pdf','pdf')):
            for h in (r['pair_commit'],r['review_commit']):
                assert digest(show(h,'papers/'+entry[field]))==r[label+'_sha256']==entry[field+'_sha256']
    print('PASS 20 + 2 register changes with unchanged file identities. 10 pending fields on the sampled revision.')
files={str(f.relative_to(base)):f.read_bytes() for f in base.rglob('*') if f.is_file() and f!=base/'SHA256SUMS' and '__pycache__' not in f.parts}
verify(files,(base/'SHA256SUMS').read_bytes())
original=base/'original'
with zipfile.ZipFile(original/'CNNA_X1_Probelauf_20261230_104757.zip') as archive:
    assert len(archive.namelist())==7 and archive.testzip() is None
    d={k:archive.read(k) for k in archive.namelist()}
verify(d,d.pop('SHA256SUMS'))
assert d['commits/'+day+'.tsv']==(original/'CNNA_X1_Commits_20261230_104757.tsv').read_bytes()
preview=re.sub(r'\[([^\]]+)\]\(((?:refs|changes|commits)/[^)]+\.tsv|Vot[^)]+\.tsv)\)',r'\1 (`\2`)',d['PRUEFPROTOKOLL.md'].decode())
preview=preview.replace('Die Tabellen im Prüfpaket','Die Dateipfade beziehen sich auf das separate ZIP. Die Tabellen im Prüfpaket')
assert preview.encode()==(original/'CNNA_X1_Pruefprotokoll_20261230.md').read_bytes()
print('PASS original files, six inner checksums, standalone and packaged views')
assert git('rev-parse','--is-shallow-repository').strip()==b'false'
for oid in (reader,pilot,paper):
    assert git('rev-parse',oid+'^{commit}').decode().strip()==oid
check_votes(d)
with tempfile.TemporaryDirectory(prefix='cnna-x1-') as name:
    sandbox=Path(name)
    root=sandbox/'git'
    git('init','--quiet','--bare','--template=',str(root))
    objects=git('rev-parse','--path-format=absolute','--git-path','objects').decode().strip()
    (root/'objects/info').mkdir(exist_ok=True)
    (root/'objects/info/alternates').write_text(objects+'\n')
    env['R']=str(root)
    rows=d['refs/'+day+'.tsv'].decode().splitlines()
    tips=[line.split('\t') for line in rows[2:]]
    assert len(tips)==981 and len({k for k,_ in tips})==981
    tips.append(['refs/heads/reports/papers-daily',pilot])
    assert all(r.startswith('refs/heads/') and re.fullmatch('[0-9a-f]{40}',h) for r,h in tips)
    git('update-ref','--stdin',data=''.join('create refs/remotes/origin/'+r[11:]+' '+h+'\n' for r,h in tips).encode(),root=root)
    wire=''.join(h+'\t'+r+'\n' for r,h in sorted(tips)).encode()
    assert digest(wire)=='c645fa7986be5e92eaddb1d4a4ee627abf7220eb0d949e3d27d446103f4101cf'
    for k in ('a','b'):
        (sandbox/k).write_bytes(wire)
    (sandbox/'T').write_text(rows[0].split('\t')[1]+'\n')
    (sandbox/'baseline').write_bytes(show(pilot,'papers/reports/refs/'+day+'.tsv'))
    source=show(reader,'papers/X.1/Daily/observe.py')
    assert digest(source)==pin
    (sandbox/'observe.py').write_bytes(source)
    def launch(script,*args):
        assert digest((sandbox/'observe.py').read_bytes())==pin
        return sp.check_output([sys.executable,'-I','-B',str(sandbox/script),*args],cwd=sandbox,env=env)
    (sandbox/'pilot.json').write_bytes(launch('observe.py',root,pilot,day))
    assert json.loads((sandbox/'pilot.json').read_text())['commits_in_window']==205
    for test in ('capture.py','readcheck.py','simulate.py'):
        shutil.copyfile(base/'tests'/test,sandbox/test)
        launch(test)
        if test=='capture.py':
            for table_name in ('refs','changes','commits'):
                p=table_name+'/'+day+'.tsv'
                assert d[p]==(sandbox/'trial'/p).read_bytes()
    obs=json.loads((sandbox/'crosscheck.json').read_text())
    sim=json.loads((sandbox/'simulation.json').read_text())
    stats=json.loads((sandbox/'stats.json').read_text())
    assert [stats[k] for k in ('heads','tags','reachable','window','known','new','old_only','older_new','future')]==[981,0,3919,152,121,31,84,0,0]
    assert [stats['by_branch'][r][0] for r in ('refs/heads/main','refs/heads/evidence/chatgpt/series-s1-7ccf5859','refs/heads/publication/control')]==[3,58,15]
    assert sim['synthetic_only'] and sim['positive']['commits_in_window']==32
    print('PASS 981 heads, 3919 commits, 152 in window, 121 shared, 31 new, 84 expired. All three live tables reproduced.')
    print('PASS 6 boundary cases. Synthetic follow-up only, 32 rows, 5905 s overlap.')
    bad=obs['rejected']+sim['rejections']
    assert len(obs['rejected'])==11 and len(sim['rejections'])==5 and len(set(k for k,_ in bad))==16
    log=files['FAILURE_CASES.tsv'].decode().splitlines()[1:]
    assert [s.split('\t')[1:] for s in log]==bad
    for i,(k,why) in enumerate(bad,1):
        print('%02d PASS %s | %s'%(i,k,why))
    print('PASS 16/16 invalid inputs rejected')

