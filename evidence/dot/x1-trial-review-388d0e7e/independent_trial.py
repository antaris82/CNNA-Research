import sys, pathlib,zipfile,runpy,hashlib,csv,io,re,datetime as dt,collections,json,tempfile,os,subprocess
root=pathlib.Path(__file__).resolve().parent; prior=root.parent/'cnna-xy-split-review'/'independent-inputs'; reader=root.parent/'cnna-xy-split-v2-review'/'papers/X.1/Daily/observe.py'; assert hashlib.sha256(reader.read_bytes()).hexdigest()=='d6b7a5727a8e934a76d3f3730b5d4fdab8f725155fe84c6a1d05747830fb0624'; f=runpy.run_path(str(reader),run_name='x1_verified');day='2026-12-30'
with zipfile.ZipFile(root/'original/CNNA_X1_Probelauf_20261230_104757.zip') as z:
 assert z.testzip() is None; d={p:z.read(p) for p in z.namelist()};assert len(d)==7
for line in d['SHA256SUMS'].decode().splitlines():
 sha,p=line.split(maxsplit=1);assert hashlib.sha256(d[p]).hexdigest()==sha
assert d['commits/'+day+'.tsv']==(root/'original/CNNA_X1_Commits_20261230_104757.tsv').read_bytes()
preview=re.sub(r'\[([^\]]+)\]\(((?:refs|changes|commits)/[^)]+\.tsv|Vot[^)]+\.tsv)\)',r'\1 (`\2`)',d['PRUEFPROTOKOLL.md'].decode()).replace('Die Tabellen im Prüfpaket','Die Dateipfade beziehen sich auf das separate ZIP. Die Tabellen im Prüfpaket');assert preview.encode()==(root/'original/CNNA_X1_Pruefprotokoll_20261230.md').read_bytes()
raw=d['commits/'+day+'.tsv'];t,now=f['refs'](d['refs/'+day+'.tsv']);prev,old=f['refs']((prior/'refs-2026-12-30.tsv').read_bytes());rows={r[0]:tuple(r) for r in list(csv.reader(io.StringIO(raw.decode()),delimiter='\t'))[1:]};assert len(rows)==152 and len(now)==981 and len(old)==966;assert all(t-f['DAY']<f['timestamp'](r[1])<=t and r[2]==f['URL']+r[0] and r[4]=='1' for r in rows.values());assert sum(r[3]=='1' for r in rows.values())==3;assert f['changes'](old,now)==dict(added=15,removed=0,moved=sum(old[k]!=now[k] for k in old));oldwindow=set(re.findall(re.escape(f['URL'])+r'([0-9a-f]{40})\)',(prior/'pilot.md').read_text().split('<details>')[1].split('</details>')[0]));assert len(oldwindow)==205;newwindow=set(rows);assert (len(oldwindow&newwindow),len(newwindow-oldwindow),len(oldwindow-newwindow))==(121,31,84);assert {k for k,r in rows.items() if r[-1]=='new'}==newwindow-oldwindow;print('PASS archive, 981 refs, 152 unique window rows, 121 overlap /31 new /84 expired; table rows and time bounds verified, no independent 981-tip ancestry walk')
rejects=[]
def reject(label,fn,*args):
 try:fn(*args)
 except ValueError as ex:rejects.append([label,str(ex)])
 else:raise AssertionError(label)
lines=raw.splitlines(keepends=True)
reject('duplicate',f['compare_tsv'],raw+lines[1],rows);reject('missing',f['compare_tsv'],b''.join(lines[:-1]),rows)
for i,(field,v) in enumerate([('commit','0'*40),('time','2001-01-01T00:00:00Z'),('url','https://example.invalid/'),('on_main',None),('in_window',None),('since_previous',None)]):
 row=lines[1].decode().strip().split('\t');row[i]=v or (('new' if row[i]=='known' else 'known') if i==5 else str(1-int(row[i])));bad=lines[0]+('\t'.join(row)+'\n').encode()+b''.join(lines[2:]);reject(field,f['compare_tsv'],bad,rows)
reject('double ref',f['refs'],d['refs/'+day+'.tsv']+d['refs/'+day+'.tsv'].splitlines(keepends=True)[3]);read=lambda name:{'2026-12-30.md':(prior/'pilot.md').read_bytes(),'refs/2026-12-30.tsv':(prior/'refs-2026-12-30.tsv').read_bytes(),'refs/initial.tsv':(prior/'initial.tsv').read_bytes()}[name];f['check_pilot'](read);reject('wrong pilot',f['check_pilot'],lambda x:read(x)+(b'\n' if x.endswith('.md') else b''));reject('reversed time',f['windows'],prev,t)
keys=['%040x'%i for i in range(10,16)];testh=dict(zip(keys,[t-f['DAY'],t-f['DAY']+dt.timedelta(microseconds=1),t,t+dt.timedelta(microseconds=1),t-f['DAY']-dt.timedelta(days=1),t-f['DAY']-dt.timedelta(seconds=1)]));v=f['expected'](testh,{keys[1],keys[4]},{keys[2]},t);assert set(v)=={keys[i] for i in (0,1,2,5)} and [v[keys[i]][3:] for i in (0,1,2,5)]==[('0','0','new'),('0','1','known'),('1','1','new'),('0','0','new')];print('PASS 11 actual archived table mutations and six boundary cases')
# Same reader CLI, independent third-day fixture. No claims about real full-history reproduction.
T=f['timestamp']('2027-01-03T04:00:00Z');D='2027-01-03';P='2027-01-02';main=f['MAIN'];series=f['SERIES'];prefix=f['PREFIX'];delta=f['DAY']
with tempfile.TemporaryDirectory() as name:
 repo=pathlib.Path(name);env=dict(os.environ,GIT_AUTHOR_NAME='Fixture',GIT_COMMITTER_NAME='Fixture',GIT_AUTHOR_EMAIL='test@example.invalid',GIT_COMMITTER_EMAIL='test@example.invalid')
 def git(*args):return subprocess.check_output(['git','-C',name,*args],text=True,env=env).strip()
 git('init','-q','-b','main')
 def commit(at):
  env['GIT_AUTHOR_DATE']=env['GIT_COMMITTER_DATE']=f['z'](at);git('commit','--allow-empty','-q','-m','synthetic');return git('rev-parse','HEAD')
 a=commit(T-delta*4);b=commit(T-delta*2);c=commit(T);path=repo/prefix;(path/'refs').mkdir(parents=True);(path/'commits').mkdir()
 def ref(at,h):return '# observed_utc\t'+f['z'](at)+'\nref\tobject_sha\n'+main+'\t'+h+'\n'+series+'\t'+h+'\n'
 (path/'refs/initial.tsv').write_text(ref(T-delta*2,a))
 def report(day,previous,at,h):
  r=path/'refs'/(day+'.tsv');r.write_text(ref(at,h));prev=path/'refs'/previous;hist=f['history'](repo,[h]);before=f['history'](repo,f['refs'](prev.read_bytes())[1].values());rows=f['expected'](hist,before,hist,at);tab=path/'commits'/(day+'.tsv');tab.write_text(f['HEADER']+'\n'+''.join('\t'.join(row)+'\n' for row in rows.values()));marker=dict(status='complete',previous=previous,paper_ref=series,refs_sha256=f['digest'](r.read_bytes()),commits_sha256=f['digest'](tab.read_bytes()),previous_refs_sha256=f['digest'](prev.read_bytes()));md=path/(day+'.md');md.write_text(h+'\n[R](refs/'+day+'.tsv) [C](commits/'+day+'.tsv)\n<!-- X1-v1 '+json.dumps(marker)+' -->\n');return md,tab,marker
 report(P,'initial.tsv',T-delta,a);md,tab,m=report(D,P+'.tsv',T,c);original=md.read_text();rawtab=tab.read_bytes()
 def save():git('add','papers');return commit(T+dt.timedelta(minutes=1))
 def run(s,day):
  r=subprocess.run([sys.executable,'-I','-B',str(reader),str(repo),s,day],capture_output=True,text=True);return r.returncode,json.loads(r.stdout if r.returncode==0 else r.stderr)
 good=save();rc,obj=run(good,D);assert rc==0 and obj['status']=='verified_against_recorded_refs'
 def cli_reject(label,oid,day):
  rc,v=run(oid,day);assert rc==2 and v['status']=='unknown';rejects.append([label,v['reason']])
 cli_reject('same-day',good,'2026-12-30')
 for mode in ['changed-with-updated-hash','bad-digest','partial','wrong-previous']:
  mark=dict(m);tab.write_bytes(rawtab)
  if mode=='changed-with-updated-hash':
   tab.write_bytes(rawtab.replace(b'\tnew\n',b'\tknown\n',1));assert tab.read_bytes()!=rawtab;mark['commits_sha256']=f['digest'](tab.read_bytes())
  elif mode=='bad-digest':mark['refs_sha256']='a'*64
  elif mode=='partial':mark={'status':'partial'}
  else:mark['previous']='initial.tsv'
  md.write_text(original.split('<!-- X1-v1 ')[0]+'<!-- X1-v1 '+json.dumps(mark)+' -->\n');cli_reject(mode,save(),D)
 assert run(good,D)==(0,obj)
expected=[l.split('\t')[1:] for l in (root/'FAILURE_CASES.tsv').read_text().splitlines()[1:]];assert rejects==expected,(rejects,expected)
print('PASS 5 CLI cases on independent synthetic complete report, 16/16 exact expected errors')
for i,(a,b) in enumerate(rejects,1):print(i,a,b)
