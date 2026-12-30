from pathlib import Path
import json,os,subprocess as sp,sys,runpy,hashlib,copy,datetime as dt
from zoneinfo import ZoneInfo
wd=Path(__file__).parent.resolve()
os.chdir(wd)
R=Path(os.environ['R'])
def git(*args,data=None):
    return sp.check_output(['git','-C',R,*args],input=data)
def digest(b):return hashlib.sha256(b).hexdigest()
rev='86df2c55a26c03a63b69128bd692952b0ee03d53'
def verify_pin():
    assert sys.flags.isolated==1 and sys.dont_write_bytecode
    assert git('rev-parse',rev+'^{commit}').decode().strip()==rev
    assert Path('observe.py').read_bytes()==git('show',rev+':papers/X.1/Daily/observe.py')
    assert digest(Path('observe.py').read_bytes())=='d6b7a5727a8e934a76d3f3730b5d4fdab8f725155fe84c6a1d05747830fb0624'
verify_pin()
f=runpy.run_path(str(wd/'observe.py'),run_name='x1_verified')
s=json.loads(Path('stats.json').read_text())
pilot=json.loads(Path('pilot.json').read_text())
arc=pilot['archive']
read=lambda path:git('show',arc+':papers/reports/'+path)
f['check_pilot'](read)
today='2026-12-30'
load=lambda typ:Path('trial',typ,today+'.tsv').read_bytes()
t,now=f['refs'](load('refs'))
prev,old=f['refs'](read('refs/'+today+'.tsv'))
hist=f['history'](R,now.values())
before=f['history'](R,old.values())
h=lambda key,refs=now:f['history'](R,[refs[f[key]]])
main=h('MAIN')
rows=f['expected'](hist,before,main,t)
raw=load('commits')
f['compare_tsv'](raw,rows)
W={k for k,v in rows.items() if v[4]=='1'}
chg=f['changes'](old,now)
windows=f['windows'](t,prev)
out=dict(refs=len(now),reachable=len(hist),previous_reachable=len(before),new=len(W-before.keys()),old=len(W&before.keys()),window=len(W),new_older=len(rows)-len(W),future=sum(d>t for d in hist.values()),old_to_main=None)
oldmain=h('MAIN',old)
out['old_to_main']=sum(d<=t-f['DAY'] for k,d in main.items() if k not in oldmain)
assert [out[k] for k in out]==[s[x] for x in ('heads','reachable','before','new','known','window','older_new','future')]+[s['by_branch'][f['MAIN']][3]]
assert windows==dict(interval_seconds=s['elapsed_s'],gap_seconds=0,overlap_seconds=s['overlap_s'])
assert all(chg[k]==s['changes'].get(k,0) for k in chg)
assert all(s['by_branch'][f[k]][0]==len(W&h(k).keys()) for k in ['MAIN','SERIES','CONTROL'])
assert digest(''.join(i+'\n' for i in sorted(W)).encode())==s['window_sha256']
assert W==set(Path('window').read_text().splitlines())
assert {k for k,v in rows.items() if v[-1]=='new'}==set(Path('new').read_text().splitlines())
neg=[]
def reject(label,fn,*args):
    try:fn(*args)
    except ValueError as ex:neg.append([label,str(ex)])
    else:raise AssertionError(label)
lines=raw.splitlines(keepends=True)
reject('duplicate',f['compare_tsv'],raw+lines[1],rows)
reject('missing',f['compare_tsv'],b''.join(lines[:-1]),rows)
for i,(field,v) in enumerate([('commit','0'*40),('time','2001-01-01T00:00:00Z'),('url','https://example.invalid/'),('on_main',None),('in_window',None),('since_previous',None)]):
    row=lines[1].decode().strip().split('\t')
    row[i]=v or (('new' if row[i]=='known' else 'known') if i==5 else str(1-int(row[i])))
    bad=lines[0]+('\t'.join(row)+'\n').encode()+b''.join(lines[2:])
    reject(field,f['compare_tsv'],bad,rows)
reject('double ref',f['refs'],load('refs')+load('refs').splitlines(keepends=True)[3])
reject('wrong pilot',f['check_pilot'],lambda x: read(x)+(b'\n' if x.endswith('.md') else b''))
reject('reversed time',f['windows'],prev,t)
# Explicit second and microsecond boundaries, backdated new commit, known old commit and future.
keys=['%040x'%i for i in range(10,16)]
testh=dict(zip(keys,[t-f['DAY'],t-f['DAY']+dt.timedelta(microseconds=1),t,t+dt.timedelta(microseconds=1),t-f['DAY']-dt.timedelta(days=1),t-f['DAY']-dt.timedelta(seconds=1)]))
v=f['expected'](testh,{keys[1],keys[4]},{keys[2]},t)
assert set(v)=={keys[i] for i in (0,1,2,5)}
assert [v[keys[i]][3:] for i in (0,1,2,5)]==[('0','0','new'),('0','1','known'),('1','1','new'),('0','0','new')]
print('PASS real tables independent reader',out,chg,windows)
print('PASS',len(neg),'rejections and 6 boundary cases')
Path('crosscheck.json').write_text(json.dumps({'observations':out,'ref_delta':chg,'interval':windows,'rejected':neg},indent=2)+'\n')

