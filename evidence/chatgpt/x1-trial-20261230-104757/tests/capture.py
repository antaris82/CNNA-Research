from pathlib import Path
import os,subprocess as sp,sys,json,hashlib,hmac,re,csv,io,collections
from datetime import datetime,timezone,timedelta
from zoneinfo import ZoneInfo
wd=Path(__file__).parent
os.chdir(wd)
base=Path('trial')
base.mkdir(exist_ok=True)
repo=Path(os.environ['R'])
def git(*args,data=None):
    return sp.check_output(['git','-C',repo,*args],input=data)
def dig(b):return hashlib.sha256(b).hexdigest()
def get(s):
    return Path(s).read_text().strip()
def table(name,lines):
    p=base/name
    p.parent.mkdir(parents=True,exist_ok=True)
    p.write_bytes((''.join('\t'.join(row)+'\n' for row in lines)).encode('utf-8'))
    return dig(p.read_bytes())
def z(d):
    return d.isoformat().replace('+00:00','Z')
raw=Path('a').read_bytes()
assert raw==Path('b').read_bytes()
src=[l.split('\t') for l in raw.decode().splitlines()]
live={r:h for h,r in src}
assert len(src)==len(live)
assert not any(k.startswith('refs/tags/') for k in live)
assert all(re.fullmatch(r'refs/heads/[^@\s]+',k) for k in live)
assert {('refs/heads/'+k.removeprefix('refs/remotes/origin/')):v for k,v in [s.split() for s in git('for-each-ref','--format=%(refname) %(objectname)','refs/remotes/origin/').decode().splitlines()]}==live
archive=live.pop('refs/heads/reports/papers-daily')
pilot=json.loads(get('pilot.json'))
assert archive==pilot['archive']
prior=Path('baseline').read_bytes()
assert prior==git('show',archive+':papers/reports/refs/2026-12-30.tsv')
oldlines=prior.decode().splitlines()
prev=datetime.fromisoformat(oldlines[0].split('\t')[1])
assert oldlines[1]=='ref\tobject_sha'
old=dict(s.split('\t') for s in oldlines[2:])
assert len(old)==len(oldlines)-2
t=datetime.fromisoformat(get('T'))
delta=timedelta(days=1)
assert (t-prev)<delta and t>prev
day=t.astimezone(ZoneInfo('Europe/Berlin')).date().isoformat()
assert day=='2026-12-30'
main='refs/heads/main'
paper='refs/heads/evidence/chatgpt/series-s1-7ccf5859'
control='refs/heads/publication/control'
assert live[main]=='a63740334ef141ccc813a6149a1b44d1bad835fb'
assert live[paper]=='3aff4e7fa449e3f7ec472530beaca3a37aa12909'
assert live[control]=='ecd4b4a802526d41493015f35b3cd9d2abe31f89'
refh=table('refs/'+day+'.tsv',[('# observed_utc',z(t)),('ref','object_sha')]+sorted(live.items()))
ch=[('ref','change','old_sha','new_sha')]
for r in sorted(set(old)|set(live)):
    a=old.get(r,'')
    b=live.get(r,'')
    if a!=b:ch.append((r,'added' if not a else 'removed' if not b else 'moved',a,b))
chh=table('changes/'+day+'.tsv',ch)
# Walk the raw parent graph independently of the reader's rev-list.
p=sp.Popen(['git','-C',repo,'cat-file','--batch'],stdin=sp.PIPE,stdout=sp.PIPE)
commits={};parents={};tree={}
def walk(tips):
    seen=set()
    todo=set(tips)
    while todo:
        h=todo.pop()
        if h in seen:continue
        if h not in commits:
            p.stdin.write(h.encode()+b'\n');p.stdin.flush()
            oh,k,sz=p.stdout.readline().split()
            assert k==b'commit' and oh.decode()==h
            data=p.stdout.read(int(sz))
            assert p.stdout.read(1)==b'\n'
            assert hashlib.sha1(k+b' '+sz+b'\0'+data).hexdigest()==h
            hdr=data.split(b'\n\n',1)[0].split(b'\n')
            parents[h]=[l[7:].decode() for l in hdr if l.startswith(b'parent ')]
            tree[h]=hdr[0][5:].decode()
            ts,=[l.rsplit(b' ',2)[-2] for l in hdr if l.startswith(b'committer ')]
            commits[h]=datetime.fromtimestamp(int(ts),timezone.utc)
        seen.add(h)
        todo.update(parents[h])
    return seen
before=walk(old.values());current=walk(live.values())
sub={r:walk([live[r]]) for r in (main,paper,control)}
om=walk([old[main]])
op=walk([old[paper]])
oc=walk([old[control]])
p.stdin.close()
assert p.wait()==0
window={h for h in current if t-delta<commits[h]<=t}
recent={h for h in before if prev-delta<commits[h]<=prev}
assert len(recent)==pilot['commits_in_window']
def fp(S):return dig(''.join(h+'\n' for h in sorted(S)).encode())
assert fp(recent)==pilot['window_set_sha256']
assert archive not in current
extra={h for h in current-before if commits[h]<=t-delta}
future={h for h in current if commits[h]>t}
def order(H):return sorted(H,key=lambda h:(commits[h],h))
url='https://github.com/antaris82/CNNA-Research/commit/'
rows=[('sha','committed_utc','url','on_main','in_window','since_previous')]+[(h,z(commits[h]),url+h,str(int(h in sub[main])),str(int(h in window)),'known' if h in before else 'new') for h in order(window|extra)]
comh=table('commits/'+day+'.tsv',rows)
stats=dict(t=z(t),start=z(t-delta),previous=z(prev),elapsed_s=(t-prev).total_seconds(),overlap_s=(prev-t+delta).total_seconds(),heads=len(live),tags=0,changes=collections.Counter(r[1] for r in ch[1:]),reachable=len(current),before=len(before),common=len(before&current),lost=len(before-current),window=len(window),new=len(window-before),known=len(window&before),in_both=len(window&recent),old_only=len(recent-window),added_vs_window=len(window-recent),older_new=len(extra),future=len(future),by_branch={r:[len(H&window),len(H&window-before),len((H&window)-O),len(H-O-window-future),len(O-H)] for (r,H),O in zip(sub.items(),(om,op,oc))},new_previously_dated=len({h for h in window-before if commits[h]<=prev}),merges=sum(len(parents[h])>=2 for h in window),window_sha256=fp(window),changes_sha256=chh,archive=archive)
marker=dict(status='complete',previous='2026-12-30.tsv',paper_ref=paper,refs_sha256=refh,commits_sha256=comh,previous_refs_sha256=dig(prior))
Path('marker').write_text('<!-- X1-v1 '+json.dumps(marker,separators=(',',':'))+' -->\n')
Path('stats.json').write_text(json.dumps(stats,indent=2)+'\n')
Path('new').write_text('\n'.join(order(window-before|extra))+'\n')
Path('main').write_text('\n'.join(order(window&sub[main]))+'\n')
Path('main-old').write_text('\n'.join(order(sub[main]-om-window-future)))
Path('plist').write_text('\n'.join(order(sub[paper]-op))+'\n')
Path('window').write_text('\n'.join(order(window))+'\n')
print(json.dumps(stats,indent=1))

