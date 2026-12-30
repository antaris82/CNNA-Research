"""Replay a complete observation from immutable Git objects. Python 3.11+."""
from datetime import datetime, timedelta, timezone, date
from zoneinfo import ZoneInfo
import argparse, csv, hashlib, io, json, os, re, subprocess, sys
from pathlib import Path

PILOT = 'bbeeba2b3ba08aa85af945356c761bd6c27bf7da'
PILOT_FILES = {'2026-12-30.md': '181baaa8bb39992ca7bf60362a783a85b77e6f09b1120dd4af8719d6b5310e46', 'refs/2026-12-30.tsv': 'a9750a5ed3978014a692141ff5dd5e54670111cfca2d50f9c5f28483421ba0cd', 'refs/initial.tsv': '9b88506a47b9615b02d3b691f01a02f71943c4d7853c4420efc73faa3b8fd51b'}
SERIES = 'refs/heads/evidence/chatgpt/series-s1-7ccf5859'
MAIN = 'refs/heads/main'
CONTROL = 'refs/heads/publication/control'
ARCHIVE = 'refs/heads/reports/papers-daily'
PREFIX = 'papers/reports/'
URL = 'https://github.com/antaris82/CNNA-Research/commit/'
HEADER = 'sha\tcommitted_utc\turl\ton_main\tin_window\tsince_previous'
BERLIN = ZoneInfo('Europe/Berlin')
DAY = timedelta(days=1)

def check(test, why):
    if not test:
        raise ValueError(why)

def sha(x):
    check(re.fullmatch('[0-9a-f]{40}', x), 'full lowercase Git SHA required')
    return x

def timestamp(s):
    check(re.fullmatch(r'\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d{1,6})?Z',s), 'UTC time required')
    return datetime.fromisoformat(s)

def z(d):
    return d.astimezone(timezone.utc).isoformat().replace('+00:00','Z')

def digest(b):
    return hashlib.sha256(b).hexdigest()

def refs(raw):
    lines = raw.decode().splitlines()
    check(len(lines)>2 and lines[0].startswith('# observed_utc\t') and lines[1]=='ref\tobject_sha','ref file header')
    t = timestamp(lines[0].split('\t',1)[1])
    out = {}
    for line in lines[2:]:
        r,oid = line.split('\t')
        check(r.startswith(('refs/heads/','refs/tags/')) and r!=ARCHIVE and r not in out, 'bad or duplicate ref')
        out[r] = sha(oid)
    check(MAIN in out, 'main missing')
    return t,out

def changes(old,now):
    return dict(added=len(now.keys()-old.keys()),removed=len(old.keys()-now.keys()),
                moved=sum(old[k]!=now[k] for k in old.keys() & now.keys()))

def windows(t,prev):
    check(prev<t, 'comparison must be earlier')
    delta=(t-prev-DAY)/timedelta(seconds=1)
    return dict(interval_seconds=(t-prev).total_seconds(),gap_seconds=max(0,delta),overlap_seconds=max(0,-delta))

def expected(hist,old,main,t):
    rows = {}
    for h,c in hist.items():
        inside = t-DAY < c <= t
        new = h not in old
        if inside or (new and c <= t-DAY):
            rows[h] = (h,z(c),URL+h,str(int(h in main)),str(int(inside)),'new' if new else 'known')
    return rows

def compare_tsv(raw,rows):
    data = csv.reader(io.StringIO(raw.decode()),delimiter='\t',strict=True)
    check(next(data,None)==HEADER.split('\t'),'commit header')
    seen=set()
    for row in data:
        check(len(row)==6 and row[0] not in seen,'duplicate or malformed commit')
        check(tuple(row)==rows.get(row[0]),'unexpected SHA, time, URL or flag')
        seen.add(row[0])
    check(seen==rows.keys(), 'incomplete commit list')

def report_header(md,day,previous,current,read):
    bits=re.findall(r'^<!-- X1-v1 (.+) -->$',md,re.M)
    check(len(bits)==1 and md.count('<!-- X1-')==1,'one observation marker required')
    def fields(pairs):
        check(len(pairs)==len(dict(pairs)), 'duplicate metadata key')
        return dict(pairs)
    m=json.loads(bits[0],object_pairs_hook=fields)
    check(isinstance(m,dict),'metadata must be an object')
    check(m.get('status')=='complete' and m.get('previous')==previous,'incomplete report or wrong baseline')
    paper=m.get('paper_ref')
    check(isinstance(paper,str) and paper in current and paper not in (MAIN,CONTROL) and paper.startswith('refs/heads/'), 'unresolved paper branch')
    for key in [MAIN,paper,CONTROL]:
        if key in current:
            check(current[key] in md,'missing pinned tip')
    for group in ('refs','commits'):
        check(']('+group+'/'+day+'.tsv)' in md,'missing linked table')
        check(m.get(group+'_sha256')==digest(read(group+'/'+day+'.tsv')), 'table fingerprint mismatch')
    check(m.get('previous_refs_sha256')==digest(read('refs/'+previous)),'baseline fingerprint mismatch')
    return paper

def check_pilot(read):
    for rel,h in PILOT_FILES.items():
        check(digest(read(rel))==h,'pilot bytes differ from the immutable archive')

def git(root,*args,stdin=None):
    e=dict(os.environ,GIT_NO_REPLACE_OBJECTS='1',GIT_NO_LAZY_FETCH='1')
    p=subprocess.run(['git','-C',str(root),*args],input=stdin,stdout=subprocess.PIPE,stderr=subprocess.PIPE,env=e)
    check(p.returncode==0, 'unavailable or invalid Git object, history or path')
    return p.stdout

def history(root,tips):
    raw=git(root,'rev-list','--timestamp','--stdin',
            stdin=''.join(sha(h)+'^{commit}\n' for h in sorted(set(tips))).encode())
    out={}
    for line in raw.decode().splitlines():
        stamp,h=line.split()
        out[sha(h)]=datetime.fromtimestamp(int(stamp),timezone.utc)
    return out

def snapshot(root,revision,day):
    datekey=date.fromisoformat(day)
    check(day==datekey.isoformat(),'date format')
    if day=='2026-12-30':check(revision==PILOT,'use the original pilot commit')
    check(git(root,'rev-parse','--is-shallow-repository').strip()==b'false','shallow history')
    check(git(root,'cat-file','-t',sha(revision)).strip()==b'commit','archive commit required')
    fingerprints={}
    cache={}
    def read(rel):
        if rel in cache: return cache[rel]
        raw=git(root,'show',revision+':'+PREFIX+rel)
        fingerprints[rel]=digest(raw)
        cache[rel]=raw
        return raw
    md=read(day+'.md').decode()
    t,now=refs(read('refs/'+day+'.tsv'))
    check(t.astimezone(BERLIN).date()==datekey,'wrong Berlin date')
    paths=git(root,'ls-tree','--name-only',revision+':'+PREFIX+'refs').decode().splitlines()
    prior=[]
    for f in paths:
        check(f=='initial.tsv' or re.fullmatch(r'\d{4}-\d\d-\d\d\.tsv',f),'unknown snapshot name')
        if f=='initial.tsv' or date.fromisoformat(f[:-4]) < datekey:
            prior.append(f)
    check('initial.tsv' in prior,'no initial inventory')
    previous=max(prior,key=lambda f: '' if f=='initial.tsv' else f)
    prev,old=refs(read('refs/'+previous))
    if previous!='initial.tsv':
        check(prev.astimezone(BERLIN).date().isoformat()==previous[:-4],'previous date mismatch')
    elapsed=windows(t,prev)
    if previous=='initial.tsv':
        elapsed.update(gap_seconds=None,overlap_seconds=None)
    pilot=day=='2026-12-30' and revision==PILOT
    if pilot: check_pilot(read)
    paper=SERIES if pilot else report_header(md,day,previous,now,read)
    previous_input=None
    if previous!='initial.tsv':
        earlier=max((f for f in prior if f!=previous),key=lambda f: '' if f=='initial.tsv' else f)
        if previous=='2026-12-30.tsv':
            check(earlier=='initial.tsv','pilot must follow initial inventory')
            check_pilot(read)
        else:
            prevday=previous[:-4]
            report_header(read(prevday+'.md').decode(),prevday,earlier,old,read)
            pt,previous_input=refs(read('refs/'+earlier))
            check(pt<prev,'earlier snapshot time')
            if earlier!='initial.tsv':
                check(pt.astimezone(BERLIN).date().isoformat()==earlier[:-4],'earlier date mismatch')

    hist=history(root,now.values())
    before=history(root,old.values()) if old!=now else hist
    if previous_input is not None:
        older=history(root,previous_input.values())
        last_rows=expected(before,older,history(root,[old[MAIN]]),prev)
        compare_tsv(read('commits/'+previous),last_rows)
    def on(r):
        return history(root,[now[r]]) if r in now else None
    main=on(MAIN)
    rows=expected(hist,before,main,t)
    window={h for h,r in rows.items() if r[4]=='1'}
    if pilot:
        details=md.split('<details>')[1].split('</details>')[0]
        ids=re.findall(re.escape(URL)+r'([0-9a-f]{40})\)',details)
        check(len(ids)==len(window) and set(ids)==window,'pilot list')
        head=set(re.findall(re.escape(URL)+r'([0-9a-f]{40})\)',details.split('**Paperserie')[0]))
        check(head==window & main.keys(), 'pilot main group')
        check(all(now[k] in md for k in (MAIN,paper,CONTROL)), 'pilot tips')
    else:
        compare_tsv(read('commits/'+day+'.tsv'),rows)
    old_main=history(root,[old[MAIN]])
    def count(r):
        return len(window & on(r).keys()) if r in now else None
    return dict(schema='X1-v1',status='verified_against_recorded_refs',archive=revision,source_sha256=fingerprints,
        format='inline-pilot' if pilot else 'tsv',day_berlin=day,end_utc=z(t),start_exclusive_utc=z(t-DAY),
        previous=previous,previous_utc=z(prev),comparison=elapsed,ref_changes=changes(old,now),
        heads=sum(k.startswith('refs/heads/') for k in now),tags=sum(k.startswith('refs/tags/') for k in now),
        main=now[MAIN],papers=now[paper],control=now.get(CONTROL),reachable=len(hist),
        commits_in_window=len(window),on_main=len(window & main.keys()),on_papers=count(paper),on_control=count(CONTROL),
        new_in_window=len(window-before.keys()),older_new=len(rows)-len(window),
        newly_reachable_on_main_older=sum(c<=t-DAY and h not in old_main for h,c in main.items()),
        future_committer_times_excluded=sum(c>t for c in hist.values()),
        window_set_sha256=digest(''.join(h+'\n' for h in sorted(window)).encode()))

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('repository',type=Path)
    a.add_argument('archive')
    a.add_argument('day')
    opts=a.parse_args()
    try:
        result=snapshot(opts.repository,opts.archive,opts.day)
    except (ValueError, KeyError, IndexError, OSError, csv.Error, OverflowError) as err:
        print(json.dumps(dict(status='unknown',reason=str(err))),file=sys.stderr)
        sys.exit(2)
    print(json.dumps(result,sort_keys=True,indent=2))
