"""Reproduce the Y.1 case study offline with Python 3.11+. Details in README.md."""
from pathlib import Path
import argparse, csv, hashlib, json, statistics, re, math
from collections import Counter
from datetime import datetime
root = Path(__file__).resolve().parent
inp = root/'inputs'
base = "1f91a2127cb34fcc04724cb8ab4554310972d50e"
ctrl = "17da75d5bac2d36a994e74e15ed63b29cdd24469"
earlier = "af3f417520fc917c10cacae2a82aced3ee67f3ae"
dot = "2b25ee66cfb30340a287a24de12fa5750b755529"
def check(ok, reason):
    if not ok: raise ValueError(reason)
def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()
def project(state, prior, configs):
    check(sha(state)=='7fc6e93b73d973afbefd985734d6a34a32977c954623caf46837444c74ae2033','control bytes')
    check(sha(prior)=='156752e4a77bb1e257956f416e94607dc1ca15eb5add520dfd57311a0714c329','control 1299 bytes')
    s, p = [json.loads(f.read_text('utf-8')) for f in (state,prior)]
    check(p['history']==s['history'][:-1] and s['generation']==1300 and p['generation']==1299,'history prefix')
    out = dict(control=ctrl,prior=earlier,code=base,other_inputs=dot,prior_n=len(p['history']),history=[],maintenance=[],migrations=[])
    for h in s['history']:
        b,g=h['batch'],h.get('gate',{})
        row={k:b[k] for k in ('id','mode','base','tip','created_utc')}
        row.update(utc=h['utc'],outcome=h['outcome'],gate=g.get('status'),
            requests=[[x['actor'],x['ref'].rsplit('/',1)[1],x['envelope']] for x in b['items']])
        if h['outcome']=='published':check((b['base'],b['tip'])==(g['base'],g['target']),'inconsistent receipt')
        out['history'].append(row)
    for m in s['maintenance']:
        out['maintenance'].append({k:m[k] for k in ['utc','resumed_utc','resumed_main']})
    out['successors']=[[r['ref'].split('/')[-1],r['successor'].split('/')[-1]] for r in s['retired']]
    for i in range(26,30):
        n='%04d'%i
        conf=json.loads((configs/(n+'.json')).read_text())
        d=configs/n
        for f in ['RUN.json','environment.tsv']:
            check(sha(d/f)==conf['evidence'][f],f)
        log=json.loads((d/'RUN.json').read_text())
        check(log['source_commit']==conf['host_commit'],'host')
        with (d/'environment.tsv').open(encoding='utf-8') as stream:
            rows=csv.DictReader(stream,delimiter='\t')
            added=Counter(x['module'] for x in rows if x['record']=='C' and x['module'] in conf['modules'])
        out['migrations'].append(dict(sequence=n,modules=sorted(conf['modules']),counts=added,
              evidence={f:conf['evidence'][f] for f in ['RUN.json','environment.tsv']},
              exits={k:v for k,v in log.items() if k.endswith('_exit')},host=conf['host_commit']))
    return out
def elapsed(h):
    return (datetime.fromisoformat(h['utc'])-datetime.fromisoformat(h['created_utc'])).total_seconds()
def group(rows):
    a=sorted(elapsed(h) for h in rows)
    check(a[0]>=0,'negative duration')
    req=[r for h in rows for r in h['requests']]
    check(len(set(x[1] for x in req))==len(req),'duplicate published request')
    return dict(batches=len(rows),items=len(req),actors=Counter(r[0] for r in req),
        size=Counter(str(len(h['requests'])) for h in rows),
        actors_per_batch=Counter(str(len(set(r[0] for r in h['requests']))) for h in rows),
        median_s=round(statistics.median(a),3),p90_s=round(a[math.ceil(9*len(a)/10)-1],3),
        max_s=round(max(a),3))
def analyze(s):
    h=s['history']
    check(h[-1]['tip']==base and len(set(b['id'] for b in h))==len(h),'keys')
    accepted=[b for b in h if b['outcome']=='published']
    bad=[b for b in h if b['outcome']=='aborted']
    check(len(bad)==1 and len(accepted)+len(bad)==len(h),'unexpected outcome')
    for b in accepted:
        check(b['gate']==dict(full='STATIC_PASS_ONLY',events='EVENT_ONLY_PASS')[b['mode']],'gate tag')
    retry=[b for b in accepted if b['requests']==bad[0]['requests']]
    check(len(retry)==1 and retry[0]['utc']>bad[0]['utc'],'identical request after abort')
    allrefs={i[1] for r in accepted for i in r['requests']}
    edges=dict(s['successors'])
    check(len(edges)==len(s['successors']),'nonunique successor')
    def hops(key):
        seen=set()
        while key in edges:
            check(key not in seen,'successor cycle')
            seen.add(key)
            key=edges[key]
        return len(seen), key in allrefs
    initial=set(edges)-set(edges.values())
    migrations={m['sequence']:[len(m['modules']),sum(m['counts'].values())] for m in s['migrations']}
    check(all(set(m['exits'].values())=={0} for m in s['migrations']),'host exit code')
    check(len({x for m in s['migrations'] for x in m['modules']})==sum(a for a,b in migrations.values()),'duplicate module')
    return dict(start=h[0]['utc'],end=h[-1]['utc'],all_batches=len(h),outcomes=Counter(r['outcome'] for r in h),
        gates=Counter(b['gate'] for b in accepted),published=group(accepted),
        by_mode={k:group([b for b in accepted if b['mode']==k]) for k in ('events','full')},
        earlier=group([b for b in h[:s['prior_n']] if b['outcome']=='published']),
        aborted=bad[0]['id'],retry=retry[0]['id'],retry_gap_s=round((datetime.fromisoformat(retry[0]['utc'])-datetime.fromisoformat(bad[0]['utc'])).total_seconds(),3),
        by_day={day:group([b for b in accepted if b['utc'][:10]==day]) for day in sorted({r['utc'][:10] for r in accepted})},
        retired=len(edges),successor_roots=len(initial),published_terminals=sum(hops(k)[1] for k in initial),
        distinct_published_terminals=len((set(edges.values())-set(edges))&allrefs),longest_chain=max(hops(k)[0] for k in initial),
        maintenance=len(s['maintenance']),migrations=migrations)
def coverage(papers):
    inv=inp/'path_inventory.tsv'
    check(sha(inv)=='220de92ca79b54c586a252e857644e5941e6b72a45b5b1a30440d6c3328ec1ad','inventory')
    with inv.open(encoding='utf-8') as f: rows=list(csv.DictReader(f,delimiter='\t'))
    pathset={r['path'] for r in rows}
    check(len(pathset)==len(rows),'duplicate path')
    pat=re.compile(r'https://github\.com/antaris82/CNNA-Research/blob/([0-9a-f]{40})/([^{}\s]+?\.lean)(?:\\?#L(\d+)(?:-L(\d+))?)?')
    with (inp/'sources.tsv').open(encoding='utf-8') as fp:
        spec=list(csv.DictReader(fp,delimiter='\t'))
    files=[papers/r['path'] for r in spec]
    for f,r in zip(files,spec):check(sha(f)==r['sha256'],f.name+' differs from selected source')
    check(len(files)==14,'point --papers at the fourteen S1 TeX sources')
    links=[]; by_paper={}
    for f in files:
        text=f.read_text('utf-8')
        use=[(rev,p,start,end or start) for rev,p,start,end in pat.findall(text)]
        check(len(use)==len(re.findall(r'https://[^\s{}]+\.lean',text)),f.name+' non-pinned source')
        links+=use
        by_paper[f.name]=dict(sha256=sha(f),links=len(use),targets=len(set(use)))
    paths={a[1] for a in links}
    check(paths=={r['path'] for r in rows if r['directly_cited']=='1'},'paths changed')
    counts={c:[sum(r['path'] in paths for r in rows if r['category']==c),sum(r['category']==c for r in rows)]
            for c in ['native_configured','comparison_configured','other_main_lean_path']}
    check(sum(v[1] for v in counts.values())==6219,'inventory scope')
    return dict(occurrences=len(links),targets=len(set(links)),commits=len({x[0] for x in links}),
        pinned_files=len({x[:2] for x in links}),paths=len(paths),breakdown=counts,other_revisions=len(paths)-sum(v[0] for v in counts.values()),
        papers=by_paper)
if __name__=='__main__':
    args=argparse.ArgumentParser()
    args.add_argument('--check-originals',nargs=3,metavar=('STATE1300','STATE1299','CONFIG_DIR'),type=Path)
    args.add_argument('--papers',type=Path,default=(root.parent.parent/'S1' if (root.parent.parent/'S1').is_dir() else root.parents[3]/'papers'))
    opt=args.parse_args()
    state=json.loads((inp/'observations.json').read_text())
    if opt.check_originals:
        check(state==project(*opt.check_originals),'projection mismatch')
    print(json.dumps(dict(queue=analyze(state),coverage=coverage(opt.papers)),indent=2,sort_keys=True))
