import subprocess,hashlib,re,sys
H,O=sys.argv[1:3]
def g(s):
    r=subprocess.run(['git','show',s],capture_output=True); return r.stdout if r.returncode==0 else None
reg=[l.split('\t') for l in g(H+':papers/SERIES.tsv').decode().split('\n')]
cur=[c for c in reg if 'review' in c]
print(len(cur),'aktuelle Paare')
bad=0;tex={}
for c in cur:
    for p,h in((c[5],c[6]),(c[11],c[7])):
        b=g(f'{H}:papers/{p}'); ok=b is not None and hashlib.sha256(b).hexdigest()==h
        if not ok: bad+=1; print('BAD',p)
        if p.endswith('.tex'): tex[c[0]]=b.decode()
        open('/home/claude/r14/'+p.split('/')[1],'wb').write(b)
print('hash bad',bad,{c[0]:c[2] for c in cur})
for e in('tex','pdf'):
    b=g(f'{H}:papers/Y.1/CNNA_Y1R4_EN.{e}'); open(f'/home/claude/r14/CNNA_Y1R4_EN.{e}','wb').write(b)
    h=hashlib.sha256(b).hexdigest(); print('Y1',e,h in g(H+':evidence/chatgpt/series-compatibility-52481c1f/MANIFEST.tsv').decode())
tex['Y.1']=g(f'{H}:papers/Y.1/CNNA_Y1R4_EN.tex').decode()
occ=0;tg=set();paths=set();cache={};miss=[]
for k,t in tex.items():
    t=t.replace('\\#','#').replace('\\_','_')
    m={a:b for a,b in re.findall(r'\\newcommand\{?\\(\w+)\}?\{(https://github.com/antaris82/CNNA-Research[^}]*|[0-9a-f]{40})\}',t)}
    for _ in range(3):
        for a,b in sorted(m.items(),key=lambda z:-len(z[0])): t=re.sub(r'\\'+a+r'(?![a-zA-Z])',lambda _:b,t)
    for r,p,f in re.findall(r'CNNA-Research/blob/([0-9a-f]{40})/([^}#\\\s]+)(#L[\d\-L]+)?',t):
        key=r+':'+p
        if key not in cache:
            b=g(key); cache[key]=None if b is None else b.count(b'\n')+1
        n=cache[key]; ls=[int(x) for x in re.findall(r'\d+',f)]
        if n is None or (ls and (max(ls)>n or ls!=sorted(ls))): miss.append((k,key,f))
        if p.endswith('.lean') and k!='Y.1': occ+=1; tg.add((r,p,f)); paths.add(p)
tree=set(subprocess.run(['git','ls-tree','-r','--name-only','1f91a2127cb34fcc04724cb8ab4554310972d50e'],capture_output=True,text=True).stdout.split('\n'))
print('Lean occ',occ,'targets',len(tg),'paths',len(paths),'in',len(paths&tree),'out',len(paths-tree),'dateien',len(cache),'defekt',miss[:5])
