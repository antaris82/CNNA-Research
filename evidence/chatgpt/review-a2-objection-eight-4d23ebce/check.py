"""Replay editorial, source and PDF checks. No network or Lean build."""
import argparse, csv, hashlib, io, json, os, re, subprocess, sys, unicodedata
from pathlib import Path
from collections import Counter, defaultdict
from urllib.parse import unquote, urlsplit
import fitz
if not __debug__:
    sys.exit('Run without -O')
folder=Path(__file__).resolve().parent
root=folder.parents[2]
parser=argparse.ArgumentParser()
parser.add_argument('--repo', default=str(root))
parser.add_argument('--write',action='store_true')
args=parser.parse_args()
base="4d23ebce85ae8aa76ef290beda3f8579b96df40a"
pair="f2fd9cd23aea11ae4a061453652141b1d20b2041"
previous=root/"evidence/chatgpt/terminology-review-d238d923"
main="40c2757fc3e921d40d0b840970ca758d86689f31"
vote="9b6b12cbea369e9c43a09245d0540e1c476b9504:evidence/chatgpt/s1-terminology-vote-d238d923/"
prefix="https://github.com/antaris82/"
branch="evidence/chatgpt/series-s1-7ccf5859"
def git(*a,repo=args.repo):
    return subprocess.check_output(['git','-C',repo,*a])
def rows(name):
    return list(csv.DictReader(io.StringIO(git('show',vote+name+'.tsv').decode()),delimiter='\t'))
def sha(data):
    return hashlib.sha256(data).hexdigest()
def save(name, lines):
    path=folder/name
    text=''.join('\t'.join(map(str,row))+'\n' for row in lines)
    if args.write:
        path.write_text(text,encoding='utf-8')
    assert path.read_bytes()==text.encode(),name
def norm(p):
    return ' '.join(p.get_text().split())
def visible(t):
    return re.sub(r'(?:https?://|\\repo/)[^}\s]+','',t)
def inspect(k,z,b,t):
    titles=z.get_toc()
    home,=[p for _,title,p in titles if title=='Contents']
    toc=[(l,p) for l,title,p in titles if title!='Contents']
    assert toc==[(1 if typ=='section' else 2,p) for typ,_,p in b['sections']],k
    assert all(1<=n<=len(z) for _,_,n in titles)
    target=[n for l,n in toc if k!='X.1' or l==1]
    names=z.resolve_names()
    for label,pg,dest in b['labels']:assert names[dest]['page']==pg-1,(k,label,pg,dest)
    internal=words=0
    uris=[]
    printed=[]
    for i,pg in enumerate(z,1):
        links=pg.get_links()
        inside=[a for a in links if 'uri' not in a]
        uris.extend(a['uri'] for a in links if 'uri' in a)
        internal+=len(inside)
        ret,=[a for a in inside if a.get('nameddest')=='cnna-contents']
        assert ret['page']==home-1
        for a in inside:
            assert 0<=a.get('page',-1)<len(z) and names[a['nameddest']]['page']==a['page'],(k,i,a)
        w=pg.get_text('words')
        words+=len(w)
        assert all(0<=x0<=x1<=pg.rect.width and 0<=y0<=y1<=pg.rect.height for x0,y0,x1,y1,*_ in w),(k,i,'crop')
        assert '??' not in norm(pg) and any(t==str(i) and y>760 for x,y,_,_,t,*_ in w),(k,i,'number')
        if i>=home and len(printed)<len(target):
            col=[a for a in inside if a['nameddest']!='cnna-contents']
            for a in col:
                r=a['from']
                if r.x0<490:continue
                nums=[int(s) for x,y,X,Y,s,*_ in w if s.isdigit() and (x+X)/2>=r.x0-2 and (x+X)/2<=r.x1+2 and r.y0-1<=(y+Y)/2<=r.y1+1]
                assert a['page']+1 in nums and any(h['nameddest']==a['nameddest'] and h['from'].x0<490 for h in col),(k,i,a,nums)
                printed.append(a['page']+1)
    assert printed==target,(k,len(printed),len(target),printed[:10],target[:10])
    assert words==b['words'] and (k=='A.2' or words<=b['oldwords']),(k,words)
    assert not any('/papers/' in u and re.search(r'/CNNA_[A-Z]1R[0-9]+_EN\.(?:tex|pdf)',u) and branch not in u for u in uris),k
    return uris,[len(titles),len(target),internal]

import zipfile
def records(f):
    return list(csv.DictReader(f.read_text().splitlines(),delimiter='\t'))
manifest={r['paper']:r for r in records(folder/'MANIFEST.tsv')}
before={r['paper']:r for r in records(previous/'MANIFEST.tsv')}
logs={b['paper']:b for b in json.loads((previous/'BUILD.json').read_text())}
updated={b['paper']:b for b in json.loads((folder/'BUILD.json').read_text())}
edits={'A.1':[85,95,220,333,337,427,438,452,466,494,499,514,596,601,608,636,715,718,751,785,896,900,919,941,1101,1113,1228,1673], 'A.2':[130,138,222,241], 'E.2':[68,101,328,489,2233]}
assert set(updated)==set(edits) and len(before)==16 and before.keys()==manifest.keys()
with zipfile.ZipFile(folder/'TYPESET.zip') as z:
    assert z.testzip() is None and len(z.namelist())==12
    for k,b in updated.items():
        name=k+'/'+Path(b['tex']).stem
        assert b['passes']>=3
        for ext,h in b['aux'].items():
            assert h==sha(z.read(name+ext))
        log=z.read(name+'.log').decode(errors='replace')
        assert not re.search('Underfull|Overfull|Missing character|undefined|Rerun to get|multiply defined|duplicate destination|^!|LaTeX Font Warning|LaTeX Warning|pdfTeX warning',log,re.I|re.M)
        assert [x for x in log.splitlines() if re.search(r'Package .*? (Warning|Error)',x)]==b['issues']
        assert all(('unicode-math Warning:'in msg or 'epstopdf Warning:'in msg) for msg in b['issues'])
        aux=z.read(name+'.aux').decode()
        b['labels']=[(l,int(pg),dest) for l,pg,dest in re.findall(r'^\\newlabel\{([^}]+)\}\{\{.*?\}\{(\d+)\}\{.*?\}\{([^}]+)\}\{[^}]*\}\}',aux,re.M)]
        b['label_numbers']=dict(re.findall(r'^\\newlabel\{([^}]+)\}\{\{([^}]*)' ,aux,re.M))
        assert len(b['labels'])==len(b['label_numbers']) and b['label_numbers']==logs[k]['label_numbers']
        toc=z.read(name+'.toc').decode()
        b['sections']=[(a,y,int(n))for a,y,n in re.findall(r'\\contentsline \{(section|subsection)\}\{(?:\\numberline \{([^}]+)\})?.*?\}\{(\d+)\}\{',toc)]
        logs[k]=b
tex,orig={},{}
delta=[('paper','line','old','new')]
pdf=[('paper','pages','bookmarks','printed_entries','internal','uris','lean_links','changed_text_pages')]
retained=Counter()
expected=Counter()
def canonical(s):
    for k in edits:
        s=s.replace(manifest[k]['pdf'],before[k]['pdf'])
    return s
fixed=[('from','cited_version','locator','current_version','checked')]
def source_targets(src,url):
    if '/papers/' not in url or '/'+branch+'/' not in url:return
    loc='papers/'+url.split('/papers/',1)[1]
    path,_,lines=loc.partition('#')
    k=path.split('/')[1]
    if path.endswith('.pdf'):
        dest=manifest[k]['pdf']
        assert path in {dest,before[k]['pdf']}
        assert (root/path).is_file()
        if path!=dest:
            assert src not in edits
            retained[src,k]+=1
    elif path.endswith('.tex'):
        assert path==before[k]['source']
        start,end=re.fullmatch(r'L(\d+)(?:-L(\d+))?',lines).groups()
        lo,hi=int(start),int(end or start)
        a=(root/path).read_text().splitlines()
        b=(root/manifest[k]['source']).read_text().splitlines()
        assert 1<=lo<=hi<=min(len(a),len(b)) and a[lo-1:hi]==b[lo-1:hi],(path,lines)
        expected[src,k,lines]+=1
    else:raise ValueError(loc)
def local(b):
    return Counter(a.get('nameddest') for p in b for a in p.get_links() if 'uri' not in a)
def regions(t):
    return re.findall(r'\\begin\{(?:equation|align)\*?\}.*?\\end\{(?:equation|align)\*?\}|\\\[.*?\\\]',t,re.S)
def unify(t):
    return ' '.join(unicodedata.normalize('NFKC',t).split())
for k,m in manifest.items():
    earlier=before[k]
    if k not in edits:assert earlier==m
    else:assert m['commit']==pair and m['before']==earlier['source']
    for r in [earlier,m]:
        for f,h in [('source','tex_sha256'),('pdf','pdf_sha256')]:
            data=(root/r[f]).read_bytes()
            assert sha(data)==r[h] and data==git('show',r['commit']+':'+r[f]),(k,f)
    b=logs[k]
    assert b['path']==m['source'] and b['sha256_tex']==m['tex_sha256'] and b['sha256_pdf']==m['pdf_sha256']
    a=orig[k]=(root/earlier['source']).read_text()
    t=tex[k]=(root/m['source']).read_text()
    assert len(a.splitlines())==len(t.splitlines()) and regions(a)==regions(t)
    changes=[(k,i,u,v) for i,(u,v) in enumerate(zip(a.splitlines(),t.splitlines()),1) if u!=v]
    assert [row[1] for row in changes]==edits.get(k,[])
    for paper,n,u,v in changes:
        if 'seriesfileA.1' in u:
            for key in edits:
                v=v.replace(Path(manifest[key]['pdf']).name,Path(before[key]['pdf']).name)
            assert v==u
            continue
        if 'PAPER '+paper+'R' in u:continue
        delta.append((paper,n,visible(u),visible(v)))
    href=r'(?:https?://|\\repo/)[^}\s]+\.lean[^}\s]*'
    lean=Counter(re.findall(href,t))
    assert lean==Counter(re.findall(href,a)),k
    with fitz.open(root/earlier['pdf'])as o,fitz.open(root/m['pdf'])as z:
        assert len(z)==len(o)==int(m['pages'])
        urls,ns=inspect(k,z,b,t)
        if k in edits:
            past=[item['uri'] for pg in o for item in pg.get_links() if 'uri' in item]
            assert Counter(past)==Counter(map(canonical,urls)) and local(o)==local(z)
            assert [v[:2]for v in z.get_toc()]==[v[:2]for v in o.get_toc()]
        for u in urls:source_targets(k,u)
        changed=[i+1 for i in range(len(z)) if k in edits and norm(z[i])!=norm(o[i])]
        pdf.append((k,len(z),*ns,len(urls),sum(lean.values()),','.join(map(str,changed)) or '-'))
        if k=='A.2':
            assert changed==[1,2,3] and o.get_toc()==z.get_toc()
            assert 'We met eight objections.' in norm(z[1])
            block,=[x for x in z[2].get_text('dict')['blocks'] if 'So many have tried before.' in ''.join(s['text'] for l in x.get('lines',[])for s in l['spans'])]
            assert len({round(l['bbox'][1])for l in block['lines']})==5
            text=unify(norm(z[2]))
            phrase=(folder/'OBJECTION.txt').read_text().strip()
            assert text.count(phrase)==1 and phrase+' Shut up and calculate?' in text
            assert text.replace(phrase+' ','')==unify(norm(o[2]))
            assert re.findall(r'\\textbf\{',t.split('We met eight objections.')[1].split('Shut up and calculate?')[0])==[r'\textbf{']*8
            assert len(re.findall(r'\\begin\{equation\}',t))==58
        if k=='A.1':
            assert '9.4 Complementary linear projections' in norm(z[24]) and 'Theorem 9.4' in norm(z[24])
            assert '8.3 What the comparison does not identify' in norm(z[20])
        if k=='E.2':
            assert all(pg==14 for _,title,pg in z.get_toc() if title.startswith('5.3 '))
for (fr,k),v in sorted(retained.items()):
    fixed.append((fr,before[k]['pdf'],'-',manifest[k]['pdf'],str(v)+' working links to the original review PDF'))
for (fr,k,loc),v in sorted(expected.items()):
    fixed.append((fr,before[k]['source'],loc,manifest[k]['source'],'identical source range'))
assert len(expected)==22
save('TARGETS.tsv',fixed)
save('PDF.tsv',pdf)
save('EDITS.tsv',delta)
print('pages / bookmarks / printed entries / internal / URIs / Lean',*[sum(r[i]for r in pdf[1:]) for i in range(1,7)])
print('prior PDF links still live',sum(retained.values()),'source ranges',len(expected))

def sections():
    flat={k:['']+v.splitlines() for k,v in tex.items()}
    keys={(k,num):pg for k,b in logs.items() for _,num,pg in b['sections'] if num}
    labels={(k,l):pg for k,b in logs.items() for l,pg,dest in b['labels']}
    special={('A.1','T10.2'):'thm:omegauniform',('E.2','T3.1'):'th:counts',('E.2','PI.2'):'prop:lags'}
    special.update({('E.2','P2.1'):'prop:one',('E.2','E2.1'):'eq:memory',
                    ('E.2','E2.2'):'eq:rot',('E.2','E2.3'):'eq:weights',('D.2','P7'):'eq:outlet'})
    with fitz.open(root/(logs['D.2']['path'][:-3]+'pdf')) as z:
        assert 'Proposition 7 (Native, the prepared orbit)' in norm(z[labels['D.2','eq:outlet']-1])
    for n,l in [(1,'paper-finite'),(2,'paper-s3'),(5,'paper-e1'),(6,'paper-angle-order'),(8,'read-angle')]:
        special['A.2','T'+str(n)]=l
    for tag,l in special.items():
        keys[tag]=labels[tag[0],l]
    with fitz.open(root/(logs['A.2']['path'][:-3]+'pdf')) as z:
        page,=[n for n,pg in enumerate(z,1) if 'Station What is retained? Paper 1 Word' in norm(pg)]
        assert page==2
        for n in range(1,14):
            assert (str(n)+' '+flat['A.2'][196+n].split(' & ')[1]+' ') in norm(z[page-1])
        assert all(w in norm(z[6]) for w in ('Sign.', 'Compatibility.'))
    for i in range(1,14):
        assert flat['A.2'][196+i].startswith(str(i)+' &')
        keys['A.2','s'+str(i)]=page
    for i,s in [(4,'Sign.'),(5,'Compatibility.')]:
        assert s in flat['A.2'][300+i]
        keys['A.2','m'+str(i)]=7
    assert r'\sub{I.6' in flat['D.2'][893] and 'pair-LLPO' in flat['D.2'][934]
    with fitz.open(root/(logs['D.2']['path'][:-3]+'pdf')) as z:
        keys['D.2','I.6'],=[pg for _,t,pg in z.get_toc() if 'An arbitrary positive number' in t]
    out=[('from','line','to','locator','pdf_page')]
    for ln in (previous/'SECTIONS.txt').read_text().splitlines():
        if not ln:continue
        row=ln.split()
        if len(row)==1:
            source=row[0]
            continue
        pos,to,*where=row
        place=flat[source][int(pos)]
        assert to in place,(source,pos,to)
        for label in where:
            assert (to,label) in keys,(source,pos,to,label)
            pg=keys[to,label]
            assert 0<pg<=logs[to]['pages']
            out.append((source,pos,to,label,pg))
    assert len(set(out))==len(out)
    save('SECTIONS.tsv',out)
    printed=0
    for d,source in tex.items():
        numbers=logs[d]['label_numbers']
        for m in re.finditer(r'\\hyperref\[([^]]+)\]\{((?:Theorem|§|Lemma|Corollary|Section|Equation|Appendix|Proposition)[^}]+)\}',source):
            tag,title=m.groups()
            title=title.replace('~',' ')
            if d=='A.2' and title.startswith('Theorem '):
                n=title.split()[1]
                headline,=[v for v in flat[d] if r'\label{'+tag+'}' in v]
                assert 'Theorem '+n+' ·' in headline
                if ' in §' in title:assert numbers[tag].startswith(title.split('§')[-1]+'.')
            else:
                number=re.sub(r'^(?:Theorem|§|Lemma|Corollary|Section|Equation|Appendix|Proposition) *','',title)
                assert numbers[tag]==number or numbers[tag].startswith(number+'.'),(d,title,tag)
            printed+=1
    print('explicit local numbers',printed)
    print('numbered cross-references',len(out)-1,'labels',len(labels))
sections()


old=records(previous/'SECTIONS.tsv')
new=records(folder/'SECTIONS.tsv')
assert len(old)==len(new)==244
diff=[(a,b)for a,b in zip(old,new)if a!=b]
assert all(a['to']=='A.2' and a['locator'].startswith('s') and a['pdf_page']=='1' and b==dict(a,pdf_page='2') for a,b in diff)
assert len(diff)==14
sys.path.insert(0,str(folder))
import glossary
glossary.check(tex,orig,logs,git,main,save,rows,sha,{k:m['commit'] for k,m in manifest.items()})
gloss=records(folder/'GLOSSAR_BEZUEGE.tsv')
assert len({r['id']for r in gloss})==162
assert len({r['source'] for r in gloss if r['id']in ('ray','fraction-equivalence','triple')})==3
s=tex['A.1'].splitlines()
assert s[485].startswith('For an alphabet $A$, an admissible path triple') and 'D(t)=d(t)' in s[493]
assert 'Words of unequal length are distinct.' in s[493]
assert 'The raw fractions form' in s[498] and 'a\\bar f=g\\bar d' in s[507]
assert 'ray is a function' in s[936] and 'recursively' in s[940]
def cross(left,right):
    a,d=left
    b,e=right
    return a*e==b*d
assert cross((0,1),(0,0)) and cross((0,0),(1,1)) and not cross((0,1),(1,1))
assert 'a'!='b' and len('a')==len('b')
assert not re.search(r'\b(?:spare|sibling) lane\b',tex['E.2'])
assert 'normalized early readings are also nonintegral' in tex['E.2']
assert tex['E.2'].count('sibling output modes')>=2
for i in [493,513,940]:
    try:
        changed=dict(tex)
        changed['Y.1']+='\n'+orig['A.1'].splitlines()[i]
        glossary.check(changed,orig,logs,git,main,lambda *a:None,rows,sha,{k:m['commit'] for k,m in manifest.items()})
    except AssertionError as ex:
        assert ex.args and ex.args[0][0]=={493:'triple',513:'fraction-equivalence',940:'ray'}[i],ex
    else:raise AssertionError(('duplicate missed',i+1))
print('three reintroduced definitions detected')
series=records(root/'papers/SERIES.tsv')
earlier=list(csv.DictReader(io.StringIO(git('show',base+':papers/SERIES.tsv').decode()),delimiter='\t'))
assert len(series)==len(earlier)+3
assert [r for r in earlier if r['status']!='review']==[r for r in series if r['status']!='review' and r['source_commit']!=before['A.1']['commit']]
for k,m in manifest.items():
    if m['group']=='outside':continue
    r,=[v for v in series if v['number']==k and v['status']=='review']
    assert r['source_commit']==m['commit']==r['pdf_evidence'] and r['revision']==m['revision'] and m['tex_sha256']==r['source_sha256'] and m['pdf_sha256']==r['pdf_sha256']
    if k in edits:
        assert r['claude_vote']==r['dot_vote']=='PENDING'
print('register, checksums and review scope verified')

for r in series+records(folder/'XY.tsv'):
    if r.get('source_commit', r.get('commit'))==before['A.1']['commit']:
        assert r['claude_vote'].endswith('#76/8222538962') and r['dot_vote'].endswith('#76/8222026734')
current=[v for v in series if v['status']=='review']+records(folder/'XY.tsv')
assert len(current)==16 and sum(r['claude_vote'].startswith('PASS') and r['dot_vote'].startswith('PASS') for r in current)==13
print('two reviews per unchanged pair, six votes open on the three new pairs')
