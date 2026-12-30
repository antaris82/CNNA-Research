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
parser.add_argument('--foundation',required=True)
parser.add_argument('--write',action='store_true')
args=parser.parse_args()
base="d238d9234a2e25dc6484063c224bd1a1b9071087"
main="40c2757fc3e921d40d0b840970ca758d86689f31"
daily="bbeeba2b3ba08aa85af945356c761bd6c27bf7da"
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
def a2(z,t,o):
    eq=r'\\begin\{equation\}.*?\\end\{equation\}'
    assert len(re.findall(eq,t,re.S))==58 and re.findall(eq,t,re.S)==re.findall(eq,o,re.S)
    for begin,end in [(r'\textbf{It is already defined.}',r'\textbf{It is not physics yet.}'),(r'\textbf{Why yet another',r'\textbf{Abstract.}'),(r'\textbf{It is not physics yet.}',r'\clearpage'),('We thank the researchers',r'\par')]:
        piece=lambda a:visible(a.split(begin,1)[1].split(end,1)[0])
        assert piece(t)==piece(o),begin
    approved=norm(z[2]).split('It is not physics yet. ',1)[1].split(' CNNA / Paper',1)[0]
    assert sha(approved.encode())=='c38a15fc4fb4a2982c3bbdd005595e9aacfa60b8d4a8b58da214d3bdb0dd4087'
    for i,j,phrase in [(3,23,'The step in Paper E.2 and the return path'),(4,45,'Familiar What we start from'),(46,1,'conductances')]:
        assert any(a.get('page')==j-1 for a in z[i-1].get_links()) and phrase in norm(z[j-1]),(i,j,phrase)
    assert '“someone” of page 1.' in norm(z[45]) and 'The table continues on page 45.' in norm(z[3])
    assert 'The proofs form one graph of dependencies' in t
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
    assert words==b['words']<=b['oldwords'],(k,words)
    assert not any('/papers/' in u and re.search(r'/CNNA_[A-Z]1R[0-9]+_EN\.(?:tex|pdf)',u) and branch not in u for u in uris),k
    return uris,[len(titles),len(target),internal]
def docs():
    old={x['paper']:x for x in rows('quellen')}
    assert len(old)==len(logs)==16
    report=[('paper','old_pages','pages','old_words','words','bookmarks','printed_toc','internal','uri_annotations','lean_tex','lean_unique','series')]
    pat=re.compile(r'https://github\.com/antaris82/CNNA-Research/blob/([0-9a-f]{40})/([^{}\s]+?\.lean)(?:\\?#L(\d+)(?:-L(\d+))?)?')
    for k,b in logs.items():
        prev=old[k]
        path=root/b['path']
        a=git('show',base+':'+prev['tex'])
        q=git('show',base+':'+prev['tex'][:-3]+'pdf')
        assert sha(a)==prev['tex_sha256'] and sha(q)==prev['pdf_sha256']
        assert sha(path.read_bytes())==b['sha256_tex'] and sha(path.with_suffix('.pdf').read_bytes())==b['sha256_pdf']
        t=path.read_text()
        assert len(t.splitlines())==len(a.decode().splitlines())
        orig[k],tex[k]=a.decode(),t
        assert b['passes']>=3 and all(i.startswith(('Package unicode-math Warning:','Package epstopdf Warning: Shell escape')) for i in b['issues'])
        with fitz.open(stream=q,filetype='pdf') as before,fitz.open(path.with_suffix('.pdf')) as z:
            assert len(z)==b['pages']<=len(before)==b['old']==int(prev['seiten'])
            assert len(z.get_toc())==len(before.get_toc())==int(prev['lesezeichen'])
            assert sum(len(pg.get_text('words')) for pg in before)==b['oldwords']
            if k=='A.2':a2(z,t,a.decode())
            us,ns=inspect(k,z,b,t)
            prior={u['uri'] for pg in before for u in pg.get_links() if 'uri' in u}
        ext=lambda s:{u for u in s if not u.startswith(prefix)}
        assert ext(us)==ext(prior),(k,ext(prior)^ext(us))
        hits=pat.findall(t)
        assert Counter(hits)==Counter(pat.findall(a.decode())),(k,'Lean diff')
        assert set(hits)=={pat.fullmatch(u).groups('') for u in us if '.lean' in u},k
        for m in re.finditer(r'\\seriesref\{([A-Z]\.\d)\}',t):
            dst=logs[m[1]]['path'][:-3]+'pdf'
            assert prefix+'CNNA-Research/blob/'+branch+'/'+dst in us,(k,m[1])
        urls.update(us)
        if not k.startswith(('X','Y')):lean.extend(hits)
        report.append([k,b['old'],b['pages'],b['oldwords'],b['words'],*ns,len(us),len(hits),len(set(hits)),sum(branch in u for u in us)])
    assert len(lean)==2910 and len(set(lean))==2602 and len({p for _,p,_,_ in lean})==1023
    save('PDF.tsv',report)
    print('PDF totals', [sum(c) for c in list(zip(*report[1:]))[1:]], 'unique URLs',len(urls),flush=True)
logs={b['paper']:b for b in json.loads((folder/'BUILD.json').read_text())}
urls=Counter()
lean=[]
tex,orig={},{}
docs()


def validate_ranges(data,targets,obj):
    lines=data.splitlines()
    for lo,hi in targets:
        if lo:
            assert 0<lo<=hi<=len(lines) and any(x.strip() for x in lines[lo-1:hi]),(obj,lo,hi,len(lines))
def project():
    src=defaultdict(list)
    counts=Counter()
    issues={r['i']:set(r['targets'])for r in json.loads((folder/'ISSUES.json').read_text())if not r['missing']}
    live={b['path'] for b in logs.values()}|{b['path'][:-3]+'pdf' for b in logs.values()}
    paperfiles=set()
    for u in sorted(urls):
        v=urlsplit(u)
        assert v.scheme in ('http','https','mailto') and (v.netloc or v.scheme=='mailto') and not re.search(r'\s',u),u
        if not u.startswith(prefix):
            counts['other_uris']+=1
            continue
        name,kind,tail=u[len(prefix):].split('/',2)
        assert name in ['CNNA-Research','b-ary_tree']
        if kind=='issues':
            if tail=='new':
                counts['issue_action']+=1
            else:
                issue,post=re.fullmatch(r'(\d+)(?:#issuecomment-(\d+))?',tail).groups()
                assert int(issue) in issues and (not post or int(post) in issues[int(issue)]),u
                counts['issue_comments' if post else 'issue_threads']+=1
            continue
        if kind=='commit':
            assert re.fullmatch('[0-9a-f]{40}',tail) and git('cat-file','-t',tail)==b'commit\n'
            counts['commit']+=1
            continue
        if tail.startswith(branch+'/'):
            assert kind=='blob'
            ref,path=branch,tail[len(branch)+1:]
        elif tail.startswith('reports/papers-daily/'):
            ref,path=daily,tail[len('reports/papers-daily/'):]
        else:
            ref,_,path=tail.partition('/')
            if ref=='main':ref=main
            assert re.fullmatch('[0-9a-f]{40}',ref),u
        path,start,end=re.fullmatch(r'([^#]*)(?:#L(\d+)(?:-L(\d+))?)?',path).groups()
        rng=(int(start or 0),int(end or start or 0))
        obj=ref+':'+unquote(path)
        if ref==branch:
            assert path in live and (root/path).is_file()
            if path.endswith('.tex'):
                assert start
                validate_ranges((root/path).read_bytes(),[rng],path)
                counts['guide_tex']+=1
            else:
                assert not start
                counts['current_pdfs']+=1
                paperfiles.add(path)
        elif name=='b-ary_tree' or kind=='tree':
            assert not start and git('cat-file','-t',obj,repo=args.foundation if name=='b-ary_tree' else args.repo).decode().strip()==kind,u
            counts['foundation' if name=='b-ary_tree' else 'tree']+=1
        else:
            assert kind=='blob'
            src[obj].append(rng)
            counts['source_ranges' if start else 'other_files']+=1
    assert counts['guide_tex']==22 and len(paperfiles)==16,counts
    with subprocess.Popen(['git','-C',args.repo,'cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as proc:
        for obj,targets in src.items():
            proc.stdin.write((obj+'\n').encode())
            proc.stdin.flush()
            hdr=proc.stdout.readline().split()
            assert len(hdr)==3 and hdr[1]==b'blob',(obj,hdr)
            raw=proc.stdout.read(int(hdr[2]))
            assert proc.stdout.read(1)==b'\n' and raw,obj
            validate_ranges(raw,targets,obj)
        proc.stdin.close()
        assert proc.wait()==0
    assert sum(counts.values())==len(urls)
    print('URLs',dict(counts),'pinned file versions',len(src),'series',len(paperfiles),flush=True)
    save('LINKS.tsv',[('unique_target_type','count')]+sorted(counts.items()))
project()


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
    for i in range(1,14):
        assert flat['A.2'][196+i].startswith(str(i)+' &')
        keys['A.2','s'+str(i)]=1
    for i,s in [(4,'Sign.'),(5,'Compatibility.')]:
        assert s in flat['A.2'][300+i]
        keys['A.2','m'+str(i)]=7
    assert r'\sub{I.6' in flat['D.2'][893] and 'pair-LLPO' in flat['D.2'][934]
    with fitz.open(root/(logs['D.2']['path'][:-3]+'pdf')) as z:
        keys['D.2','I.6'],=[pg for _,t,pg in z.get_toc() if 'An arbitrary positive number' in t]
    out=[('from','line','to','locator','pdf_page')]
    for ln in (folder/'SECTIONS.txt').read_text().splitlines():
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

sys.path.insert(0,str(folder))
import glossary
glossary.check(tex,orig,logs,git,main,save,rows,sha,next(csv.DictReader((folder/'MANIFEST.tsv').open(),delimiter='\t'))['commit'])

def editorial():
    changes=rows('aenderungen')
    assert len(changes)==len({r['id'] for r in changes})==49
    scope=[('vote','previous_range','changed_lines','disposition')]
    covered=set()
    lines=[('paper','line','vote_or_context','old_reading','new_reading')]
    out=defaultdict(list)
    for act in changes:
        tag=act['id']
        for target in act['stellen'].split():
            d,a,b=glossary.parse(target)
            covered.add(target)
            assert 0<a<=b<=len(tex[d].splitlines())
            ch=[]
            for n in range(a,b+1):
                out[d,n].append(tag)
                if tex[d].splitlines()[n-1]!=orig[d].splitlines()[n-1]:ch.append(str(n))
            status='extern' if tag.startswith('R') and tag not in ['R10','R11'] else 'Änderung' if ch else 'Bezug beibehalten'
            scope.append((tag,target,','.join(ch) or '-',status))
    assert len(scope)==285 and len(covered)==265
    save('BESCHLUESSE.tsv',scope)
    for k in sorted(tex):
        for i,(l,r) in enumerate(zip(orig[k].splitlines(),tex[k].splitlines(),strict=True),1):
            if l==r:continue
            category=','.join(out.get((k,i),[])) or ('Satz und Navigation' if i<100 or 'seriesfile' in r else 'Folgestelle')
            def excerpt(txt):
                txt=' '.join(visible(txt).split())
                return ' '.join(txt.replace('\\href{}','').replace('\\url{}','').split())
            left,right=excerpt(l) or "–",excerpt(r) or "–"
            if 'seriesfile' in r:left,right='Paperordner','PDF der betreffenden Revision'
            if left==right:left,right='bisheriges Linkziel','aktualisiertes Linkziel'
            lines.append([k,i,category,left,right])
    save('AENDERUNGEN.tsv',lines)
    print('vote ranges',len(scope)-1,'different ranges',len(covered),'changed lines',len(lines)-1)
    # Check secondary highlighted headwords independently of the 149 search expressions.
    emph=defaultdict(list)
    for k in sorted(tex):
        for i,l in enumerate(tex[k].splitlines(),1):
            if i<100:continue
            for t in re.findall(r'\\emph\{([a-zA-Z -]{2,45})\}',l):
                emph[t.casefold()].append(k+'@'+str(i))
    collisions=[(term,','.join(hits))for term,hits in sorted(emph.items()) if len(set(hits))>1]
    save('HERVORHEBUNGEN.tsv',[('text','positions')]+collisions)
    print('emphasized forms',len(emph),len(collisions))
    assert all('PAPER '+k+'R'+str(r['revision'])+' ' in tex[k] for r in manifest for k in [r['paper']])
def register():
    def read(data):
        return list(csv.DictReader(io.StringIO(data.decode()),delimiter='\t'))
    old=read(git('show',base+':papers/SERIES.tsv'))
    now=read((root/'papers/SERIES.tsv').read_bytes())
    assert now[14:]==[dict(r,status='historical proof')for r in old]
    assert len(now)==len(old)+14
    pair,={r['commit']for r in manifest}
    assert git('rev-parse',pair+'^').decode().strip()==base
    assert {r['paper']for r in manifest}==set(logs)
    expected=set()
    for r in manifest:
        k=r['paper']
        assert r['source']==logs[k]['path'] and r['pdf']==r['source'][:-3]+'pdf'
        assert int(r['pages'])==logs[k]['pages']
        for field in ('source','pdf'):
            f=r[field]
            data=(root/f).read_bytes()
            assert data==git('show',pair+':'+f) and sha(data)==r['tex_sha256' if field=='source' else 'pdf_sha256']
            expected.add(f)
    assert set(git('diff','--name-only',base,pair).decode().splitlines())==expected
    xy=read((folder/'XY.tsv').read_bytes())
    assert xy==[dict(r,claude_vote='PENDING',dot_vote='PENDING') for r in manifest if r['group']=='outside']
    assert {r['paper']for r in xy}=={'X.1','Y.1'}
    for r,m in zip(now[:14],[r for r in manifest if r['group']=='S1'],strict=True):
        assert r['status']=='review' and r['number']==m['paper'] and r['revision']==m['revision']
        assert r['claude_vote']==r['dot_vote']=='PENDING'
        assert r['source_commit']==r['pdf_evidence']==pair
        assert 'papers/'+r['source']==m['source'] and 'papers/'+r['pdf']==m['pdf']
        assert r['source_sha256']==m['tex_sha256'] and r['pdf_sha256']==m['pdf_sha256']
    assert json.loads(git('show',main+':knowledge/events/chatgpt/3b4337bf8ec84cecb5ec2c1b6ad596d8.json'))['state']=='in_progress'
    print('register OK',len(old),'prior rows, 14 S1 and 2 other pairs, all 32 votes pending at submission')
manifest=list(csv.DictReader((folder/'MANIFEST.tsv').read_text().splitlines(),delimiter='\t'))
editorial()
register()


lead=re.compile(r'(?i)\b(?:an?|the|two|each|we call|call (?:an?|the)) (?:[a-z-]+ ){0,2}(?:word|pin|sector|stage|storage (?:pair|mode)|register|register packet|projection|cofinal sequence|name|mark|marking|click|dose|remainder|read|history|foil|output pair|aperture|detector|write|map|real|meter|state|stream|cylinder|site|step|round|reflection|axis|pilot|event|counter|packet|trace|threshold|LPO|LLPO|MP|turn|arm) (?:is|are|means|specifies|consists|gives|has|carries|selects|occupies|provides|denotes|chooses|counts|writes|retains|survives|is called|is defined|stands for) ')
def statements():
    reviewed={
        4:'Konvention nat',12:'Vorschau sector',14:'Freigegebene Lesehilfe name',16:'Spezialisierung word',
        17:'Erinnerung cylinder',18:'Spezialisierung name im Energieraum',19:'Raum der Haar-Stufe',21:'Bezug proj',
        25:'Rotationsschritt im Modell',32:'Erinnerung name',35:'Erinnerung word',
        36:'Freie Kinderwahl einschließlich Randfall',45:'Namen für Stromfolgen und Energiemodul',
        47:'Lokale Steuerung',52:'Erinnerung pin',53:'Bezug gradient',54:'Bezug opword',
        55:'Erläuterung site',56:'Erläuterung rest',58:'Erinnerung pin',65:'Belegstatus',
        71:'Bezug dose und mark',72:'Bezug click',73:'Anlagenteil',78:'Lokale Phase',
        83:'Komponente des Geräts',87:'Bezug read',88:'Bezug history',89:'Bezug write',
        92:'Spezialisierung counter mit Schwelle eins',94:'Schranke 3/4 im Beweis',
        99:'Restglied einer Reihe',102:'Grenzwert der Dosis',103:'Orientierter Doppelschritt'}
    found=[('index','paper','line','reading','context')]
    for group in ('ABCDEFGHZ','XY'):
        for k in sorted(tex):
            if k[0] not in group:continue
            for i,l in enumerate(tex[k].splitlines(),1):
                if i<99 or r'\bibitem' in l:continue
                t=glossary.clean(l)
                for m in lead.finditer(t):
                    nr=len(found)
                    found.append((nr,k,i,reviewed.get(nr,'Aussage, Beispiel oder Alltagssprache'),t[m.start():m.end()+44].strip()))
    assert len(found)==106
    save('EINFUEHRUNGEN.tsv',found)
    print('candidate phrases',len(found)-1)
statements()


def typeset():
    import zipfile
    with zipfile.ZipFile(folder/'TYPESET.zip') as archive:
        assert len(archive.namelist())==64 and archive.testzip() is None
        for k,b in logs.items():
            name=k+'/'+Path(b['tex']).stem
            for suffix,digest in b['aux'].items():
                assert sha(archive.read(name+suffix))==digest
            raw=archive.read(name+'.log').decode(errors='replace')
            assert ('Output written on '+Path(b['tex']).stem+'.pdf') in raw
            assert not re.search(r'Underfull|Overfull|Missing character|undefined|Rerun to get|multiply defined|duplicate destination|^!|LaTeX Font Warning|LaTeX Warning|pdfTeX warning',raw,re.I|re.M),k
            assert [v for v in raw.splitlines() if re.search(r'Package .*? (Warning|Error)',v,re.I)]==b['issues']
            aux=archive.read(name+'.aux').decode()
            numbers=dict(re.findall(r'^\\newlabel\{([^}]+)\}\{\{([^}]*)' ,aux,re.M))
            assert numbers==b['label_numbers']
            details=[[l,int(pg),dest] for l,pg,dest in re.findall(r'^\\newlabel\{([^}]+)\}\{\{.*?\}\{(\d+)\}\{.*\}\{([^}]+)\}\{[^}]*\}\}',aux,re.M)]
            assert details==b['labels'] and len(details)==len(numbers)
            toc=archive.read(name+'.toc').decode()
            entries=[[a,y,int(n)]for a,y,n in re.findall(r'\\contentsline \{(section|subsection)\}\{(?:\\numberline \{([^}]+)\})?.*?\}\{(\d+)\}\{',toc)]
            assert entries==b['sections']
    print('typesetting files 64/64')
typeset()
