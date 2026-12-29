from collections import Counter
import csv
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import sys
import zipfile

import fitz

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
here = Path(__file__).resolve().parent
root = here.parents[2]
papers = root / "papers"
series = "https://github.com/antaris82/CNNA-Research/tree/evidence/chatgpt/series-s1-7ccf5859/papers/"
numbered = r'(?<!\\)\\\[.*?\\\]|\\begin\{(?:equation|align|alignat|gather|multline|flalign|displaymath)\*?\}.*?\\end\{(?:equation|align|alignat|gather|multline|flalign|displaymath)\*?\}'
inline = r'(?<!\\)\$[^$]+?\$|\\\(.*?\\\)'
decl = re.compile(r'(?m)^\s*(?:(?:private|protected|noncomputable|partial|unsafe|local|scoped)\s+)*(def|theorem|lemma|abbrev|structure|inductive|instance|class)\s+([^\s\[\](){},:]+)')
targets = r'\\(?:label|ref|eqref|pageref|autoref|seriesref|cite|begin|end)\{[^}]+\}|\\hyperref\[[^]]+\]'

def read(name):
    with (here/name).open(newline='',encoding='utf-8') as f:
        return list(csv.DictReader(f, delimiter='\t'))

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()

def pinlist(t):
    return [s.replace(r'\#','#').replace(r'\_','_') for s in re.findall(r'https://[^{} ]+\.lean[^{} ]*',t)]

def anchors(src):
    for line_no, text in enumerate(src.splitlines(),1):
        for j,url in enumerate(pinlist(text)):
            yield line_no,j+1,url

def fetch(record, cache):
    if cache:
        data = (Path(cache)/record['blob']).read_bytes()
    else:
        spec = record['address'].split('/blob/')[1].replace('/',':',1)
        data = subprocess.check_output(['git','show',spec],cwd=root)
    assert sha(data)==record['sha256'] and blob(data)==record['blob'],record
    return data.decode().splitlines()

def source_at(pin,sources):
    addr, span = pin.split('#L')
    span = span.split('-L')
    a,b = int(span[0]),int(span[-1])
    lines = sources[addr]
    assert 1 <= a <= b <= len(lines),pin
    body = '\n'.join(lines[a-1:b])
    names = [m[2] for m in decl.finditer(body)]
    assert names and not re.search(r'\b(sorry|admit|native_decide|axiom)\b',body),pin
    return body,names

def uris(d):
    return {link['uri'] for p in d for link in p.get_links() if link['kind']==fitz.LINK_URI}

def profiles(mapped,sources):
    vault={r['sha256']:sources[r['address']] for r in mapped}
    local=root/'candidates/staging/chatgpt/series-d2-replay-7ccf5859'
    for f in local.glob('*.lean'):
        vault[sha(f.read_bytes())]=f.read_text().splitlines()
    counts={}
    for path,expected in [('review/native-profiles.tsv',401),('D.2/radian-anchors.tsv',144),('D.2/division-anchors.tsv',13)]:
        with (papers/path).open() as f:
            rows=list(csv.DictReader(f,delimiter='\t'))
        assert len(rows)==expected
        for r in rows:
            text=vault[r.get('source_sha256',r.get('file_sha256'))]
            assert r['declaration'].split('.')[-1] in text[int(r['line'])-1],r
            assert set(r['axioms'].split()) <= {'none','Quot.sound','propext'}
        counts[path]=len(rows)
    return counts

def roles(k,old,new):
    def groups(s):
        return '\n'.join(l for l in s.splitlines() if '\\sources{' in l)
    old,new=map(groups,(old,new))
    if k in ('F1','G1','H1'):
        table={'N':'Native','D':'Draft','C':'Candidate','M':'Mathlib'}
        assert [table[x] for x in re.findall(r'\\textbf\{([NDCM])\}',old)]==re.findall(r'\\textbf\{(Native|Draft|Candidate|Mathlib)\}',new)
        assert re.findall(r'\\src\{([^}]+)\}',old)==re.findall(r'\\src\{([^}]+)\}',new)
    if k=='D1':
        table={'N':'Native','C':'Mathlib','H':'Native estimate','S':'Study','R':'Joint supplement','A':'A.2 supplement'}
        assert [table[x] for x in re.findall(r'\{([NCHSRA]) · ',old)]==re.findall(r'\{(Native|Mathlib|Native estimate|Study|Joint supplement|A\.2 supplement) · ',new)
    if k=='D2':
        table={'N':'Native','C':'Mathlib','P':'Paper proof'}
        assert [table[x] for x in re.findall(r'\\textsuperscript\{([NCP])\}',old)]==re.findall(r'\\textbf\{(Native|Mathlib|Paper proof)\}',new)
        assert old.count('{[fix]}')==new.count('{(corrected)}')>0
    if k in ('D3','D4'):
        assert old.count(r'\scriptsize D}')==new.count(r'\textbf{Candidate}')
        for a,b in zip(old.splitlines(),new.splitlines(),strict=True):
            assert [r'\scriptsize D}' in z for z in a.split(r'\sep')]==[r'\textbf{Candidate}' in z for z in b.split(r'\sep')]
    if k in ('B1','C1','E2'):
        h=r'\\sources\{([^{}]+)\}'
        labs=re.findall(h,old)
        labels=[re.sub(r'^[BC][0-9]+ \\enspace ','',x) for x in labs]
        labels=[re.sub('CL-[0-9]+','partial',x).replace('Study','Supplement').replace('Comparison','Mathlib') for x in labels]
        assert labels==re.findall(h,new)

def main(cache=None):
    mapped=read('PINS.tsv')
    sources={r['address']:fetch(r,cache) for r in mapped}
    bypin={r['address']:r['blob'] for r in mapped}
    assert len(mapped)==len(sources)==871 and len(set(bypin.values()))==831
    cross=read('ANCHORS.tsv')
    assert len(cross)==2233
    logs=zipfile.ZipFile(here/'TYPESET.zip')
    links,checked,seen=set(),[],set()
    for r in read('PDF.tsv'):
        pdf,tex=r['pdf'],r['pdf'].replace('.pdf','.tex')
        code=pdf.split('_')[1]
        k=code.split('R')[0]
        no=k[0]+'.'+k[1:]
        folder=papers/no
        new=(folder/tex).read_bytes()
        old=(folder/r['previous'].replace('.pdf','.tex')).read_bytes()
        assert sha(new)==r['tex_sha256'] and sha(old)==r['previous_tex_sha256']
        assert sha((folder/pdf).read_bytes())==r['pdf_sha256']
        assert sha((folder/r['previous']).read_bytes())==r['previous_pdf_sha256']
        s,t=old.decode(),new.decode()
        roles(k,s,t)
        assert re.findall(targets,s)==re.findall(targets,t),k
        assert re.findall('https?://[^} ]+',s)==re.findall('https?://[^} ]+',t),k
        assert pinlist(s)==pinlist(t)
        displays = re.findall(numbered,s,re.S)
        assert displays==re.findall(numbered,t,re.S),k
        left,right=[re.findall(inline,re.sub(numbered,'',x,flags=re.S),re.S) for x in (s,t)]
        if k=='A1':
            assert Counter(left)-Counter(right)=={'$A$':2} and not Counter(right)-Counter(left)
            assert [x for x in left if x!='$A$']==[x for x in right if x!='$A$']
        elif k=='E2':
            assert Counter(right)-Counter(left)=={r'$\mathbb Q(\sqrt7)$':1}
            assert [x for x in right if x!=r'$\mathbb Q(\sqrt7)$']==[x for x in left if x!=r'$\mathbb Q(\sqrt7)$']
            assert len(right)==len(left)+1
        else:
            assert left==right,k
        log=logs.read(tex.replace('.tex','.log')).decode(errors='replace')
        assert not re.search(r'Overfull \\[hv]box|Missing character:|^! |^LaTeX Error:|LaTeX Warning: (?:Reference|Citation|There were undefined|Label\(s\) may have changed)|multiply defined|undefined references|rerun to get|rerunfilecheck Warning',log,re.I|re.M)
        assert r['pages']==re.search(r'Output written on main\.pdf \((\d+) pages?',log)[1]
        urls=list(anchors(t))
        old_urls=list(anchors(s))
        lines=[a for a in cross if a['paper']==no]
        assert len(urls)==len(lines)==len(old_urls)
        for (i,j,url),(h,m,u),a in zip(urls,old_urls,lines):
            assert url==u==a['target'] and i==int(a['new_line']) and h==int(a['old_line']) and j==m==int(a['position'])
            body,names=source_at(url,sources)
            assert names[0]==a['first_declaration'] and int(a['declarations_in_range'])==len(names)
            assert sha(body.encode())==a['range_sha256']
            if a['old_identifier']:
                assert a['old_identifier'] in body
            links.add(url)
        with fitz.open(folder/pdf) as doc,fitz.open(folder/r['previous']) as earlier:
            assert len(doc)==int(r['pages'])
            head=re.sub(r'\s','',doc[0].get_text())
            assert 'REVIEWDRAFT' in head and no+'R'+code.split('R')[1] in head
            ids=uris(doc)
            assert ids==uris(earlier),(k,ids^uris(earlier))
            assert {x for x in ids if '.lean' in x}==set(pinlist(t)),k
            assert {x[len(series):] for x in ids if x.startswith(series)}==set(re.findall(r'\\seriesref\{([^}]+)\}',t))
            inside,external,lean=0,0,0
            for p in doc:
                pixels=p.get_pixmap(matrix=fitz.Matrix(.65,.65),colorspace=fitz.csGRAY)
                assert min(pixels.samples)<200 and len(p.get_text().strip())>12,(no,p.number)
                for link in p.get_links():
                    if link['kind']==fitz.LINK_URI:
                        external+=1
                        lean+=int('.lean' in link['uri'])
                    else:
                        assert 0<=link['page']<len(doc)
                        inside+=1
            checked.append(dict(paper=no,pages=len(doc),displays=len(displays),labels=t.count(r'\label{'),anchors=len(lines),lean_annotations=lean,all_external=external,internal=inside,underfull=len(re.findall(r'Underfull \\[hv]box',log))))
            seen.add(k)
    assert {u.split('#')[0] for u in links}==set(sources)
    assert len(seen)==len(checked)==13
    total=Counter()
    for row in checked:
        total.update({k:v for k,v in row.items() if k!='paper'})
    return dict(profile_rows=profiles(mapped,sources),papers=checked,totals=dict(total),addresses=len(sources),distinct_source_files=len(set(bypin.values())),distinct_lean_targets=len(links))

if __name__=='__main__':
    check=main(sys.argv[1] if len(sys.argv)>1 else None)
    if (here/'CHECKS.json').exists():
        assert check==json.loads((here/'CHECKS.json').read_text())
    print(json.dumps(check,indent=2))
