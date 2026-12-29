#!/usr/bin/env python3
"""Convert the typeset edition to semantic GitHub Flavored Markdown.

Run sh build.sh first. Usage: python3 convert.py --src DIR --out Manuscript.md
Only Python standard library needed to generate the Markdown. The optional
--check-gfm test uses Pandoc to parse the result as GitHub Flavored Markdown,
then verifies the extracted formula bodies with pdfLaTeX. This local test
does not check the live GitHub renderer.
"""
from pathlib import Path
import argparse, re, collections
from hashlib import sha256
p=argparse.ArgumentParser(description=__doc__)
root=Path(__file__).resolve().parent
p.add_argument('--src',type=Path,default=root if (root/'main.tex').exists() else root.parent/'paper_final')
p.add_argument('--aux',type=Path)
p.add_argument('--out',type=Path,default=root/'Manuscript.md')
p.add_argument('--check-gfm',action='store_true')
args=p.parse_args()
src=args.src
aux_path=args.aux or src/'main.aux'
aux=aux_path.read_text(encoding="utf-8")
main=(src/'main.tex').read_text(encoding="utf-8")
doc=main.split(r'\begin{document}',1)[1].split(r'\end{document}',1)[0]
order=re.findall(r'\\input\{([^}]+)\}',doc)
texts={nm:(src/(nm+'.tex')).read_text(encoding='utf-8') for nm in order}
if len(texts)!=len(order): raise ValueError('repeated source file')
if not aux: raise ValueError('missing final LaTeX aux file')
labels={k:(num,pg) for k,num,pg in re.findall(r'\\newlabel\{([^}]+)\}\{\{([^{}]*)\}\{([0-9]+)\}',aux)}
bib=dict(re.findall(r'\\bibcite\{([^}]+)\}\{([0-9]+)\}',aux))
s=''.join(texts.values())
if set(labels)!=set(re.findall(r'\\label\{([^}]+)\}',s)):raise ValueError('typeset labels and sources differ, run build.sh first')
if set(bib)!=set(re.findall(r'\\bibitem\{([^}]+)\}',s)):raise ValueError('citation list differs')
app_start=re.search(r'\\appendix[\s\S]*?\\input\{([^}]+)\}',doc)[1]
counters=collections.Counter()
tok=chr(96)
math_open='$'+tok
math_close=tok+'$'
slots=[]
usage=collections.Counter()
def hold(text):
    slots.append(text)
    return '\uE000'+str(len(slots)-1)+'\uE001'
def restore(s):
    def get(m):
        i=int(m[1])
        usage[i]+=1
        return slots[i]
    while '\uE000' in s:
        s=re.sub('\uE000([0-9]+)\uE001',get,s)
    return s
def name(lbl):
    return 'paper-'+re.sub('[^a-z0-9]+','-',lbl.lower()).strip('-')
def anchor(lbl):
    return '<a name="'+name(lbl)+'"></a>'
def link(lbl,txt):
    return '['+txt+'](#'+name(lbl)+')'
def getarg(s,start):
    if s[start]!='{':raise ValueError('expected grouped macro argument: '+s[start:start+48])
    i=start+1
    level=1
    while i<len(s):
        if s[i]=='\\' and i+1<len(s) and s[i+1] in '{}':
            i+=2;continue
        if s[i]=='{':level+=1
        if s[i]=='}':
            level-=1
            if level==0:return s[start+1:i],i+1
        i+=1
    raise ValueError('unbalanced braces '+s[start:])
def macro(s,nm,n,fn):
    pat=re.compile(r'\\'+nm+r'(?![A-Za-z])')
    for _ in range(500):
        m=pat.search(s)
        if not m: return s
        args=[];end=m.end()
        for i in range(n):
            while s[end].isspace():end+=1
            val,end=getarg(s,end);args.append(val)
        s=s[:m.start()]+fn(*args)+s[end:]
    raise ValueError('bad macro '+nm)
def math(s):
    s=re.sub(r'\\label\{[^}]+\}|\\notag','',s).strip()
    s=re.sub(r'\\(R|Z)(?![a-zA-Z])',lambda m:r'\mathbb{'+m[1]+'}',s)
    s=re.sub(r'\\ind(?![A-Za-z])',lambda m:r'\mathbf{1}',s)
    s=re.sub(r'\\fl\s+([A-Za-z0-9])',r'\\fl{\1}',s)
    s=macro(s,'fl',1,lambda v:r'\lfloor '+v+r'\rfloor')
    s=re.sub(r'\\(mathbb|mathcal|mathbf|mathsf|mathrm)\s+([A-Za-z0-9])',r'\\\1{\2}',s)
    s=re.sub(r'\{\\(cal|rm|bf)\s+([^{}]+)\}',lambda m:'{'+{'cal':r'\mathcal','rm':r'\mathrm','bf':r'\mathbf'}[m[1]]+'{'+m[2]+'}}',s)
    s=re.sub(r'\\sqrt([0-9])',r'\\sqrt{\1}',s)
    s=re.sub(r'\\(t?frac)\s*([a-zA-Z0-9])\s*([a-zA-Z0-9])',r'\\\1{\2}{\3}',s)
    s=re.sub(r'[ \t]+',' ',s).strip()
    if re.search(r'\\(?:fl|ind|R|Z|label|notag)(?![a-zA-Z])',s):raise ValueError('unexpanded math '+s)
    test=re.sub(r'\\[{}]','',s)
    if test.count('{')!=test.count('}'):raise ValueError('ill-formed math: '+s)
    return s
def inline(m):
    s=math(m[1].replace('\n',' '))
    s=s.replace(r'\|',r'\Vert ').replace('|',r'\vert ')
    counters['inline']+=1
    return hold(math_open+s+math_close)
def display(raw,mode):
    labs=re.findall(r'\\label\{([^}]+)\}',raw)
    s=math(raw)
    if mode.startswith('align'):
        s='\\begin{aligned}\n'+s+'\n\\end{aligned}'
    prefix=''.join(anchor(x)+'\n\n' for x in labs)
    if labs:
        if len(labs)!=1: raise ValueError('several equation labels')
        s+='\n\\tag{'+labels[labs[0]][0]+'}'
    counters['display']+=1
    return '\n\n'+hold(prefix+tok*3+'math\n'+s+'\n'+tok*3)+'\n\n'
def grid(rows):
    assert len(rows)>=2
    n=len(rows[0])
    if not all(len(r)==n for r in rows):raise ValueError('ragged table '+str(rows))
    row=lambda r:'| '+' | '.join(r)+' |'
    return '\n\n'+hold('\n'.join([row(rows[0]),row(['---']*n)]+[row(r) for r in rows[1:]]))+'\n\n'
def figure(m):
    x=m[0]
    counters['figure']+=1
    if '(src)' in x:
        for i in ('src','wr','a','b','ca','cb','co'):
            if not re.search(r'\('+i+r'\) at',x):raise ValueError('setup changed')
        mermaid="""flowchart LR
    S["Finite supply and pilot"] --> W["Signed writer"]
    W --> A["Path A · delay a_A"]
    W --> B["Path B · delay a_B"]
    A --> LA["Inlet A · local cell array"]
    B --> LB["Inlet B · local cell array"]
    A -.-> M["Joint coherent port · memory and markers"]
    B -.-> M"""
        return '\n\n'+hold(tok*3+'mermaid\n'+mermaid+'\n'+tok*3+'\n\nSolid paths feed two local receivers (H17). Dashed paths route the same two amplitudes to one coherent receiver instead (H19).')+'\n\n'
    if r'\x/\t/\lab' in x:
        rows=re.findall(r'(?:[0-9.]+)/(\d+)/([a-z]+)',x)
        assert [int(r[0]) for r in rows]==[90,92,102,104]
        return grid([[r[1].capitalize() for r in rows],[r[0] for r in rows]])+hold('10 ticks in flight.')+'\n\n'
    if r'\k/\y' in x:
        data={}
        loops=re.findall(r'\\foreach \\k/\\y in \{([0-9,/]+)\}\s*\\fill[^\n]+',x)
        assert len(loops)==2
        for seq,shape in zip(loops,['●','■']):
            for el in seq.split(','):
                k,j=map(int,el.split('/'))
                assert k not in data and j in [0,1]
                data[k]=('A' if j else 'B',shape)
        assert sorted(data)==list(range(1,21))
        grids=[]
        for a,b in [(0,11),(11,21)]:
            rg=range(a,b)
            grids.append(grid([['Block']+[str(k) for k in rg]]+[[arm]+[data[k][1] if k in data and data[k][0]==arm else ' ' for k in rg] for arm in 'AB']))
        return ''.join(grids)
    raise ValueError('unknown figure')
def table(m):
    counters['table']+=1
    body=m[2]
    body=re.sub(r'\\(?:toprule|bottomrule|midrule|addlinespace)|\\cmidrule(?:\([^)]*\))?\{[^}]+\}','',body)
    body=body.replace(r'\newline',' ·')
    body=macro(body,'headrow',1,lambda x:x)
    rows=[]
    for row in body.split(r'\\'):
        if not row.strip():continue
        cells=[' '.join(x.split()) for x in row.split('&')]
        if r'\multicolumn' in row:
            headings=[]
            for x in cells:
                mm=re.fullmatch(r'\\multicolumn\{(\d+)\}\{[^}]+\}\{([^}]+)\}',x)
                if mm:headings.extend([mm[2]]*int(mm[1]))
                elif not x:headings.append('')
                else:raise ValueError(row)
            continue
        if not rows and 'headings' in locals():
            assert len(cells)==len(headings)
            cells=[(h+' · ' if h else '')+v for h,v in zip(headings,cells)]
        if rows and cells[0]=='' and len(cells)==6:cells[0]=rows[-1][0]
        if not rows: cells=[{'p.':'PDF p.','Page':'PDF p.'}.get(c,c) for c in cells]
        if any('|' in x for x in cells): raise ValueError('unescaped table pipe')
        if any(re.search(r'\\|[{}]|\$',x) for x in cells): raise ValueError('unconverted cell: '+repr(cells))
        rows.append(cells)
    return grid(rows)
def citation(m):
    nums=[x.strip() for x in m[2].split(',')]
    note=m[1] or ''
    return ' '.join(link('bib-'+x,'['+bib[x]+(', '+note if note and j==len(nums)-1 else '')+']') for j,x in enumerate(nums))
def smallcaps(x):
    return x.replace(r'\quad',' ').replace(r'\hfill',' · ').strip()
app=False
sec=0
sub=0
thm=0
section_id=''
def struct(m):
    global sec,sub,thm,section_id
    nm,star,title,typ,title2,label=m.groups()
    pre='\n\n'
    if label:pre+=anchor(label)+'\n\n'
    if nm=='section':
        if not star:
            sec+=1;sub=thm=0;section_id=chr(64+sec) if app else str(sec)
        num=section_id if not star else ''
        level=2
        counters['section']+=1
    elif nm=='subsection':
        if not star:sub+=1
        num=section_id+'.'+str(sub) if not star else ''
        level=3
        counters['subsection']+=1
    elif nm=='paragraph':
        num=''
        level=4
        counters['paragraph']+=1
    elif typ:
        thm+=1;num=section_id+'.'+str(thm)
        if label and labels[label][0]!=num:raise ValueError('theorem number mismatch '+str((label,num,labels[label][0])))
        counters[typ]+=1
        return pre+'#### '+typ.title()+' '+num+(' · '+title2 if title2 else '')+'\n\n'
    else: raise AssertionError(m[0])
    if nm in ('section','subsection') and label and num and labels[label][0]!=num:raise ValueError('section number mismatch '+label)
    return pre+'#'*level+' '+(('Appendix ' if app and level==2 else '')+num+' · ' if num else '')+title+'\n\n'
def convert(nm,s):
    s=s.replace(r'H13\phantomsection\label{def:h13} holds',r'\phantomsection\label{def:h13}H13 holds')
    global app,sec
    if nm==app_start:app=True;sec=0
    if nm=='opening':
        title=re.search(r'\\fontsize.*?\\color\{ink\}(.+?)\\par\}',s)[1]
        editor=re.search(r'\\color\{grey\}(Edited by [^}]+)\}',s)[1]
        kicker=smallcaps(re.search(r'\\kicker\{(.*?)\}',s)[1])
        s='# '+title+'\n\n'+kicker+'\n\n'+editor+'\n\n'+s[s.index(r'\noindent\textbf{Abstract.'):]
    s=re.sub(r'\\begin\{tikzpicture\}[\s\S]*?\\end\{tikzpicture\}',figure,s)
    s=re.sub(r'\\\[(.*?)\\\]',lambda m:display(m[1],'display'),s,flags=re.S)
    s=re.sub(r'\\begin\{(align\*?|equation\*?)\}(.*?)\\end\{\1\}',lambda m:display(m[2],m[1]),s,flags=re.S)
    s=re.sub(r'\$([^$]*)\$',inline,s)
    s=s.replace(r'\"o','ö').replace(r'\,','\u2009').replace(r'\S','§').replace(r'\_','_')
    s=s.replace('~',' ').replace('---','—').replace('--','–').replace(tok*2,"“").replace("''","”")
    s=re.sub(r'\\renewcommand\{\\arraystretch\}\{[^}]*\}|\\setlength\{[^}]*\}\{[^}]*\}|\\vspace\*?\{[^}]*\}|\\markboth\{[^}]*\}\{[^}]*\}|\\addcontentsline\{[^}]*\}\{[^}]*\}\{[^}]*\}', '',s)
    s=s.replace(r'\par\noindent','\n\n')
    s=re.sub(r'\\(?:noindent|begingroup|endgroup|clearpage|phantomsection|normalsize|medskip|smallskip|bigskip)(?![A-Za-z])','',s)
    s=re.sub(r'\{\\(?:small|footnotesize)\s*(.*?)\}(?=\\par|\n|$)',r'\1',s)
    s=re.sub(r'\\(?:small|footnotesize)(?![A-Za-z])','',s)
    s=re.sub(r'\\par(?![A-Za-z])','\n\n',s)
    s=re.sub(r'\\(?:begin|end)\{center\}','\n\n',s)
    s=re.sub(r'\\begin\{thebibliography\}\{[^\n]+\}',r'\n\n## References\n\n',s)
    s=s.replace(r'\end{thebibliography}','')
    s=re.sub(r'\\bibitem\{([^}]+)\}',lambda m:'\n\n'+anchor('bib-'+m[1])+'\n\n**['+bib[m[1]]+']** ',s)
    s=s.replace(r'\begin{minipage}{\linewidth}','').replace(r'\end{minipage}','')
    s=macro(s,'textbf',1,lambda x:'**'+x+'**')
    s=macro(s,'textit',1,lambda x:'*'+x+'*')
    s=macro(s,'emph',1,lambda x:'*'+x+'*')
    s=macro(s,'texttt',1,lambda x:tok+x+tok)
    s=s.replace(r'\#','#').replace(r'\linksep ', ' · ')
    s=macro(s,'sources',2,lambda tag,items:'\n\n**'+tag+'**  '+items+'\n\n')
    s=macro(s,'href',2,lambda url,text:'['+text+']('+url+')')
    s=re.sub(r'\\cite(?:\[([^\]]*)\])?\{([^}]+)\}',citation,s)
    s=re.sub(r'\\hyperref\[([^\]]+)\]\{([^}]+)\}',lambda m:link(m[1],m[2]),s)
    s=re.sub(r'\\(ref|eqref|pageref)\{([^}]+)\}',lambda m:link(m[2],labels[m[2]][1] if m[1]=='pageref' else '('+labels[m[2]][0]+')' if m[1]=='eqref' else labels[m[2]][0]),s)
    s=re.sub(r'\\begin\{(tabularx?)\}[^\n]*\n(.*?)\\end\{\1\}',table,s,flags=re.S)
    s=re.sub(r'\\kicker\{([^}]+)\}',lambda m:'\n\n### '+smallcaps(m[1])+'\n\n',s)
    s=re.sub(r'(?:\\(section|subsection|paragraph)(\*?)\{([^}]+)\}|\\begin\{(theorem|proposition|lemma|corollary|definition|remark)\}(?:\[([^\]]+)\])?)(?:\s*\\label\{([^}]+)\})?',struct,s)
    s=re.sub(r'\\label\{([^}]+)\}',lambda m:'\n\n'+anchor(m[1])+'\n\n',s)
    s=re.sub(r'\\end\{(?:theorem|proposition|lemma|corollary|definition|remark)\}','\n\n',s)
    s=s.replace(r'\begin{proof}','\n\n**Proof.** ')
    counters['proof']+=s.count(r'\end{proof}')
    s=s.replace(r'\end{proof}',' □\n\n')
    s=re.sub(r'\\begin\{enumerate\}(?:\[[^\]]+\])?','\n\n',s)
    s=s.replace(r'\end{enumerate}','\n\n')
    num=iter(range(1,100))
    s=re.sub(r'\\item\b',lambda m:'\n\n'+str(next(num))+'.',s)
    if re.search(r'\\|[{}]|\$',s):
        raise ValueError('unconverted text in '+nm+': '+str([x[:250] for x in s.splitlines() if re.search(r'\\|[{}]|\$',x)][:6]))
    s='\n\n'.join(' '.join(t.strip() for t in p.splitlines()).strip() for p in re.split(r'\n\s*\n',s) if p.strip())
    s=re.sub(r' +',' ',s)
    s=restore(s)
    s=s.replace('**Proof.**  ','**Proof.** ')
    s=re.sub(r'\n{3,}','\n\n',s)
    s=s.replace('The horizontal displacement within a block indicates order.','In the typeset figure, horizontal displacement within a block indicates order.')
    return s
out=[]
for nm in order:
    before=counters.copy()
    result=convert(nm,texts[nm])
    if not result:raise ValueError('empty source '+nm)
    out.append(result)
    print(nm,str(len(result)),dict(counters-before))
full='\n\n'.join(out)+'\n'
anchors=re.findall(r'<a name="([^"]+)"></a>',full)
targets=re.findall(r'\]\(#([^)]+)\)',full)
assert len(anchors)==len(set(anchors))==len(labels)+len(bib),(len(anchors),len(labels),len(bib))
if set(targets)-set(anchors):raise ValueError('dangling targets '+str(set(targets)-set(anchors)))
if any(usage[i]!=1 for i in range(len(slots))):raise ValueError('lost placeholders')
for k in ('proof','theorem','proposition','lemma','corollary','definition','remark'):
    assert s.count('\\begin{'+k+'}')==counters[k], k
for k in ('section','subsection','paragraph'):
    assert len(re.findall(r'\\'+k+r'\*?\{',s))==counters[k],k
assert len(re.findall(r'\\begin\{tabularx?\}',s))==counters['table']
assert s.count(r'\begin{tikzpicture}')==counters['figure']
assert len(re.findall(r'\\\[|\\begin\{(?:equation|align)\*?\}',s))==full.count(tok*3+'math\n')==counters['display']
assert not any(c in full for c in ['\uE000','\uE001','??','\\label{','\\end{proof}','\\begin{tabular'])
assert full.count(math_open)==full.count(math_close)==counters['inline']
assert len(re.findall(r'\\href\{',s))==len(re.findall(r'\]\(https?://',full))
print('PASS',dict(counters),'references',len(bib),'anchors',len(anchors),'links',len(targets),'source files',len(order))
if args.check_gfm:
    import json, subprocess, tempfile
    def walk(obj):
        if isinstance(obj,dict):
            yield obj
            for value in obj.values(): yield from walk(value)
        if isinstance(obj,list):
            for value in obj: yield from walk(value)
    parsed=subprocess.run(['pandoc','-f','gfm','-t','json'],input=full.encode('utf-8'),stdout=subprocess.PIPE,check=True)
    nodes=list(walk(json.loads(parsed.stdout)))
    kinds=collections.Counter(x.get('t') for x in nodes)
    assert kinds['InlineMath']==counters['inline'] and kinds['DisplayMath']==counters['display'],kinds
    assert kinds['Table']==counters['table']+3 and kinds['CodeBlock']==1,kinds
    assert kinds['Link']==len(targets)+len(re.findall(r'\\href\{',s)),kinds
    expressions=[x['c'] for x in nodes if x.get('t')=='Math']
    snippets=[r'\['+v+r'\]' if mode['t']=='DisplayMath' else '$'+v+'$ '+r'\par' for mode,v in expressions]
    with tempfile.TemporaryDirectory() as work:
        body='\n'.join([r'\documentclass{article}\usepackage{amsmath,amssymb,mathtools}\begin{document}',*snippets,r'\end{document}'])
        Path(work,'all.tex').write_text(body,encoding='utf-8')
        test=subprocess.run(['pdflatex','-interaction=nonstopmode','-halt-on-error','all.tex'],cwd=work,stdout=subprocess.PIPE)
        if test.returncode:raise ValueError(test.stdout.decode(errors='replace')[-1600:])
    print('GFM parsed and pdfLaTeX compiled',len(expressions),'formulas. GFM links',kinds['Link'],'tables',kinds['Table'])
args.out.write_text(full,encoding='utf-8')
print(sha256(full.encode()).hexdigest(), args.out)
