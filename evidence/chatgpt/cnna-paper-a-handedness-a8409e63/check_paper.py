"""Use Python 3 and PyMuPDF with the delivered TeX and PDF in a common folder."""
import sys,re,hashlib,collections,csv,json
from pathlib import Path
import fitz
if not __debug__: raise RuntimeError('Run without -O')
root=Path(__file__).parent.resolve()
audit=root/'audit'
d=Path(sys.argv[1]) if len(sys.argv)>1 else root.parent
name='CNNA_Paper_A_EN'
doc=fitz.open(d/(name+'.pdf'))
s=(d/(name+'.tex')).read_text()
logs=(audit/'xelatex.log').read_text()
for key in ('Overfull','Missing character','undefined references','LaTeX Warning:', 'LaTeX Font Warning:', 'Error:'):
    assert key not in logs,key
print("PASS XeLaTeX log, no overfull boxes, missing glyphs, font substitutions or unresolved references")
toc=doc.get_toc()
roots=[(a,b,c) for a,b,c in toc if a==1]
assert [k[2] for k in roots]==[1,3,5,9,12,14,20,25,29,31,33,37,39]
assert len(doc)==40 and all(abs(p.rect.width-595.276)<0.2 and abs(p.rect.height-841.89)<0.2 for p in doc)
for _,title,pg in roots[1:]:
    top=doc[pg-1].get_text(clip=fitz.Rect(50,49,549,110))
    assert top.strip().startswith(title.split()[0]),(title,pg,top[:30])
print('PASS',len(doc),'A4 pages, 10 main sections and 3 appendices, each later section starts on its own page')
for f in (root/'proof').glob('*.lean'):
    assert f.read_bytes()==doc.embfile_get(f.name)
assert len(doc.embfile_names())==9
print('PASS all nine embedded Lean files agree byte for byte with proof/')
data=[a for p in doc for a in p.get_links()]
url=[x['uri'] for x in data if 'uri' in x]
texurls=[re.sub(r'\\([#_%&])',r'\1',x) for x in re.findall(r'\\href\{([^}]+)\}',s)]
assert set(texurls)==set(url) and not (collections.Counter(texurls)-collections.Counter(url))
internal=[a for a in data if 'uri' not in a]
names=doc.resolve_names()
assert all(0<=a.get('page',-1)<len(doc) and a.get('nameddest') in names for a in internal)
assert len(internal)==s.count(r'\hyperref[')+s.count(r'\eqref{')
print('PASS',len(texurls),'external link occurrences,',len(set(url)),'unique URLs,',len(internal),'internal links resolved')
lab=(audit/'paper.aux').read_text()
eqs={key:(num,int(p)) for key,num,p in re.findall(r'\\newlabel\{eq-([^}]+)\}\{\{([^}]+)\}\{(\d+)\}',lab)}
assert len(eqs)==s.count(r'\begin{equation}')==54
for key,(num,p) in eqs.items():
    assert names['equation.'+num]['page']==p-1
assert len([a for a in doc[-1].get_links() if a.get('nameddest','').startswith('equation.')])==14
print("PASS 54 numbered displays and 14 equation backlinks in C.3")
assert (root/'check_paper_a.py').read_text().strip()==s.split(r'\begin{Verbatim}')[1].split('\n',1)[1].split(r'\end{Verbatim}')[0].strip()
assert (audit/'check_paper_a.log').read_text().strip()==s.split(r'\begin{Verbatim}')[2].split('\n',1)[1].split(r'\end{Verbatim}')[0].strip()
print("PASS Appendix A code and expected output agree with the archived script and its run")
def norm(x):
    return x.replace(r'\par\nobreak\smallskip\noindent\begingroup\raggedright\footnotesize\sffamily ',r'\par\nobreak\noindent\begingroup\raggedright\fontsize{8.2}{9.8}\selectfont\sffamily ')
ledger=json.loads((audit/'paired_blocks.json').read_text())
split=re.split(r'^% (\d+(?:\.\d+)?) (\w+)\s*\n',s,flags=re.M)
assert (len(split)-1)==3*len(ledger)
for (n,t,g,de,en,links),num,typ,block in zip(ledger,split[1::3],split[2::3],split[3::3],strict=True):
    assert str(n)==num and t==typ
    text=norm(en).strip()
    if t=='eq': text=text[2:-2].strip()
    assert text in block, (num,t)
    assert all(norm(uri) in block for _,uri in links)
print('PASS English text and anchors for',len(ledger),'blocks matched against TeX')
def tab(file):
    return list(csv.reader(open(file,encoding='utf-8-sig',newline=''),delimiter='\t'))[1:]
align=tab(root/'Satzabgleich_DE_EN.tsv')
math=re.compile(r'\\\(.*?\\\)|\\\[.*?\\\]|\$[^$]*?\$',re.S)
for ref,n,t,j,de,en in align:
    if t=='code':
        assert de==en
    else:
        assert de and en and re.findall(r'\d+',de)==re.findall(r'\d+',en),(n,j)
        assert [re.sub(r'\s','',v) for v in math.findall(de)]==[re.sub(r'\s','',v) for v in math.findall(en)],(n,j)
labrows=tab(root/'Anker_DE_EN.tsv')
assert collections.Counter(x[-1] for x in labrows if not x[-1].startswith('#'))==collections.Counter(texurls)
assert len(labrows)==len(texurls)+s.count(r'\hyperref[')
print('PASS',len(align),'paired units including',sum(x[2]=='code' for x in align),'code/output lines, digits and inline or display math matched')
print('PASS',len(labrows),'paired labels with shared destinations, excluding 14 equation backlinks')
print('Counts describe text segments, not a proof of semantic equivalence.')
