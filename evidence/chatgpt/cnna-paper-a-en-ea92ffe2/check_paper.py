"""Use Python 3 and PyMuPDF with the delivered TeX and PDF in a common folder."""
import sys,re,hashlib,collections,csv,json
from pathlib import Path
import fitz
if not __debug__: raise RuntimeError('Run without -O')
root=Path(__file__).parent.resolve()
audit=root/'audit'
d=Path(sys.argv[1]) if len(sys.argv)>1 else root
name='CNNA_Paper_A_EN'
doc=fitz.open(d/(name+'.pdf'))
s=(d/(name+'.tex')).read_text()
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
def rows(name):
    with open(root/name, encoding="utf-8-sig", newline="") as stream:
        return list(csv.reader(stream, delimiter="\t"))[1:]
anchors=rows('Anchors.tsv')
targets=collections.Counter(a[-1] for a in anchors if not a[-1].startswith('#'))
assert targets==collections.Counter(texurls)
assert len(anchors)==len(texurls)+s.count(r'\hyperref[')
for row in anchors:
    if row[-1].startswith('#'):
        assert ('\\label{'+row[-1][1:]+'}') in s
index=rows('EquationIndex.tsv')
assert {(row[0],int(row[1])) for row in index}==set(eqs.values())
print('PASS English anchor map and equation index',len(anchors),len(index))
for page,phrase in [(2,'phase step'),(24,'occupied slots'),(27,'phase orientation'),(39,'ea92ffe2'),(40,'counter step')]:
    normalized=' '.join(doc[page-1].get_text().split())
    assert phrase in normalized, (page,phrase)
print('PASS revision phrases in the five updated pages')
