from pathlib import Path
from collections import Counter
import csv
import hashlib
import re
import sys
import fitz

root = Path(__file__).resolve().parent
audit = root / 'audit'
stem = root / 'CNNA_Paper_A_Foundation_EN'
pin = 'd78726ea42cc091791aaee126b2063b10414bc37'
base = f'https://github.com/antaris82/CNNA-Research/blob/{pin}/'

def need(condition, message):
    if not condition:
        raise SystemExit(message)

def read(name):
    with (audit / (name + '.tsv')).open(encoding='utf-8') as f:
        return list(csv.DictReader(f, delimiter='\t'))

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def verified_reference(name, line, lines):
    return r'\label{' + name + '}' in lines[int(line)-1]

tex = stem.with_suffix('.tex').read_text()
lines = tex.splitlines()
pdf = fitz.open(stem.with_suffix('.pdf'))
modules = {r['module']:r for r in read('modules')}
profiles = {r['declaration']:r for r in read('profiles')}
anchors = read('anchors')
results = read('results')
topics = read('topics')
references = read('correspondence')
archived = read('sources')
need(len(modules) == 68 and len(profiles) == 1964, 'Unexpected scope')
need(len(archived) == 64 and sum(r['comparison']=='identical' for r in archived) == 58, 'Archive count')
for r in archived:
    m = modules[r['module']]
    need((r['current_path'],r['current_sha256']) == (m['file'],m['sha256']), r['module'])
    need((r['archive_sha256'] == m['sha256']) == (r['comparison'] == 'identical'), r['module'])
need(sum(r['kind']=='theorem' for r in profiles.values()) == 1490, 'Theorem count')
need(Counter(r['axioms'] for r in profiles.values()) ==
     {'none':1292,'Quot.sound':471,'propext':7,'Quot.sound, propext':194}, 'Axiom counts')
build = (audit/'build.log').read_text()
kernel = (audit/'kernel.log').read_text()
need(set(re.findall(r' Built (\S+)',build)) == set(modules), 'Built modules')
need('Build completed successfully' in build, 'Build incomplete')
need(set(re.findall(r'^replaying (\S+)',kernel,re.M)) == set(modules), 'Kernel module set')
signatures = (audit/'signatures.log').read_text()
matches = re.findall(r"^'(.+)' (?:does not depend on any axioms|depends on axioms: \[(.*?)\])$",signatures,re.M)
need([n for n,_ in matches]==sorted(profiles), 'Signature register incomplete')
for name, raw in matches:
    need(profiles[name]['axioms']==(', '.join(sorted(raw.split(', '))) or 'none'), name)
need('4.28.0' not in tex and '4.35.0' in tex and 'Mathlib' in tex, 'Version and comparison statement')
need(len(pdf)==52 and len(results)==25 and len(topics)==89, 'Document scope')
labels = re.findall(r'\\label\{([^}]+)\}', tex)
need(len(set(labels)) == len(labels) == 216, 'Labels')
need(len(re.findall(r'^\\section\{',tex.split(r'\appendix')[0],re.M))==18, 'Sections')
for k1,k2 in re.findall(r'\\(?:ref\*?|pageref)\{([^}]+)\}|\\hyperref\[([^]]+)\]',tex):
    need((k1 or k2) in labels, 'Unknown label '+(k1 or k2))
for r in results+topics:
    need(verified_reference(r['label'],r['tex_line'],lines),r['label'])
    need(1<=int(r['pdf_page'])<=len(pdf),r['label'])
allurls = [(u.replace('\\#','#'),i) for i,line in enumerate(lines,1)
           for u in re.findall(r'\\href\{(https:[^{}]*?\.lean\\#L[^}]+)\}',line)]
pdfurls = []
internal = []
numbers = []
for p in pdf:
    text = p.get_text()
    need('??' not in text and '\ufffd' not in text, 'Extraction or reference error on page '+str(p.number+1))
    for w in p.get_text('words'):
        need(w[0]>63 and w[2]<532 and w[1]>26 and w[3]<817,'Out of bounds on page '+str(p.number+1))
        if w[2]>526 and re.fullmatch(r'\(\d+\)',w[4]):
            numbers.append(int(w[4][1:-1]))
    for l in p.get_links():
        if l['kind']==fitz.LINK_URI:
            if '.lean' in l['uri']:
                pdfurls.append((l['uri'],p.number+1))
        else:
            need(0<=l.get('page',-1)<len(pdf), 'Unresolved PDF link on '+str(p.number+1))
            internal.append(l)
need(numbers==list(range(1,16)), 'Equation sequence')
need(len(allurls)==len(pdfurls)==len(anchors)==492,'Link count')
targets = {}
for r,a,b in zip(anchors,allurls,pdfurls):
    name = r['declaration']
    need(r['tex_label'] in labels,r['tex_label'])
    need(all(r[k]==v for k,v in profiles[name].items()), 'Declaration mismatch '+name)
    need(r['file']==modules[r['module']]['file'], 'Module mismatch '+name)
    url = base+r['file']+'#L'+r['first']+('-L'+r['last'] if r['first']!=r['last'] else '')
    need(r['github_url']==url and (url,int(r['tex_line']))==a and
         (url,int(r['pdf_page']))==b, 'Source link mismatch '+name)
    targets[name]=url
need(len(targets)==417 and len({r['module'] for r in anchors})==58, 'Target scope')
need([int(r['reference']) for r in references if r['reference']!='supplement']==list(range(1,253)),
     'Historical numbering')
need(sum(r['reference']=='supplement' for r in references)==37,'Bilinear and projection appendix')
for r in references:
    need(targets[r['declaration']]==r['github_url'], 'Lost archive entry')
idx = [l for l in pdf[-2].get_links() if l['kind']!=fitz.LINK_URI and l['from'].x0<75]
need(len(idx)==25,'Index length')
for r,l in zip(results,idx):
    n = r['result'].split()[-1]
    need(l.get('nameddest')=='theorem.'+n and l['page']+1==int(r['pdf_page']), 'Destination '+n)
    principal = r['principal_declaration']
    need(any(x['tex_label']=='app:map' and x['result']==n and x['declaration']==principal for x in anchors),'Index entry '+n)
    cited = {x['declaration'] for x in anchors if x['tex_label']==r['label']}
    need({principal,*filter(None,r['additional_anchors'].split(' | '))}<=cited,'Body sources '+n)
print('PDF and TeX agree on 492 Lean links, 417 declarations and 58 linked modules.')
print('All 25 index destinations resolve. Verified 18 sections, 89 inline topics and equations 1 through 15.')
print(f'{len(internal)} internal PDF links resolve. All 252 historical references and 37 supplements have targets.')
print('Build, replay and axiom records agree on the checked scope of 68 modules and 1,964 indexed declarations.')
if len(sys.argv)>1:
    native = Path(sys.argv[1])
    for m in modules.values():
        need(digest(native/m['file'])==m['sha256'],'Native file mismatch '+m['module'])
    print('All 68 native source digests match.')
if len(sys.argv)>2:
    old = Path(sys.argv[2])
    for r in archived:
        need(digest(old/r['archive_path'])==r['archive_sha256'],r['archive_path'])
    f0 = old/'Topics/Foundation/paper'
    need(digest(f0/'main.tex')=='fee7cf6f12aa1bd9d7315445b21d1c186ba6bc1cf230bdb889583520c18292c9','Original manuscript')
    need(set(re.findall(r'\\label\{([^}]+)\}',(f0/'main.tex').read_text()))<=set(labels), 'Historical label')
    oldrefs = (f0/'docs/proof_correspondence.md').read_text().splitlines()
    for r in references:
        need('`'+r['declaration']+'`' in oldrefs[int(r['F0_crosswalk_line'])-1],r['declaration'])
    print('Original labels, all 64 archived source digests and 289 crosswalk entries match.')
