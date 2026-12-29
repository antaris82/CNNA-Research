from pathlib import Path
import csv
import hashlib
import re
import sys
import json

root = Path(__file__).resolve().parent
repo = root.parents[2]

def check(ok, text):
    if not ok:
        raise SystemExit(text)

def table(file):
    with (root/file).open(encoding='utf-8') as fp:
        return list(csv.DictReader(fp, delimiter='\t'))

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

for line in (root/'SHA256SUMS').read_text().splitlines():
    sha, rel = line.split('  ',1)
    check(digest(root/rel)==sha,rel)
audit = json.loads((root/'checks/source_review.json').read_text())
check(not audit['problems'],'author report')
tex = (root/'CNNA_Paper_D2_R2_EN.tex').read_text()
md = (root/'CNNA_Paper_D2_R2_EN.md').read_text()
links = table('checks/links.tsv')
urls = [e['url'] for e in links]
check([u.replace(r'\#','#') for u in re.findall(r'\\href\{([^}]+)\}',tex)]==urls,'TeX link order')
check(re.findall(r'\]\((https:[^)]+)\)',md)==urls,'Markdown link order')
check(len(urls)==288 and len(set(urls))==284,'link count')
check(len(re.findall(r'\\section\{',tex))==21,'section count')
check(len(re.findall(r'\\begin\{(?:theorem|prop|cor)\}',tex))==13,'result count')
check(len(re.findall(r'\\begin\{proof\}',tex))==13,'proof count')
check(len(set(re.findall(r'\\label\{([^}]+)\}',tex)))==20,'label count')
check(set(re.findall(r'\\(?:eqref|ref)\{([^}]+)\}',tex))<=set(re.findall(r'\\label\{([^}]+)\}',tex)),'references')
for file, cnt in [('checks/claims.tsv',487),('checks/bridge.tsv',16),('declarations.tsv',133)]:
    rows = table(file)
    check(len(rows)==cnt,file)
    for r in rows:
        path = (root if file=='declarations.tsv' else repo)/r['path']
        check(digest(path)==r['sha256'],str(path))
        section = path.read_text().splitlines()[int(r['first'])-1:int(r['last'])]
        name = r.get('name') or r['declaration']
        check(name.split('.')[-1] in '\n'.join(section),name)
for r in links:
    if r['layer'] in ('edition','literature'):
        continue
    ref,path,lo,hi = re.search(r'/blob/([0-9a-f]{40})/(.+?)#L(\d+)-L(\d+)$', r['url']).groups()
    expected = audit['code_commit'] if r['layer']=='R2-draft' else audit['source_pin']
    check(ref==expected,'anchor pin')
    check(digest(repo/path)==r['sha256'],path)
    excerpt = (repo/path).read_text().splitlines()[int(lo)-1:int(hi)]
    check(len(excerpt)==int(hi)-int(lo)+1,path)
    for name in r['declaration'].split(' / '):
        check(name.split('.')[-1] in '\n'.join(excerpt),name)

print('Source and anchor checks passed. No Lean execution in this check.')
if '--pdf' in sys.argv:
    import fitz
    pdf = root/'CNNA_Paper_D2_R2_EN.pdf'
    doc = fitz.open(pdf)
    uris = {a.get('uri') for pg in doc for a in pg.get_links() if a.get('uri')}
    missing = set(urls)-uris
    check(not missing,'Unresolved PDF URLs '+repr(sorted(missing)))
    text = '\n'.join(p.get_text() for p in doc)
    check('??' not in text,'Unresolved PDF references')
    check(len(doc)>=21,'Pagination')
    for pg in doc:
        check(pg.get_text().strip(),'Empty page '+str(pg.number+1))
    print(len(doc),'pages',len(uris),'unique URLs',digest(pdf))
