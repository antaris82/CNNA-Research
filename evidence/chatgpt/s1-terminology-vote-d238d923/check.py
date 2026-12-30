"""Offline checks for the terminology ballot. Normal mode does not write files."""
import argparse
import csv
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess as sp
import unicodedata

base = 'd238d9234a2e25dc6484063c224bd1a1b9071087'
other = 'afa4a224bef9ecf47fbb3500f035bb773e5b3c69'
early = 'c502ae5d8ab9e0665750a0d6ca18f1b75b2049bf'
url = 'https://github.com/antaris82/CNNA-Research/blob/' + base + '/'
folder = Path(__file__).resolve().parent
study = 'papers/X.1/Study/'
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument('repo', type=Path)
cli.add_argument('--pdf', action='store_true', help='Also extract text with PyMuPDF')
cli.add_argument('--render', type=Path, help='Generate the derived tables in a NEW directory')
opt = cli.parse_args()
if opt.render:
    opt.render.mkdir(exist_ok=False)

def require(condition, reason):
    if not condition:
        raise ValueError(reason)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob(path, version=base):
    return sp.check_output(['git', '-C', str(opt.repo), 'show', version + ':' + path])

def rows(raw):
    return list(csv.DictReader(io.StringIO(raw.decode()), delimiter='\t', quoting=csv.QUOTE_NONE))

def load(name, key):
    values = rows((folder / (name + '.tsv')).read_bytes())
    index = {x[key]: x for x in values}
    require(len(index) == len(values) and all(all(x.values()) and None not in x for x in values), name)
    return index

def compare(name, items):
    data = ('\n'.join(items).rstrip() + '\n').encode()
    if opt.render:
        (opt.render / name).write_bytes(data)
    else:
        require((folder / name).read_bytes() == data, 'stale table ' + name)
    print(name, len(data), 'bytes', sha(data))

def series(version):
    items = [x for x in rows(blob('papers/SERIES.tsv', version)) if x['status'] == 'review']
    require(len(items) == len({x['number'] for x in items}) == 14, version)
    return {x['number']: x for x in items}

def norm(s):
    t = unicodedata.normalize('NFKC', s).translate(str.maketrans('‐‑−–—', '-----'))
    return ' '.join(t.replace('\xad', '').split())

def core_counts(text):
    pats = [r'\bnative (?:Lean )?candidates?\b', r'\bCL[- ]?\d+(?:-\d+)?\b', r'\bffHistoryRawEntry\b']
    return tuple(len(re.findall(p, norm(text), re.I)) for p in pats)

def clean(text):
    text = text.split(r'\begin{document}', 1)[-1]
    result = []
    for line in text.splitlines():
        s = re.split(r'(?<!\\)%', line, 1)[0]
        s = re.sub(r'(?:https?://|\\repo/)[^}\s]+', ' ', s)
        s = re.sub(r'\\(?:ref|eqref|label|cite|url|pageref|autoref|bibitem)\{[^}]*\}', ' ', s)
        s = re.sub(r'\\hyperref\[[^]]+\]|anchor\s*=\s*[\w.]+', ' ', s)
        s = re.sub(r'\\(?:textbf|emph|textsf|textit|texttt|markit|kicker)\b', ' ', s)
        result.append(norm(s))
    return result

sources, terms, changes = load('quellen', 'paper'), load('begriffe', 'id'), load('aenderungen', 'id')
reg = series(base)
require(set(sources) == set(reg) | {'X.1', 'Y.1'}, 'panel')
require(len(terms) == len({x['englisch'].casefold() for x in terms.values()}) == 140, 'term count or name')
blocks = {'R':'Einführung und Verweise', 'M':'Mathematische Aussagen', 'T':'Transport und Speicherung',
          'Z':'Zähler und Messung', 'P':'Belege und Prüfstatus', 'X':'Fallstudie und Leitfaden'}
require(list(changes) == [k + f'{j+1:02d}' for k,n in zip(blocks,[12,8,8,8,11,2]) for j in range(n)], 'IDs')
texts, line_text, raw_lines = {}, {}, {}
expected = {'A.2':(9,0,0),'B.1':(6,0,0),'C.1':(0,0,1),'Z.1':(1,3,0)}
for doc, rec in sources.items():
    path = rec['tex']
    if doc in reg:
        row = reg[doc]
        require(path == 'papers/'+row['source'] and path[:-3]+'pdf' == 'papers/'+row['pdf'], doc)
        require([rec['tex_sha256'],rec['pdf_sha256']] == [row['source_sha256'],row['pdf_sha256']], doc)
    for ext in ('tex','pdf'):
        p = path[:-3]+ext
        raw = blob(p)
        require(sha(raw) == rec[ext+'_sha256'] and blob(p,other) == raw, p)
        if ext == 'tex':
            text = texts[doc] = raw.decode()
            raw_lines[doc] = text.splitlines()
            before = text.split(r'\begin{document}',1)[0].count('\n') if r'\begin{document}' in text else 0
            line_text[doc] = [''] * before + clean(text)
            require(len(line_text[doc]) == len(raw_lines[doc]), 'source alignment '+doc)
        elif opt.pdf:
            import fitz
            with fitz.open(stream=raw,filetype='pdf') as pdf:
                require([len(pdf),len(pdf.get_toc())] == [int(rec['seiten']),int(rec['lesezeichen'])], doc)
                vis = ' '.join(pg.get_text(flags=fitz.TEXTFLAGS_TEXT|fitz.TEXT_DEHYPHENATE) for pg in pdf)
                if doc in reg:
                    require(core_counts(vis) == expected.get(doc,(0,0,0)), 'print '+doc+' '+str(core_counts(vis)))
print('14 + 2 pairs identical at both revisions. PDF text checks', opt.pdf)

def location(key):
    m = re.fullmatch(r'([A-Z]\.\d)@(\d+)(?:-(\d+))?',key)
    require(m, key)
    doc, a, b = m.groups()
    first, last = int(a), int(b or a)
    require(1 <= first <= last <= len(raw_lines[doc]) and any(
        x.strip() and not x.startswith('%') for x in raw_lines[doc][first-1:last]), key)
    return doc,first,last

def link(key):
    doc,a,b = location(key)
    heading = doc+' '+str(a)+(f'–{b}' if b>a else '')
    anchor = f'#L{a}'+(f'-L{b}' if b>a else '')
    return f'[{heading}]({url}{sources[doc]["tex"]}{anchor})'

def refs(names):
    return ' · '.join(f'[{k}](BEGRIFFE.md#term-{k})' for k in names)

action_doc = ['# Änderungsliste zur Einzelabstimmung','',
    'Die Stellenlinks führen in die geprüften Ausgangstexte. Zeilenangaben sind noch keine Satzanker. Die englischen Wendungen gelten für die jeweils bezeichnete Passage. Voraussetzung ist die [Verweisregel](README.md) auch für alle weiteren Vorkommen.','',
    'C1–C13 entsprechen Claudes A1–A13, C-B seinen weiteren Funden. D1–D10 zählen Dots Tabellenzeilen in der veröffentlichten Reihenfolge, D+ seinen Nachtrag. G bezeichnet die unabhängige ChatGPT-Prüfung. Die Kürzel benennen die Herkunft eines Befunds. Über den zusammengeführten Wortlaut wird erst abgestimmt.','']
reverse = {k:[] for k in terms}
areas = {d:[] for d in sources}
for prefix, title in blocks.items():
    action_doc += [f'## {prefix} · {title}','']
    for k,item in changes.items():
        if k[0] != prefix:
            continue
        spots = item['stellen'].split()
        keys = item['begriffe'].split()
        require(len(set(spots)) == len(spots) and len(set(keys)) == len(keys), k)
        for t in keys:
            reverse[t].append(k)
        for paper in {location(key)[0] for key in spots}:
            areas[paper].append(k)
        action_doc += ['### '+k,'',' · '.join(map(link,spots)),'',item['beschluss'],'',
                       '**Ziele**  '+refs(keys),'','**Befund**  '+item['herkunft'],'']
require(all(areas.values()), 'missing paper')
action_doc += ['## Nach Paper','','| Ausgangstext | Einzelbeschlüsse |','|---|---|']
for d,ids in areas.items():
    action_doc.append('| ['+Path(sources[d]['tex']).stem+']('+url+sources[d]['tex']+') | '+
                      ' · '.join(f'[{k}](#{k.lower()})' for k in ids)+' |')
compare('AENDERUNGEN.md',[x.rstrip() for x in action_doc])

term_doc = ['# Zielverzeichnis zur Abstimmung','',
    'Jede Überschrift ist die vorgeschlagene eindeutige Zielkennung. Der Link zeigt die Stelle, an der der Begriff stehen soll. Der Hinweis grenzt die Bedeutung für die Redaktion ein. Die Hinweise werden nicht als zweites Glossar abgedruckt. [Weitere Textstellen](verweise.tsv) · [Einzelbeschlüsse](AENDERUNGEN.md)','']
matrix = ['id\tdefinitionsort\tpaper\tpruefzeilen']
for doc in sources:
    term_doc += ['## '+doc,'']
    for k,item in terms.items():
        d,a,b = location(item['ziel'])
        if d != doc:
            continue
        require(re.fullmatch(r'[a-z][a-z-]*\d*',k), k)
        decisions = ' · '.join(f'[{n}](AENDERUNGEN.md#{n.lower()})' for n in reverse[k])
        term_doc += ['### term-'+k,'','**'+item['englisch']+'** · '+link(item['ziel'])+
                     (' · '+decisions if decisions else ' · [Grundregel](README.md)'),'',item['geltung'],'']
        rx = re.compile(r'(?<![A-Za-z])(?:'+item['suchmuster']+r')(?![A-Za-z])',re.I)
        for paper, lines in line_text.items():
            hits = [str(n) for n,s in enumerate(lines,1) if not (paper==d and a<=n<=b) and rx.search(s)]
            if hits:
                matrix.append('\t'.join([k,item['ziel'],paper,','.join(hits)]))
compare('BEGRIFFE.md',term_doc)
compare('verweise.tsv',matrix)
print(len(terms),'IDs,',len(changes),'motions,',sum(len(r['stellen'].split()) for r in changes.values()),
      'ranges,',len(matrix)-1,'term-paper rows,',sum(1+r.count(',') for r in matrix[1:]),'term-line pairs')

def phase():
    def dot(u,v):
        return sum(a*b for a,b in zip(u,v))
    def h(u,v):
        a,b,c,d = u
        return dot(u,v),dot((-b,a,-d,c),v)
    def mul(z,w):
        a,b = z
        c,d = w
        return a*c-b*d,a*d+b*c
    a,b,f = (1,0,0,0),(1,0,1,0),(1,0,0,1)
    prod = mul(mul(h(a,b),h(b,f)),h(f,a))
    den = dot(a,a)*dot(b,b)*dot(f,f)
    rev = mul(mul(h(b,a),h(f,b)),h(a,f))
    require((prod,rev,den) == ((1,1),(1,-1),4) and 8*dot(prod,prod)==8*dot(rev,rev)==den**2, 'phase')
phase()
print('M04 exact products (1+i)/4, (1-i)/4, squared norm 1/8')

inv = {x['path'] for x in rows(blob(study+'inputs/path_inventory.tsv')) if x["category"] in {"native_configured","comparison_configured","other_main_lean_path"}}
require(len(inv) == 6219,'inventory')
pattern = re.compile(r'https://github\.com/antaris82/CNNA-Research/blob/([0-9a-f]{40})/([^{}\s]+?\.lean)(?:\\?#L(\d+)(?:-L(\d+))?)?')
def coverage(files, expected_counts):
    links = []
    for src in files:
        found = [(rev,p,a,b or a) for rev,p,a,b in pattern.findall(src)]
        require(len(found) == len(re.findall(r'https://[^\s{}]+\.lean',src)), 'unbound source')
        links.extend(found)
    paths = {v[1] for v in links}
    res = (len(links),len(set(links)),len(paths),len(paths&inv),len(paths-inv))
    require(res == expected_counts, res)
    print('X01', res)

def census(version, spec, expected_counts):
    require(len(spec)==14, 'selection')
    inputs = []
    for path, digest in spec:
        data = blob('papers/'+path,version)
        require(sha(data) == digest, path)
        inputs.append(data.decode())
    coverage(inputs,expected_counts)

census(early, [(r['source'],r['source_sha256']) for r in series(early).values()], (2839,2533,985,837,148))
census(base, [(r['path'],r['sha256']) for r in rows(blob(study+'inputs/sources.tsv'))], (2863,2557,995,847,148))
record = json.loads(blob(study+'results.json'))['coverage']
require([record[k] for k in ['occurrences','targets','paths','other_revisions']] == [2863,2557,995,148], 'study')
coverage([texts[k] for k in reg], (2910,2602,1023,849,174))
print('PASS for the input checks and ballot tables. No revised manuscript tested.')
