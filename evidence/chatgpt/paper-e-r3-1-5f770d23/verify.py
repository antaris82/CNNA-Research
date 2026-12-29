"""Audit the Paper E source links. Run with --repo for the pinned Lean and evidence files."""
import argparse
import base64
import csv
import gzip
import hashlib
import json
import re
import subprocess
from collections import Counter
from functools import lru_cache
from pathlib import Path
import fitz

HERE = Path(__file__).resolve().parent
B = "d78726ea42cc091791aaee126b2063b10414bc37"
H = "e43c4db46ade7de13253370d911426d110a5684b"
R2 = "4cdf6e3f827d80365bea7019fc6ecbe928d6efa5"
ROOT = "https://github.com/antaris82/CNNA-Research/blob/"
CODE = "knowledge/reports/PAPER_E/two_channel_prototype/check_numbers.py"
CONTROL = f"{ROOT}{R2}/{CODE}#L197-L237"
URL = re.compile(r'https://github\.com/antaris82/CNNA-Research/blob/[^{}\s)]+\.lean#L\d+-L\d+')
AX = re.compile(r"'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)")
DECL = re.compile(r"^(?:@\[.*?\]\s+)?(?:(?:protected|noncomputable|public|private|unsafe|local|partial|meta)\s+)*(theorem|lemma)\s+([\w'.₀-₉]+)")

def ensure(ok, detail):
    if not ok:
        raise ValueError(detail)

def digest(b):
    return hashlib.sha256(b).hexdigest()

def content(file):
    return (HERE / file).read_text(encoding="utf-8")

def check_docs(rows, pdf):
    tex = [(f"{s}.tex",content(f"{s}.tex").replace(r"\#","#"))
           for s in re.findall(r"\\input\{([^}]+)\}",content('main.tex'))]
    md = content("Manuscript.md")
    urls = [r["url"] for r in rows]
    ensure([int(r['number']) for r in rows] == list(range(1,254)), "entry numbers")
    ensure([u for f,t in tex for u in URL.findall(t)] == urls, "TeX link order")
    ensure(URL.findall(md) == urls, "Markdown link order")
    ensure(len(urls) == 253 and len(set(urls)) == 234, "link totals")
    before = dict(tex)
    marks = []
    for r in rows:
        ensure(r["commit"] == (H if r["status"]=="archive" else B), r["number"])
        target = f"{ROOT}{r['commit']}/{r['path']}#L{r['first']}-L{r['last']}"
        ensure(target == r["url"], target)
        lab = r["label"]
        line = before[r["tex"]].splitlines()[int(r["tex_line"])-1].replace('~',' ')
        ensure("{"+target+"}{"+lab+"}" in line, (lab,'TeX'))
        ensure("["+lab+"]("+target+")" in md, (lab,'Markdown'))
    index_destinations = []
    with fitz.open(pdf) as doc:
        for page in doc:
            for a in page.get_links():
                if a.get("page")==43:
                    index_destinations.append((page.number+1,a.get('nameddest',a.get('page'))))
                u = a.get("uri","")
                if ".lean" in u or u == CONTROL:
                    ensure(page.rect.contains(a['from']),u)
                    marks.append((page.number+1,u))
    ensure(Counter((int(r["page"]),r["url"]) for r in rows) ==
           Counter((p,u) for p,u in marks if ".lean" in u), "PDF pages or URLs")
    ensure(sum(t.count(CONTROL) for f,t in tex)==md.count(CONTROL)==sum(u==CONTROL for page,u in marks)==1, "7.1 check")
    cl_rows = [r for r in rows if re.fullmatch(r'CL-\d+', r["label"])]
    ids = {r["label"] for r in cl_rows}
    ensure(len(cl_rows)==13 and ids=={"CL-"+str(i) for i in [313,321,324,325,327,328,329,330,331,332,333]}, "index scope")
    refs = re.findall(r'\[(CL-\d+)\]\(#paper-app-clmap\)',md)
    ensure(set(refs)==ids and len(refs)==14 and md.count('<a name="paper-app-clmap"></a>')==1, "internal CL links")
    ensure(len(index_destinations)==len(refs)+1 and len({dest for p,dest in index_destinations})==1, "PDF CL destinations")
    ensure({int(r["page"]) for r in cl_rows}=={44}, "CL page")
    for r in cl_rows:
        cl = r['label']
        partial = cl in {'CL-325','CL-327','CL-331','CL-333'}
        line = before[r["tex"]].splitlines()[int(r["tex_line"])-1]
        ensure(r["tex"]=="index.tex" and (" & Partial & " if partial else " & Integrated & ") in line, cl)
        ensure((r["path"].startswith(f"candidates/{cl}/") and r["status"]=="partial") if partial else r["status"]=="integrated", cl)
    print("CL index",len(ids),"distinct entries,",len(cl_rows),"linked statements,",len(refs),"internal references")
    seen = {r["declaration"]:r for r in rows}
    ensure(len(seen)==234, "declaration count")
    entries = list(seen.values())
    print("Matching links in TeX, Markdown and PDF",len(rows),"unique declarations",len(seen))
    print("Source files",len(set(r['path'] for r in entries)),dict(Counter(r['status'] for r in entries)))
    print("Scope of axiom reports",dict(Counter(r['axiom_scope'] for r in entries)))
    replay = {s.split()[1] for s in content("checks/leanchecker.log").splitlines() if s.startswith('replaying ')}
    ax = {n:a or 'none' for n,a in AX.findall(content("checks/axioms.log"))}
    fresh = {r["declaration"]:r for r in entries if r['fresh_replay']=='yes'}
    ensure(len(fresh)==26 and set(fresh)==set(ax), "recent axiom sample")
    ensure(len(replay)==19 and replay=={r["module"] for r in fresh.values()}, "recent replay sample")
    ensure({k:v['axioms'] for k,v in fresh.items()}==ax, "recent and recorded axiom profiles")
    print("New local replay logs",len(replay),"modules and",len(ax),"named axiom checks")
    return entries

def declarations(lines, start, end):
    ns = []
    for i, line in enumerate(lines[:end],1):
        m = re.match(r'^namespace\s+([^\s]+)',line)
        if m:
            ns.append(m[1])
        if line.startswith("end ") and ns and line.split()[1]==ns[-1]:
            ns.pop()
        d = DECL.match(line)
        if d and i >= start:
            yield ".".join(ns+[d[2]])

def check_repo(repo,rows):
    @lru_cache(maxsize=None)
    def read(rev,path):
        ensure(re.fullmatch(r"[a-f0-9]{40}",rev),rev)
        return subprocess.check_output(["git","-C",str(repo),"cat-file","blob",rev+":"+path])
    @lru_cache(maxsize=None)
    def lines(rev,path):
        return read(rev,path).decode("utf-8").splitlines()
    @lru_cache(maxsize=None)
    def migration(num):
        stem = "knowledge/config_migrations/"+num
        cfg = json.loads(read(B,stem+".json"))
        for file,expected in cfg["evidence"].items():
            ensure(digest(read(B,stem+"/"+file))==expected, (num,file))
        run = json.loads(read(B,stem+"/RUN.json"))
        ensure(run['source_commit']==cfg['host_commit'],num)
        for k in ['build_exit','leanchecker_exit','export_exit','all_constants_exit','endpoint_exit']:
            ensure(run[k]==0,(num,k))
        return cfg
    @lru_cache(maxsize=None)
    def supplementary(pattern):
        folder = pattern.rsplit("/",1)[0]+"/"
        def parts(stem,suffix,count):
            for i in range(1,count+1):
                yield read(B,folder+stem+f"-{i:02}."+suffix)
        def keyed(stem):
            return {s.split("\t")[0]:s.split("\t")[1:] for raw in parts(stem,'tsv',5)
                    for s in raw.decode().splitlines() if s}
        chunks = b''.join(parts("axioms-all-tsv-gzip-base64",'txt',9))
        return (gzip.decompress(base64.b64decode(chunks)).decode().splitlines(),
                keyed("flat-sources"),keyed("compiled-hashes"))
    parent = "5f770d236cd4eb153b18e69a99b94701edb2424e"
    def base_rows(table):
        path = "evidence/chatgpt/papers-a-d1-e-r3-20261229/checks/E/"+table+".tsv"
        return list(csv.DictReader(lines(parent,path),delimiter="\t"))
    modules = base_rows("modules")
    for item in modules:
        ensure(digest(read(B,item["path"]))==item["sha256"],item["module"])
    attempts = base_rows("attempts")
    cnt = 0
    for item in attempts:
        path = item["manifest"]
        raw = read(B,path)
        ensure(digest(raw)==item["sha256"],path)
        manifest = json.loads(raw)
        ensure(manifest["change_id"]==item["id"] and manifest["claim_id"]==item["claim"],path)
        files = manifest["files"]
        ensure(len(files)==int(item["files"]),path)
        for file,expected in files.items():
            f = str(Path(path).parent/file)
            ensure(digest(read(B,f))==expected,f)
            cnt += 1
    ensure((len(modules),len(attempts),cnt)==(231,16,853),"R3 evidence scope")
    print("R3 inventories checked",len(modules),"modules,",len(attempts),"candidate manifests,",cnt,"file hashes")
    ensure(read(R2,CODE)==(HERE/"check_numbers.py").read_bytes(),"control source")
    ensure(lines(R2,CODE)[196].startswith("def seven_blocks("),"control range")
    for r in rows:
        rev,path,decl,mod = (r[k] for k in ("commit","path","declaration","module"))
        src = read(rev,path)
        first,last = int(r['first']),int(r['last'])
        ss = lines(rev,path)
        ensure(1<=first<=last<=len(ss),decl)
        section = "\n".join(ss[first-1:last])
        ensure(digest(src)==r['sha256'] and digest(section.encode())==r['range_sha256'],decl)
        ensure(list(declarations(ss,first,last))==[decl],decl)
        ensure(not re.search(r"\b(?:sorry|admit|native_decide|axiom)\b",section),decl)
        ensure(not re.search(rb"(?m)^\s*(?:(?:public|meta) )*import (?:all )?Mathlib",src),path)
        replay = lines(rev,r['kernel_log'])
        marker = replay[int(r['kernel_line'])-1].strip()
        if r['status']=='integrated':
            cfg = migration(r['provenance'])
            ensure('leanchecker_exit' in marker and cfg['modules'][mod]==path,decl)
            ensure(src==read(cfg['host_commit'],path),decl)
        else:
            ensure(marker.split()[:2]==['replaying',mod],decl)
        ac,log,num = r["axiom_commit"],r["axiom_log"],int(r["axiom_line"])
        if r["axiom_scope"]=='individual':
            hit = AX.search(lines(ac,log)[num-1])
            ensure(hit and hit[1]==decl and (hit[2] or "none")==r["axioms"],decl)
        elif r["axiom_scope"]=='individual-CL333':
            ensure(ac==B and rev==H,decl)
            ax,flat,compiled = supplementary(log)
            ensure(flat[mod]==[r['sha256'],'git',rev,path] and compiled[mod][0]==r["sha256"],decl)
            m,name,aa = ax[num-1].split("\t")
            ensure(m==mod and name==decl and (aa.strip("[]") or 'none')==r["axioms"],decl)
        elif r['axiom_scope']=='group':
            block = lines(ac,log)
            size = sum(t.startswith("replaying ") for t in replay)
            ensure(block[0].startswith(f"modules={size} ") and block[1].startswith("Quot.sound: ")
                   and block[2].startswith("propext: ") and r['axioms']=="group only",decl)
            continue
        else:
            raise ValueError(decl)
        ensure(set(r['axioms'].split(', '))<={'propext','Quot.sound','none'},decl)
    print("Verified pinned sources, line ranges, declaration names, evidence and control",len(rows))

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo",type=Path,help="Local full clone of antaris82/CNNA-Research")
    parser.add_argument("--pdf",type=Path,default=HERE/"CNNA_Paper_E_R3_1_Lean.pdf")
    args=parser.parse_args()
    with (HERE/"anchors.tsv").open(encoding="utf-8",newline="") as f:
        unique=check_docs(list(csv.DictReader(f,delimiter="\t")),args.pdf)
    if args.repo:
        check_repo(args.repo,unique)
    else:
        print("Offline document check only. Add --repo to check the pinned Git objects.")
    print("PASS")
