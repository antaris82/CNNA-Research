from pathlib import Path
from collections import Counter
import csv
import hashlib
import json
import re
import subprocess
import sys

here = Path(__file__).resolve().parent
def table(path):
    with (here/path).open(encoding="utf-8") as f:
        return list(csv.DictReader(f, delimiter="\t"))

def require(ok, message):
    if not ok:
        raise SystemExit(str(message))

def digest(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()

def manifests(root, name):
    lines = (here/name).read_text().splitlines()
    for line in lines:
        h, file = line.split("  ", 1)
        p = root/file
        require(p.is_file() and h == digest(p), "Digest mismatch "+file)
    print("verified", name, len(lines))

def check_names(text, names):
    found={}
    for n in names:
        xs = re.findall("^'"+re.escape(n)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",text, re.M)
        require(len(xs)==1,"missing or duplicate axiom output for "+n)
        ax = {v.strip() for v in xs[0].split(",") if v.strip()}
        require(ax <= {"propext","Quot.sound"},(n,ax))
        found[n]=ax
    return found

def strip_comments(t):
    parts=[]
    level=0
    for bit in re.split(r"(/-|-\/|--[^\n]*)",t):
        if bit=="/-":
            level+=1
        elif level and bit=="-/":
            level-=1
        elif not level and not bit.startswith("--"):
            parts.append(bit)
        elif level and bit.startswith("--"):
            for op in re.findall(r"/-|-/",bit):
                level+=1 if op=="/-" else -1
    require(not level,"unbalanced Lean comments in lexical check")
    return "".join(parts)

def axiom_join(anchors,results):
    saved = here/"audit/claude-SHA256SUMS"
    require(digest(saved)=="36242e8ecc28b225bd1664f0495125fa83555b0b1c8ef63b846f571fdfb22024","Claude manifest at 489dd5a4")
    hashes={name:h for h,name in (t.split("  ",1) for t in saved.read_text().splitlines())}
    for path in ["bcprobe.log","replay.log"]:
        require(digest(here/("audit/claude-"+path))==hashes[path],path)
    rec={}
    for s in (here/"audit/claude-bcprobe.log").read_text().splitlines():
        m=re.fullmatch(r"(.+?) \| (theorem|def) \| #\[(.*)\]",s)
        require(m,s)
        name,kind,ax=m.groups()
        vals=frozenset(ax.split(", ")) if ax else frozenset()
        require(name not in rec and vals<={"propext","Quot.sound"},s)
        rec[name]=vals
    require(set(rec)=={a["name"] for a in anchors},"Claude names")
    same=0
    missing=[]
    for r in results:
        if r["local_check"]=="replayed":
            ax=set() if r["axioms"]=="none" else set(r["axioms"].split(", "))
            require(rec[r["name"]]==ax,r["name"])
            same+=1
        else:
            require(rec[r["name"]]=={"Quot.sound","propext"},r["name"])
            missing.append(r)
    counts=Counter(", ".join(sorted(v)) or "none" for v in rec.values())
    require(counts=={"none":15,"propext":7,"Quot.sound":35,"Quot.sound, propext":280},"Dot aggregate")
    require((same,len(missing))==(319,18),"historical split")
    require(Counter(r["group"][0] for r in missing)=={"B":15,"C":3},"scope split")
    modules={r["module"] for r in missing}
    expect=modules|{"Phase3_0139.DiagonalReadout","Phase3_0212.NativeSixPfaffian","FirstHitTransfer","ShellCounts"}
    got=re.findall(r"^replaying (\S+)$",(here/"audit/claude-replay.log").read_text(),re.M)
    require(set(got)==expect and len(got)==8,"external replay coverage")
    gaps=table("audit/independent.tsv")
    raw=(here/"audit/claude-bcprobe.log").read_text().splitlines()
    require(len(gaps)==18 and {r["name"] for r in gaps}=={r["name"] for r in missing},"18 line join")
    for g in gaps:
        require(raw[int(g["Claude_log_row"])-1].split(" | ")==[g["name"],"theorem",g["Claude_axioms"]],g["name"])
    native=Counter(r["group"] for r in anchors)
    earlier=Counter(r["group"] for r in results if r["local_check"]=="replayed")
    mathlib=Counter(r["group"] for r in table("comparison.tsv"))
    for row in table("claims.tsv"):
        g=row["group"]
        require(int(row["names"])==native[g]+mathlib[g],g)
        require(int(row["R1_author_replay"])==earlier[g],g)
        require(int(row["R1_author_source_only"])==int(row["names"])-earlier[g],g)
        require(int(row["R1_Claude_axioms"])==int(row["R1_Dot_reported_axioms"])==native[g],g)
        require(int(row["BC_source_only_after_reviews"])==mathlib[g],g)
    print("R1 Claude raw log matched",len(rec),"names,",same,"same local profiles,",len(missing),"additional. Dot aggregate matches.")
    print("R1 external profiles",dict(counts))
    return rec

def revision_checks(root,info):
    extra=table("audit/revision-sources.tsv")
    require(len(extra)==42,"R2 reference count")
    deps={r['path'] for r in table('audit/dependencies.tsv')}
    for row in extra:
        p=root/row["path"]
        i,j=int(row['line']),int(row['end'])
        lines=p.read_text().splitlines()
        require(row['path'] in deps and row["sha256"]==digest(p),"reference file "+str(p))
        require(1<=i<=j<=len(lines) and row['name'] in lines[i-1],row["name"])
        require(row["source"]=="https://github.com/antaris82/CNNA-Research/blob/"+info["commit"]+'/'+row["path"]+f'#L{i}-L{j}',row['source'])
    forms=table("review-form.tsv")
    require(len(forms)==len(table("claims.tsv"))+2,"review form")
    for row in forms:
        require(row["pdf_sha256"]==digest(here/("CNNA_Paper_"+row["group"][0]+"_EN.pdf")),"stale form")
    response=(here/"REVIEW_R2.md").read_text()
    for k in "BC":
        for suffix in [".pdf",".tex"]:
            require(response.count(digest(here/("CNNA_Paper_"+k+"_EN"+suffix)))==1,"R2 response digest")
    for md in here.glob("*.md"):
        for link in re.findall(r"\]\(([^ )]+)\)",md.read_text()):
            if not link.startswith(("https://","http://","#")):
                require((here/link).exists(),"missing linked file "+link)
    print("R2 source passages",len(extra),"hash-bound form entries",len(forms))


def main(root):
    root=root.resolve()
    manifests(here, "SHA256SUMS")
    manifests(root, "audit/source.sha256")
    manifests(root, "audit/comparison.sha256")
    info=json.loads((here/"audit/catalogue.json").read_text())
    require(info['commit']=='d78726ea42cc091791aaee126b2063b10414bc37',"revision")
    for record in json.loads((here/"audit/receipts.json").read_text()).values():
        require(digest(root/record["receipt"])==record["receipt_sha256"],"receipt hash")
        receipt=json.loads((root/record["receipt"]).read_text())
        require(receipt["evidence"]==record["referenced_files"],"receipt binding")
        for p,h in record["referenced_files"].items():
            require(digest(root/p)==h,p)
        entries=json.loads((root/record["integration"]).read_text())
        for p,hashes in record["compared"].items():
            h=(entries["files"][p]["new_sha256"] if "files" in entries
               else entries["source_change"]["new_files"][p])
            require(hashes["actual"]==hashes["expected"]==h==digest(root/p),p)
    print("verified CL-27 and CL-220 receipts and recorded file bindings")
    deps=table('audit/dependencies.tsv')
    seen=set()
    bad=[]
    for row in deps:
        m=row["module"]
        require(m not in seen and set(row['imports'].split(','))-{''} <= seen,m)
        seen.add(m)
        code=strip_comments((root/row['path']).read_text())
        tokens=re.findall(r"\b(?:sorry|admit|sorryAx|native_decide|Classical\.choice|axiom|Mathlib)\b",code)
        if tokens:
            bad.append((m,tokens[:5]))
    require(not bad,bad[:10])
    print("native dependency files",len(seen),"lexical checks clear")
    anchors=table("anchors.tsv")
    comparisons=table("comparison.tsv")
    results=table("audit/results.tsv")
    names={a["name"] for a in anchors}
    require(len(names)==len(anchors)==len(results)==337,"native row counts")
    require(names=={r["name"] for r in results},"native results join")
    require(len(comparisons)==59,"comparison rows")
    require({a['module'] for a in anchors}==set((here/'audit/modules.txt').read_text().split()),'module join')
    groups={a["group"] for a in anchors+comparisons}
    require(groups=={c['group'] for c in table("claims.tsv")},"group join")
    for k in 'BC':
        t=(here/("CNNA_Paper_"+k+"_EN.tex")).read_text().replace(r"\#","#")
        mentions=set(re.findall(r"\\sources\{([BC]\d\d) ",t))
        require(mentions-{g for g in groups if g[0]==k}==({'C21'} if k=='C' else set()),"unknown group")
        require(all(g in mentions for g in groups if g[0]==k),"missing source group")
        linked=set(re.findall(r"\\href\{([^}]+\.lean#L[^}]+)\}",t))
        require(linked and linked<={a["source"] for a in anchors+comparisons if a["group"][0]==k},"unexpected Lean link")
        print(k,"source links",len(linked),"unique")
    for row in anchors+comparisons:
        p=root/row["path"]
        i,j=int(row['line']),int(row['end'])
        lines=p.read_text().splitlines()
        require(row["sha256"]==digest(p) and 1<=i<=j<=len(lines)+1 and row['name'].split('.')[-1] in lines[i-1],row['name'])
        require(row["source"].endswith(info['commit']+'/'+row['path']+f'#L{i}-L{j}'),row['source'])
    log=(here/'audit/kernel.log').read_text()
    local=[r for r in results if r['local_check']=='replayed']
    require(len(local)==319, "local count")
    for r in local:
        require("replaying "+r["module"]+"\n" in log,r["module"])
    local_ax=check_names(log,[r['name'] for r in local])
    check_names((here/'audit/supplements.log').read_text(),
                ['PaperB.gap_split','PaperB.transfer','PaperB.regional','PaperC.sorted_counts'])
    print("historical author run",dict(Counter(r['local_check'] for r in results)))
    profiles=axiom_join(anchors,results)
    require(all(v==profiles[k] for k,v in local_ax.items()),"R1 log vs raw probe")
    fresh=(here/"audit/R2-local.log").read_text()
    expected={r["module"] for r in local}|{"FirstHitTransfer","ShellCounts"}
    covered=re.findall(r"^replaying (\S+)$",fresh,re.M)
    require(set(covered)==expected and len(covered)==130,"local R2 module set")
    require(check_names(fresh,list(local_ax))==local_ax,"R2 profile mismatch")
    supp=["PaperB.gap_split","PaperB.transfer","PaperB.regional","PaperC.sorted_counts"]
    require(check_names(fresh,supp)==check_names((here/"audit/supplements.log").read_text(),supp),"R2 supplements")
    print("R2 transcript matched 128 direct native modules, 319 profiles and four supplementary theorems")
    revision_checks(root,info)
    print("comparison checked at source level",len(comparisons))
    actual=subprocess.check_output([sys.executable,str(here/"check_examples.py")],cwd=here)
    require(actual==(here/'audit/examples.log').read_bytes(),"example drift")
    print("exact examples reproduced. This command does not compile Lean.")
    return profiles

if __name__=="__main__":
    main(Path(sys.argv[1]) if len(sys.argv)>1 else here.parents[2])
