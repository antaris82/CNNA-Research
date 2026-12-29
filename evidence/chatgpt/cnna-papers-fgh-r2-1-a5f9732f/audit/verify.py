"""Verify the R2.1 source links, manuscript bytes and Born study route. No Lean execution."""
from pathlib import Path
import collections, csv, hashlib, re, subprocess, sys

if not __debug__:
    raise SystemExit("Run without -O")
audit = Path(__file__).resolve().parent
package = audit.parent
root = package.parents[2]
original = package.parent / "cnna-paper-fgh-d78726ea"
source = "d78726ea42cc091791aaee126b2063b10414bc37"
r1 = "de54793a87398c585cfce49455d663c1b1bd7002"
def rows(p):
    with p.open(encoding="utf-8") as f:
        return list(csv.DictReader(f, delimiter="\t"))
def digest(data):
    return hashlib.sha256(data).hexdigest()
def pinned(path, expected):
    data = (root / path).read_bytes()
    assert digest(data) == expected, path
    return data
def verify():
    subprocess.run(["git","merge-base","--is-ancestor",r1,"HEAD"],cwd=root,check=True)
    for folder in (original, package):
        for line in (folder / "SHA256SUMS").read_text().splitlines():
            sha, path = line.split("  ", 1)
            if folder == package and "--rebuilt" in sys.argv and path.endswith(".pdf"):
                continue
            assert digest((folder / path).read_bytes()) == sha, path
    assert (root / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.35.0"
    links = rows(audit / "anchors.tsv")
    prior = rows(original / "audit/anchors.tsv")
    def ids(rr):
        return collections.Counter((v["group"],v["module"],v["path"],v["line"],v["fqn"],v["sha256"]) for v in rr)
    assert ids(prior) == ids(x for x in links if x["origin"]=="R1")
    assert len(links)==520 and len(prior)==508 and len({x["fqn"] for x in links})==519
    sources = {}
    for x in links:
        p = x["path"]
        if p not in sources:
            sources[p] = pinned(p,x["sha256"])
        assert digest(sources[p]) == x["sha256"]
        line = sources[p].decode().splitlines()[int(x["line"])-1]
        assert re.search(r"\b"+x["kind"]+r" +(?:[\w.]+\.)?"+re.escape(x["name"])+r"(?=\s|$|\(|:)",line), x
        assert x["fqn"].split(".")[-1] == x["name"]
    assert len(sources) == 179
    added = [x for x in links if x["origin"]=="R2.1"]
    assert [x["fqn"] for x in added] == ["LocalStar.Rootless.p3psWord"]
    extra = [x for x in links if x["origin"]=="R2"]
    assert len(extra)==11 and len({x["module"] for x in extra})==7
    probes = (audit / "probes.md").read_text()
    for x in extra + added:
        snippet = "#check "+x["fqn"]+"\n#print axioms "+x["fqn"]+"\n"
        assert probes.count(snippet)==1, x["fqn"]
    for letter,n in zip("FGH",(181,110,229)):
        stem = package / ("CNNA_Paper_"+letter+"_EN")
        tex = stem.with_suffix(".tex").read_text()
        md = stem.with_suffix(".md").read_text()
        if "--pdf" in sys.argv:
            import fitz
            with fitz.open(stem.with_suffix(".pdf")) as pdf:
                assert all("??" not in p.get_text() for p in pdf)
                if "--rebuilt" not in sys.argv:
                    assert len(pdf)=={"F":11,"G":10,"H":12}[letter]
                uris = {u["uri"] for p in pdf for u in p.get_links() if "uri" in u}
        if letter=="F":
            assert "The rightmost letter acts first" not in tex+md
            assert "U=R_0 R_j R_i" in tex and "U=R_0 R_j R_i" in md
        if letter=="H":
            assert "further subsequence" in tex and "further subsequence" in md
        current = [x for x in links if x["group"][0]==letter]
        assert len(current)==tex.count(r"\src{")==n
        for x in current:
            group = "Lean "+x["group"]
            url = "https://github.com/antaris82/CNNA-Research/blob/"+source+"/"+x["path"]+"#L"+x["line"]
            line = tex[tex.index(r"\sources{"+group+"}"):].splitlines()[0]
            assert url.replace("#",r"\#")+"}{"+x["name"]+"}" in line, x
            assert url in md[md.index("> **"+group+"**"):].splitlines()[0]
            if "--pdf" in sys.argv:
                assert url in uris,url
        print(letter,n,"links verified")
    mapped = rows(audit / "born-map.tsv")
    by_name = {v["study"]:v["integrated"] for v in mapped}
    assert len(mapped)==len(by_name)==len(set(by_name.values()))==55
    def split(data):
        return re.sub(rb"^import .*\n",b"",data,flags=re.M), re.findall(r"^import (\S+)",data.decode(),re.M)
    for x in mapped:
        u,a = split(pinned(x["study_path"],x["study_sha256"]))
        v,b = split(pinned(x["integrated_path"],x["integrated_sha256"]))
        assert u==v and digest(u)==x["body_sha256"]
        assert [by_name.get(t,t) for t in a]==b, x["study"]
    route = rows(audit / "born-route.tsv")
    seen=set()
    for x in route:
        k=x["module"]
        assert k not in seen
        if x["role"]=="alias":
            assert x["imports"]==by_name[k]
            assert digest(("import "+x["imports"]+"\n").encode())==x["sha256"]
        else:
            body,imports=split(pinned(x["path"],x["sha256"]))
            assert imports==x["imports"].split() and set(imports)<=seen
        seen.add(k)
    assert {x["module"] for x in route if x["role"]=="alias"}=={"AtomTests","BornWeak","NativeEuler"}
    assert {x["module"] for x in route if x["role"]=="target"}=={"BornThreshold","BornCriterion","NeighborBalance"}
    assert len(route)==11
    print("55 ordered substitutions, 3 import aliases and 8 unchanged study sources verified")
if __name__=="__main__":
    verify()
