"""Static verification of pinned CL-397 records. No archived program is executed."""
from collections import Counter
import csv
import io
import json
import re
import tarfile
import zipfile
from inputs import batch, digest, git, new_dir, new_pin, read, snapshot

base = "a63740334ef141ccc813a6149a1b44d1bad835fb"
evidence = "evidence/chatgpt/cl397-fta-a6374033/"
first = "0ad6f885ab3d391774ca206982826d1b899060e4"
host = "7e49bf0f142ac3fb058cc295956005fd06a76505"
review = "6c7722616ee74e8e0ef168728ac6b24f42722a2c"
first_dir = "evidence/dot/omega-wold-quadratic-review-17dbb7f4/"
host_dir = "evidence/dot/cl397-fta-review-0e2e717c/"

def manifest(raw, get):
    table = {}
    for line in raw.decode().splitlines():
        want, key = line.split("  ", 1)
        assert key not in table and digest(get(key)) == want, key
        table[key] = want
    return set(table)

def host_record(h, prefix, filename, want):
    data = read(h, prefix + filename)
    assert digest(data) == want
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as t:
        items = [m for m in t if m.isfile()]
        files = {m.name: t.extractfile(m).read() for m in items}
        assert len(files) == len(items)
    for k in ("SHA256SUMS", "REPORT_DOT.md"):
        assert files["./" + k] == read(h, prefix + k)
    names = manifest(files["./SHA256SUMS"], files.__getitem__)
    assert names == set(files) - {"./SHA256SUMS"}
    return {k.removeprefix("./"): v for k, v in files.items()}

def record_exit(files, log):
    text = files["independent-replay.log"].decode()
    codes = [l.split()[-1] for l in text.splitlines() if (" EXIT " + log + " ") in l]
    assert codes == ["0"], (log, codes)

def profiles(data):
    result = {}
    for line in data.decode().splitlines():
        if line.startswith("MOD\t"):
            continue
        tag, mod, name, axioms = line.split("\t")
        assert tag == "DECL" and name not in result and axioms.startswith("#[") and axioms.endswith("]")
        profile = tuple(sorted(filter(None, axioms[2:-1].split(", "))))
        assert set(profile) <= {"propext", "Quot.sound"}
        result[name] = profile
    return result

def dependencies(data):
    roots, edges = {}, {}
    for line in data.decode().splitlines():
        tag, name, *rest = line.split("\t")
        if tag == "ROOT":
            assert name not in roots
            roots[name] = int(rest[0])
        else:
            assert tag == "DEP" and rest[1] in {"true", "false"}
            assert (name, rest[0]) not in edges
            edges[name, rest[0]] = rest[1] == "true"
    track = "CNNA.WordPolar.Track."
    f = track + "FTA."
    assert roots == {f + key: size for key, size in [
        ("byDegree",1829), ("fundamental",1837), ("solve",1920), ("approximateMonic",1894), ("viaLists",1952)]}
    forbidden = [track+"ApproximateMonic", track+"from_approximate", f+"producer",
                 f+"approximateMonic", f+"viaLists", "Classical.choice"]
    keys = set(forbidden) | {f+"byDegree", f+"fundamental", f+"namedRoot"}
    assert set(edges) == {(root,name) for root in roots for name in keys}
    yes = {
        "byDegree": {"byDegree"},
        "fundamental": {"byDegree","fundamental"},
        "solve": {"byDegree","namedRoot"},
        "approximateMonic": {"byDegree","namedRoot","producer","approximateMonic"},
        "viaLists": {"byDegree","namedRoot","producer","approximateMonic","viaLists"},
    }
    for start,short in yes.items():
        expected = {f + key for key in short}
        if start in {"approximateMonic","viaLists"}:
            expected.add(track+"ApproximateMonic")
        if start=="viaLists":
            expected.add(track+"from_approximate")
        assert expected=={end for end in keys if edges[f+start,end]}, start

def check():
    earlier = host_record(first, first_dir, "FIRST10_DOT_EVIDENCE.tar.gz",
        "6d9f06164ffac4379964145cf87080b5be879f9ef9d561370d3cc8102d54b993")
    dot = host_record(host, host_dir, "dot-cl397-replay.tar.gz",
        "17865742b3eb933fb7316868e69a47c02637ef8dc406122ff5f00367dc29dbda")
    def published(p):
        return read(new_pin, evidence+p)
    assert len(manifest(published("SHA256SUMS"), published)) == 12
    raw = published("replay-25.zip")
    assert raw == dot["replay-25.zip"]
    assert digest(raw) == "72a3737098d56f11af57df5304654e216844f2d2d86cec5b545593ddbe13abcd"
    assert git("rev-parse", new_pin+"^{tree}").decode().strip() == "e13b70827fb6f2c10909a0cc5837ea16d91c1d11"
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        names = manifest(z.read("SHA256SUMS"), z.read)
        assert len(names) == 70 and len(z.namelist()) == 71 and names == set(z.namelist())-{"SHA256SUMS"}
        logs = lambda k: z.read("logs/"+k)
        for k in ("summary.json","surface.tsv","print-axioms.log","lake.log","fresh.log","execute.log","crosscheck.log"):
            assert logs(k) == published(k)
        assert z.read("crosscheck.py") == published("crosscheck.py")
        report = z.read("REPORT.md").decode()
        for inside, outside in [("README.md","replay-25.zip"),("logs/surface.tsv","surface.tsv"),
                                ("logs/summary.json","summary.json")]:
            assert report.count("]("+inside+")")==1
            report = report.replace("]("+inside+")","](../../../../"+evidence+outside+")")
        assert report.encode() == read(new_pin, new_dir.removesuffix("lean/")+"REPORT.md")
        info = json.loads(logs("summary.json"))
        assert "Lean (version 4.35.0," in info["lean"]
        assert info["proof_modules"] == info["kernel_replays"] == 25
        assert set(info["axioms"]) == {"propext","Quot.sound"}
        prior = {m["module"]:m for m in json.loads(earlier["first-candidate-artifacts.json"])}
        assert len(prior)==10 and len(profiles(earlier["independent-logs/audit.log"]))==368
        for mod in prior:
            for k in ("build","kernel"):
                record_exit(earlier, mod+"."+k+".log")
        reused = set()
        modules = json.loads(dot["candidate-artifacts.json"])
        assert len(modules)==25 and {m[0] for m in modules}==set(info["module_names"])==set(info["source_hashes"])
        for mod, source, artifact, status, _ in modules:
            data = z.read("lean/"+mod+".lean")
            assert read(new_pin, new_dir+mod+".lean")==data
            assert digest(data)==info["source_hashes"][mod]==source
            assert re.fullmatch("[0-9a-f]{64}", artifact)
            assert not re.search(rb"(?m)^\s*import\s+Mathlib|\b(sorry|admit|native_decide|noncomputable)\b",data)
            assert ("Built "+mod+" ") in logs("lake.log").decode()
            kernel = mod+".kernel.log"
            assert logs(kernel).decode().strip() == "replaying "+mod
            if mod in prior:
                assert status == "first-package Build+Kernel PASS"
                assert artifact == prior[mod]["olean_sha256"] and source == prior[mod]["source_sha256"]
                assert digest(logs(kernel)) == prior[mod]["kernel_log_sha256"]
                assert earlier["independent-logs/"+kernel] == dot["reused/"+kernel] == logs(kernel)
                reused.add(mod)
            else:
                assert status == "fresh Build+Kernel PASS"
                record_exit(dot, mod+".build.log")
                record_exit(dot, kernel)
                assert dot["independent-logs/"+kernel] == logs(kernel)
        assert reused == {"Quadratic","Boundaries","Deflation"}
        prior_dir = "candidates/staging/chatgpt/omega-polar-followup-1f91a212/lean/"
        for mod in ("RootChain","RootLimit","LeadingCoefficient","ApproximateSplit"):
            assert z.read("lean/"+mod+".lean")==read("4ce8e38a9bec3a34c797a82a12cbd3ae9ecfedd6",prior_dir+mod+".lean")
        rows = list(csv.DictReader(z.read("dependencies.tsv").decode().splitlines(), delimiter="\t"))
        stock = {key:vals for key,*vals in json.loads(dot["stock-binding.json"])}
        assert len(stock)==len(rows)==len({r["module"] for r in rows})==info["earlier_sources_verified"]==1114
        assert b"Fresh native build PASS 1114" in logs("fresh.log")
        for rev in (base, snapshot):
            inputs = [rev+":"+r["path"] for r in rows]
            for r,(blob,data) in zip(rows,batch(inputs),strict=True):
                sha,oid,olean,*_ = stock[r["module"]]
                assert digest(data)==r["sha256"]==sha and blob==oid
                assert re.fullmatch("[0-9a-f]{64}",olean)
        for k in ("audit.log","print-axioms.log","execute.log"):
            record_exit(dot,k)
            assert dot["independent-logs/"+k]==logs(k)
        declared = profiles(logs("audit.log"))
        assert len(declared)==info["declarations_with_generated"]==879
        assert Counter(declared.values()) == {():336, ("Quot.sound",):185, ("propext",):5,
                                             ("Quot.sound","propext"):353}
        rows = list(csv.DictReader(logs("surface.tsv").decode().splitlines(),delimiter="\t"))
        assert len(rows)==len({r["name"] for r in rows})==info["surface"]==343
        assert sum(r["kind"]=="theorem" for r in rows)==info["theorems"]==231
        for r, line in zip(rows,logs("print-axioms.log").decode().splitlines(),strict=True):
            assert line.startswith("'"+r["name"]+"' ")
            ax = tuple(sorted(filter(None,r["axioms"].split(","))))
            assert declared[r["name"]] == ax
            if ax:
                assert " depends on axioms: [" in line
                assert tuple(sorted(line.split("[")[-1].removesuffix("]").split(", "))) == ax
            else:
                assert line.endswith(" does not depend on any axioms")
        assert logs("execute.log").splitlines()==[b"true"]*9 and info["runtime_probes"]==9
        assert dot["crosscheck.log"]==logs("crosscheck.log")
        record_exit(dot,"proof-dependencies.log")
        dependencies(dot["independent-logs/proof-dependencies.log"])
    external = read(review,"evidence/claude/cl397-fta-review/REPORT.md").decode()
    assert all(t in external for t in (new_pin, "130 s", "71 s", "UnaryPath.concat", "25/25"))
    print("PASS 25 source bindings, 22 fresh and 3 reused host records, 1114 stock bindings at both revisions")
    print("PASS 879 profiles, 343 individual queries, 9 runtime logs, 45 dependency flags")

if __name__=="__main__":
    check()
