from collections import Counter
import csv
from hashlib import sha1, sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import fitz

here = Path(__file__).resolve().parent
root = here.parents[2]
papers = root / "papers"
replay = root / "candidates/staging/chatgpt/series-d2-replay-7ccf5859"
base = "https://github.com/antaris82/CNNA-Research/"
series = base + "tree/evidence/chatgpt/series-s1-7ccf5859/papers/"
if not __debug__:
    raise RuntimeError("Run with assertions enabled")

def rows(file):
    return list(csv.DictReader(file.read_text(encoding="utf-8").splitlines(), delimiter="\t"))

def blob(buf):
    return sha1(b"blob " + str(len(buf)).encode() + b"\0" + buf).hexdigest()

def node(script):
    return json.loads(subprocess.check_output(["node", str(papers / script)], cwd=root))

def github_kind(url):
    if ".lean" in url:
        return "lean"
    if "/issues/" in url:
        return "issue"
    return "file" if "/blob/" in url else "directory"

def angle_division(dot):
    anchors = rows(papers / "D.2/division-anchors.tsv")
    probe = (papers / "D.2/DivideProbe.lean").read_text()
    source = (replay / "AngleDivide.lean").read_bytes()
    declarations = source.decode().splitlines()
    assert len(anchors) == 13 and declarations[0] == "import AngleRadianCost"
    expected = {}
    for row in anchors:
        name = row["declaration"]
        assert row["file_sha256"] == sha256(source).hexdigest()
        assert row["git_blob"] == blob(source)
        assert row["pinned_source"] == base + "blob/b383e897cf8ec7856613da2328c0e206367b221e/evidence/claude/d2-radian-57f9ec26/AngleDivide.lean#L" + row["line"]
        assert declarations[int(row["line"])-1].startswith(row["kind"] + " " + name.split(".")[-1] + " ")
        assert name not in expected
        expected[name] = [] if row["axioms"] == "none" else sorted(row["axioms"].split())
        assert set(expected[name]) <= {"propext","Quot.sound"}
    def check_probe(s):
        assert re.findall(r"^#check @?(\S+)$",s,re.M) == list(expected)
        assert re.findall(r"^#print axioms (\S+)$",s,re.M) == list(expected)
    check_probe(probe)
    if dot:
        assert (dot / "src/AngleDivide.lean").read_bytes() == source
        for line in (dot / "SHA256SUMS").read_text().splitlines():
            digest, file = line.split()
            assert sha256((dot / file).read_bytes()).hexdigest() == digest
        check_probe((dot / "Probe.lean").read_text())
        log = (dot / "logs/axioms.log").read_bytes()
        assert sha256(log).hexdigest() == "b604d481b7e6ab6b6f36f633dfc2d6df0fdb3b1d6972a2a25d317e1403b1f59d"
        actual = {}
        for name, ax in re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",log.decode(),re.M):
            assert name not in actual
            actual[name] = sorted(ax.split(", ")) if ax else []
        assert actual == expected
        assert (dot / "logs/kernel.log").read_text().strip() == "replaying AngleDivide"
    return {"declarations":len(expected), "matched_independent_log":bool(dot),
            "axioms":dict(Counter(" ".join(a) or "none" for a in expected.values()))}

def run(dot):
    registered = rows(papers / "SERIES.tsv")
    active = [r for r in registered if r["status"] == "review"]
    numbers = {r["number"] for r in active}
    assert len(numbers) == len(active) == 14 and len(registered) == 35
    origins = {r["source_blob"]:r["pdf_path_at_evidence_commit"] for r in rows(here / "ORIGINS.tsv")}
    assert len(origins) == len(registered)
    for row in registered:
        oid = blob((papers / row["source"]).read_bytes())
        assert Path(origins[oid]).name == Path(row["pdf"]).name.replace("_EN","") or Path(origins[oid]).name == Path(row["pdf"]).name
    seen, visited, inputs, incoming = set(),set(),set(),set()
    counts = Counter()
    table = {r["paper"]:r for r in rows(papers / "review/references.tsv")}
    for r in active:
        number = r["number"]
        paper = number.replace(".","")
        src = (papers / r["source"]).read_text()
        assert r"\ifdefined\SeriesRelease" in src and "{series-S1}" in src
        targets = set(re.findall(r"\\seriesref\{([^}]+)\}",src))
        assert targets <= numbers and targets == set(table[paper]["links_to"].split())
        pins = [u.replace(r"\#","#").replace(r"\_","_") for u in re.findall(r"https://[^{} ]+\.lean[^{} ]*",src)]
        assert len(pins) == int(table[paper]["lean_links"])
        incoming.update(targets - {number})
        with fitz.open(papers / r["pdf"]) as pdf:
            title = re.sub(r"\s","",pdf[0].get_text())
            assert number + "R" + r["revision"] in title and "REVIEWDRAFT" in title
            counts["pages"] += len(pdf)
            urls = []
            for p in pdf:
                assert p.get_pixmap(matrix=fitz.Matrix(.5,.5)).width > 0
                for item in p.get_links():
                    if item["kind"] == fitz.LINK_URI:
                        urls.append(item["uri"])
                    else:
                        assert 0 <= item["page"] < len(pdf), (number,p.number,item)
                        counts["internal_destinations"] += 1
        series_uris = [x for x in urls if x.startswith(series)]
        assert {x[len(series):] for x in series_uris} == targets
        counts["series_annotations"] += len(series_uris)
        lean = [u for u in urls if ".lean" in u]
        assert set(lean) == set(pins)
        for url in lean:
            assert re.fullmatch(re.escape(base) + r"blob/[0-9a-f]{40}/[^#]+\.lean(?:#L[0-9]+(?:-L[0-9]+)?)?",url)
            inputs.add(url.split("#")[0])
        counts["lean_source_links"] += len(pins)
        counts["lean_pdf_annotations"] += len(lean)
        seen.update(lean)
        visited.update(u for u in urls if u.startswith("https://github.com/") and not u.startswith(series) and ".lean" not in u)
    assert incoming == numbers
    inventory = rows(here / "LINKS.tsv")
    assert len(inventory) == len(inputs | visited) and {r["url"] for r in inventory} == inputs | visited
    for row in inventory:
        assert row["kind"] == github_kind(row["url"])
        assert re.fullmatch(r"\d+" if row["kind"]=="issue" else r"[a-f0-9]{40}",row["object_or_issue_id"])
    counts.update({"unique_lean_targets":len(seen),"pinned_lean_files":len(inputs),"other_github_targets":len(visited)})
    geometry = node("review/geometry.mjs")
    reference = json.loads((papers / "review/geometry.json").read_text())
    assert geometry["exact"] == reference["exact"]
    return {"register":node("verify.mjs"),"active_pdfs":dict(counts),
            "geometry_matches_saved_json":geometry==reference,"numerical_division":node("review/division.mjs"),
            "division_profiles":angle_division(dot)}

if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 check.py [Dot evidence directory]")
    print(json.dumps(run(Path(sys.argv[1]) if len(sys.argv)==2 else None),indent=2))
