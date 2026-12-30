"""Verify the S1 pairs and typesetting in this review, including the CL-397 status and the approved opening."""
import csv
import difflib
import hashlib
import io
import json
import re
import sys
import fitz
from check_links import batch, baseline, digest, folder, git, papers, pattern, previous, read, revised

pair = "a0110581ea83843d80110db99d09b428c576555c"
inventory = "729fa12db6cc2e9ff60554a10c66a9a41616c421"
assert read(inventory, str((folder / "PATHS.tsv").relative_to(papers.parent))) == (folder / "PATHS.tsv").read_bytes()
assert git("rev-parse", pair + "^").decode().strip() == inventory
assert git("rev-parse", inventory + "^").decode().strip() == baseline

def blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()

def norm(p):
    return " ".join(p.get_text().split())

def size(page, phrase):
    item, = [s for block in page.get_text("dict")["blocks"] for line in block.get("lines", [])
             for s in line["spans"] if phrase in s["text"]]
    return round(item["size"], 3)

def check_a2(d, old, tex):
    numbered = r"\\begin\{equation\}.*?\\end\{equation\}"
    eq = re.findall(numbered, tex, re.S)
    assert len(eq) == 58 and eq == re.findall(numbered, old, re.S)
    assert old.split(r"\textbf{Why yet another", 1)[1].split(r"\textbf{Abstract.}", 1)[0] == \
        tex.split(r"\textbf{Why yet another", 1)[1].split(r"\textbf{Abstract.}", 1)[0]
    intro = r"\textbf{It is not physics yet.}"
    assert old.split(intro)[1].split(r"\clearpage")[0] == tex.split(intro)[1].split(r"\clearpage")[0]
    assert old.split("We thank the researchers")[1] == tex.split("We thank the researchers")[1]
    approved = norm(d[2]).split("It is not physics yet. ", 1)[1].split(" CNNA / Paper", 1)[0]
    assert digest(approved.encode()) == "c38a15fc4fb4a2982c3bbdd005595e9aacfa60b8d4a8b58da214d3bdb0dd4087"
    assert size(d[1], "Why is there a universe?") == size(d[2], "As a non-mathematician") == \
        size(d[2], "Shut up and calculate?") == size(d[6], "What happens if we follow") == 10.909
    assert "C.1, §14.1" in norm(d[6]) and "Proof map" in norm(d[6])
    assert "The native Lean candidate proceeds by induction on the degree." in norm(d[22])
    assert "still assumes the finite approximations" not in tex
    assert norm(d[22]).index("What can we do with") < norm(d[22]).index("6.3 All pairs")
    assert norm(d[34]).index("All pairs at once.") < norm(d[34]).index("What the two obstructions test")
    assert r"\label{paper-angle-order}" in tex and tex.index(r"\label{paper-angle-order}") < \
        tex.index(r"\label{path-quadratic}") < tex.index(r"\label{cnna-154}")
    for i, j, phrase in ((3, 23, "The step in Paper E.2 and the return path"),
                         (4, 45, "Familiar What we start from"), (46, 1, "conductances")):
        assert any(a.get("page") == j - 1 for a in d[i-1].get_links())
        assert phrase in norm(d[j-1]), (j, phrase)
    for i, word in ((4, "The table continues on page 45."), (7, "Main theorem"),
                    (23, "fundamental theorem of algebra"), (24, "(6.8)"),
                    (34, "Can we turn it around?"), (34, "Recovering the chosen shift"),
                    (34, "Wold decomposition"), (36, "Now allow vertex relabelling"),
                    (41, "Shift layers and density."), (43, "The polar factor of"),
                    (46, "“someone” of page 1."), (46, "Paper X.1, §9")):
        assert word in norm(d[i-1]), (i, word)

def project_links(urls):
    prefix = "https://github.com/antaris82/CNNA-Research/"
    branch = "tree/evidence/chatgpt/series-s1-7ccf5859/papers/"
    files, other, issues = {}, set(), set()
    for url in sorted(urls):
        if not url.startswith(prefix):
            continue
        target = url.removeprefix(prefix)
        if target.startswith("issues/"):
            issues.add(target)
            continue
        if target.startswith("blob/"):
            pin, path, lo, hi = re.fullmatch(r"blob/([0-9a-f]{40})/([^#]+)(?:#L(\d+)(?:-L(\d+))?)?", target).groups()
            files.setdefault(pin + ":" + path, []).append((int(lo or 1), int(hi or lo or 1)))
            continue
        if target.startswith(branch):
            obj = pair + ":papers/" + target.removeprefix(branch)
            kind = "tree"
        else:
            kind, pin, path = re.fullmatch(r"(tree|commit)/([0-9a-f]{40})(?:/(.*))?", target).groups()
            obj = pin + ((":" + (path or "")) if kind == "tree" else "")
        assert git("cat-file", "-t", obj).decode().strip() == kind, (target, obj)
        other.add(target)
    for k, (_, data) in zip(files, batch(files), strict=True):
        if any(hi > 1 for _, hi in files[k]):
            lines = len(data.decode().splitlines())
            assert all(1 <= lo <= hi <= lines for lo, hi in files[k]), k
        else:
            assert data
    counts = sum(map(len, files.values())), len(other), len(issues)
    assert counts == (2670, 29, 14), counts
    print("Repository file/range targets, tree and commit targets, separate issue URLs:", counts)

def inspect(n, doc, text, urls):
    marks = doc.get_toc()
    assert all(1 <= dest <= len(doc) for _, _, dest in marks)
    contents, = [p for _, title, p in marks if title == "Contents"]
    groups = [p.get_links() for p in doc]
    uris = [a["uri"] for group in groups for a in group if "uri" in a]
    urls.update(uris)
    targets = [a for group in groups for a in group if "uri" not in a]
    assert all(0 <= a.get("page", -1) < len(doc) for a in targets)
    lean = [u for u in uris if ".lean" in u]
    assert all(pattern.fullmatch(u) for u in lean)
    refs = pattern.findall(text)
    assert set(refs) == {pattern.fullmatch(u).groups("") for u in lean}
    for i, group in enumerate(groups, 1):
        home, = [a for a in group if a.get("nameddest") == "cnna-contents"]
        assert home["page"] + 1 == contents and home["from"].y0 > 790
        if n in revised:
            p = doc[i-1]
            assert norm(p).endswith(f"Contents {i}") and "??" not in norm(p)
            assert all(50 < x0 <= x1 < 545 and 0 <= y0 <= y1 <= p.rect.height
                       for x0, y0, x1, y1, *_ in p.get_text("words"))
    if n in revised:
        printed = []
        for pos in range(contents-1, contents-1+(2 if n == "A.2" else 1)):
            page = doc[pos]
            toc = [a for a in groups[pos] if a.get("nameddest") not in (None, "cnna-contents")]
            assert len(toc) % 2 == 0
            words = page.get_text("words")
            for a, b in zip(toc[::2], toc[1::2]):
                assert a["nameddest"] == b["nameddest"] and a["page"] == b["page"]
                digits = [w[4] for w in words if ((w[0]+w[2])/2, (w[1]+w[3])/2) in b["from"]]
                assert digits == [str(b["page"] + 1)], (n, digits, b)
                printed.append(b["page"] + 1)
        assert printed == [p for _, title, p in marks if title != "Contents"]
    if n in {"A.2", "Z.1"}:
        adoption = "3aff4e7fa449e3f7ec472530beaca3a37aa12909"
        for path in ["papers/Y.1/CNNA_Y1R6_EN.pdf",
                     "papers/X.1/" + ("CNNA_X1R2_EN.pdf" if n == "A.2" else "Study/inputs/path_inventory.tsv")]:
            assert any(u.endswith(adoption + "/" + path) for u in uris), (n, path)
            assert read(adoption, path) == (papers.parent / path).read_bytes()
        assert "Y1R4" not in text and "Y.1, §12" not in text
    if n in {"A.2", "C.1"}:
        assert "https://doi.org/10.1007/BF01782352" in uris
    if n == "A.2":
        assert "https://doi.org/10.1515/crll.1961.208.102" in uris
        assert any("OL13847401M" in u for u in uris)
    if n == "C.1":
        assert "?." not in norm(doc[14])
        assert all(w in norm(doc[14]) for w in ["Layer indices and child labels", "bicommutant theorem"])
    if n == "B.1":
        assert "A.2, §6.2" in norm(doc[5])
        assert all(w in norm(doc[6]) for w in ["The fundamental theorem of algebra, on names",
                   "Ruitenburg", "Theorem 3.13, p. 126", "Richman", "metric completion"])
        assert "https://ir.cwi.nl/pub/13205/13205D.pdf#page=132" in uris
        assert any(u.endswith("/pjm-v196-n1-p10-p.pdf") for u in uris)
        assert "Does a root exist?" in norm(doc[5]) and "single-valued square root" in norm(doc[7]).replace("- ", "-")
        assert all(w in norm(doc[7]) for w in ["What is formalized?", "counting repetitions", "One disk contains all these lists."])
        assert all(w in norm(doc[8]) for w in ["Why does the search stop?", "The finite lists follow.",
                   "existence in Prop", "independent interpreter run", "within 130 seconds", "stack limit",
                   "71 seconds", "no practical time bound", "Markov"])
        assert "Producing the whole family of lists remains open" not in text
    if n == "Z.1":
        assert "with a prime" in norm(doc[3])
        assert any(inventory in url and url.endswith("/PATHS.tsv") for url in uris)
        assert all(w in norm(doc[2]) for w in ["2,910", "2,602", "174 paths"])
        assert all(w in norm(doc[4]) for w in ["all 25 modules", "rebuilt 22", "All 879", "CL-397",
                   "Formal acceptance and integration remain pending."])
        assert "For arbitrary polynomial degree the native result assumes" not in text
    return len(doc), len(marks)-1, len(targets), len(uris), len(refs), len(set(refs)), len(lean)

def collect():
    manifest = io.StringIO()
    writer = csv.writer(manifest, delimiter="\t", lineterminator="\n")
    writer.writerow(["paper","revision","source","source_pin","source_sha256","source_blob","pdf","pdf_pin",
                     "pdf_sha256","pdf_blob","pages","contents_entries","internal_links","uri_annotations",
                     "lean_source_links","distinct_lean_targets","lean_annotations"])
    patch = []
    with (papers/"SERIES.tsv").open(encoding="utf-8") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    assert len(rows) == 113 and sum(r["status"] == "review" for r in rows) == 14
    builds = {b["name"]: b for b in json.loads((folder/"BUILD.json").read_bytes())["builds"]}
    assert set(builds) == set(revised)
    counts = []
    changed = set()
    urls = set()
    for prev in previous():
        if prev["number"] in revised:
            retained, = [r for r in rows if r["number"] == prev["number"] and r["revision"] == prev["revision"]]
            assert retained == dict(prev, status="historical proof")
        n = prev["number"]
        rev = str(revised.get(n, prev["revision"]))
        row, = [r for r in rows if r["number"] == n and r["revision"] == rev]
        assert row["source_commit"] == (pair if n in revised else prev["source_commit"])
        assert row["pdf_evidence"] == (pair if n in revised else prev["pdf_evidence"])
        assert row["status"] == "review"
        if n in revised:
            assert row["claude_vote"] == row["dot_vote"] == "PENDING"
            assert builds[n]["passes"] == 3 and builds[n]["errors"] == []
            assert all(row[k] == builds[n][k] for k in ("pdf_sha256", "source_sha256"))
        else:
            assert prev == row and all(row[k].startswith("PASS") for k in ("claude_vote", "dot_vote"))
        blobs = []
        for key, pin in (("source", "source_commit"), ("pdf", "pdf_evidence")):
            b = (papers / row[key]).read_bytes()
            assert digest(b) == row[key + "_sha256"] and b == read(row[pin], "papers/" + row[key])
            blobs.extend([row[key], row[pin], digest(b), blob(b)])
            if n in revised:
                changed.add("papers/" + row[key])
        assert blobs[-1] == row["pdf_blob"]
        text = (papers / row["source"]).read_text(encoding="utf-8")
        with fitz.open(papers / row["pdf"]) as doc:
            results = inspect(n, doc, text, urls)
            if n in revised:
                old = (papers / prev["source"]).read_text(encoding="utf-8")
                patch.extend(difflib.unified_diff(old.splitlines(True), text.splitlines(True),
                             "a/papers/" + prev["source"], "b/papers/" + row["source"], n=0))
                log = (folder/"logs"/(n + ".log")).read_bytes()
                assert digest(log) == builds[n]["log_sha256"]
                assert not re.search(rb"Underfull|Overfull|Missing character|undefined|Rerun to get|multiply defined|duplicate destination|^!|LaTeX Font Warning", log, re.I | re.M)
                assert ("Output written on " + row["pdf"].split("/")[-1] + f" ({len(doc)} pages").encode() in log
                counts.append(results)
                if n == "A.2":
                    check_a2(doc, old, text)
        writer.writerow([n, rev] + blobs + list(results))
    assert set(git("diff", "--name-only", inventory, pair).decode().splitlines()) == changed and len(changed) == 6
    project_links(urls)
    assert len(counts) == 3 and tuple(map(sum, zip(*counts)))[:5] == (77, 109, 404, 954, 722), counts
    print("28 files match Git and their digests. Returns and internal targets checked across all fourteen.")
    print("Three revised papers, pages / printed contents entries / internal links / URI annotations / Lean links:",
          tuple(map(sum, zip(*counts)))[:5])
    return {"MANIFEST.tsv": manifest.getvalue(), "CHANGES.patch": "".join(patch)}

if __name__ == "__main__":
    for name, result in collect().items():
        if sys.argv[1:] == ["--write"]:
            (folder / name).write_bytes(result.encode())
        else:
            assert (folder / name).read_bytes() == result.encode()
