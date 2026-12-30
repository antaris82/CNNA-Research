"""Verify the S1 pairs and typesetting in this review, including the recorded R16 text."""
import csv
import difflib
import hashlib
import io
import re
import sys
import fitz
from check_links import baseline, digest, folder, git, papers, pattern, previous, read, revised

pair = "2f0593d4550aca87894a99792db4ffc32cc4e228"
inventory = "d490ff7ba0ab5218e644634362710fbb616c2a6f"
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
    for i, j, phrase in ((3, 23, "The step in Paper E.2 and the return path"),
                         (4, 44, "Familiar What we start from"), (45, 1, "conductances")):
        assert any(a.get("page") == j - 1 for a in d[i-1].get_links())
        assert phrase in norm(d[j-1]), (j, phrase)
    for i, word in ((4, "The table continues on page 44."), (7, "Main theorem"),
                    (23, "(6.8)"), (33, "Can we turn it around?"), (34, "Recovering the chosen shift"),
                    (35, "Now allow vertex relabelling"), (36, "What can we do with a quarter-turn?"),
                    (45, "“someone” of page 1.")):
        assert word in norm(d[i-1]), (i, word)

def inspect(n, doc, text):
    marks = doc.get_toc()
    assert all(1 <= dest <= len(doc) for _, _, dest in marks)
    contents, = [p for _, title, p in marks if title == "Contents"]
    groups = [p.get_links() for p in doc]
    uris = [a["uri"] for group in groups for a in group if "uri" in a]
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
    if n == "B.1":
        assert "Does a root exist?" in norm(doc[5]) and "single-valued square root" in norm(doc[7]).replace("- ", "-")
        assert "Markov" in norm(doc[8])
    if n == "Z.1":
        assert "with a prime" in norm(doc[3])
        assert any(inventory in url and url.endswith("/PATHS.tsv") for url in uris)
        assert "2,902" in norm(doc[2]) and "2,596" in norm(doc[2])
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
    counts = []
    changed = set()
    for prev in previous():
        if prev["number"] in revised:
            retained, = [r for r in rows if r["number"] == prev["number"] and r["revision"] == prev["revision"]]
            assert retained == dict(prev, status="historical proof")
        n = prev["number"]
        rev = str(revised.get(n, prev["revision"]))
        row, = [r for r in rows if r["number"] == n and r["revision"] == rev]
        assert row["source_commit"] == (pair if n in revised else prev["source_commit"])
        assert row["pdf_evidence"] == (pair if n in revised else prev["pdf_evidence"])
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
            results = inspect(n, doc, text)
            if n in revised:
                old = (papers / prev["source"]).read_text(encoding="utf-8")
                patch.extend(difflib.unified_diff(old.splitlines(True), text.splitlines(True),
                             "a/papers/" + prev["source"], "b/papers/" + row["source"], n=0))
                counts.append(results)
                if n == "A.2":
                    check_a2(doc, old, text)
        writer.writerow([n, rev] + blobs + list(results))
    assert set(git("diff", "--name-only", inventory, pair).decode().splitlines()) == changed and len(changed) == 10
    assert tuple(map(sum, zip(*counts)))[:5] == (107, 175, 574, 1399, 1132)
    print("28 files match Git and their digests. Returns and internal targets checked across all fourteen.")
    print("Five revised papers, pages / printed contents entries / internal links / URI annotations / Lean links:",
          tuple(map(sum, zip(*counts)))[:5])
    return {"MANIFEST.tsv": manifest.getvalue(), "CHANGES.patch": "".join(patch)}

if __name__ == "__main__":
    for name, result in collect().items():
        if sys.argv[1:] == ["--write"]:
            (folder / name).write_bytes(result.encode())
        else:
            assert (folder / name).read_bytes() == result.encode()
