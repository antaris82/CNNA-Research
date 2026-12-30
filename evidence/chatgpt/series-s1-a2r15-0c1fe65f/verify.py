"""Recheck the registered A.2 pair, its navigation and the changes from R14."""
import csv
import hashlib
from pathlib import Path
import re
import fitz

root = Path(__file__).resolve().parent
papers = root.parents[2] / "papers"
if not __debug__:
    raise SystemExit("Use Python without optimization.")

def rows(path):
    with path.open(encoding="utf-8") as handle:
        return list(csv.DictReader(handle, delimiter="\t"))

def digests(path):
    data = path.read_bytes()
    blob = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
    return hashlib.sha256(data).hexdigest(), blob

def inspect(revision):
    pair = f"A.2R{revision}"
    record, = [r for r in rows(papers / "SERIES.tsv") if r["number"] == "A.2" and r["revision"] == revision]
    pdf_path, source_path = papers / record["pdf"], papers / record["source"]
    assert digests(pdf_path) == (record["pdf_sha256"], record["pdf_blob"])
    assert digests(source_path)[0] == record["source_sha256"]
    source = source_path.read_text(encoding="utf-8")
    assert "PAPER " + pair + " " in source
    document = fitz.open(pdf_path)
    assert len(document) == 48
    links = [page.get_links() for page in document]
    uris = [item["uri"] for group in links for item in group if "uri" in item]
    targets = [(item["nameddest"], item["page"]) for group in links for item in group if "uri" not in item]
    assert len(targets) == 266 and all(0 <= page < 48 for name, page in targets)
    for group in links:
        footer, = [a for a in group if a.get("nameddest") == "cnna-contents"]
        assert footer["page"] == 3 and footer["from"].y0 > 790
    toc = [a for i in [3, 4] for a in links[i] if a.get("nameddest") != "cnna-contents"]
    assert len(toc) == 132
    for a,b in zip(toc[::2],toc[1::2]):
        assert a["nameddest"] == b["nameddest"] and a["page"] == b["page"]
    assert [a["page"] + 1 for a in toc[::2]] == [page for level,title,page in document.get_toc() if title != "Contents"]
    references = re.findall(r"https://github\.com/antaris82/CNNA-Research/blob/[0-9a-f]{40}/[^{}\s]+?\.lean(?:#L\d+(?:-L\d+)?)?", source.replace(r"\#", "#"))
    assert len(references) == 606 and len(set(references)) == 430
    assert set(references) == {s for s in uris if ".lean" in s}
    equations = re.findall(r"\\begin\{equation\}.*?\\end\{equation\}", source, re.S)
    assert len(equations) == 58
    print(pair, "48 pages, 66 contents entries, 48 returns, 266 internal links, 606 Lean links to 430 targets")
    return document, source, references, equations, targets, uris

manifest = rows(root / "MANIFEST.tsv")
assert len(manifest) == 15
for row in manifest:
    for key, prefix in [("Source", "TeX"), ("PDF", "PDF")]:
        assert digests(papers / row[key]) == (row[prefix + "_SHA256"], row[prefix + "_blob"])
old, a, ra, ea, ta, ua = inspect("14")
new, b, rb, eb, tb, ub = inspect("15")
assert ra == rb and ea == eb and ta == tb and old.get_toc() == new.get_toc()
for pattern in [r"(?<!\\)\$(.*?)(?<!\\)\$", r"\\\((.*?)\\\)", r"\\\[(.*?)\\\]"]:
    assert re.findall(pattern, a, re.S) == re.findall(pattern, b, re.S)
e2 = "https://github.com/antaris82/CNNA-Research/tree/evidence/chatgpt/series-s1-7ccf5859/papers/E.2"
assert ub[14:15] == [e2]
assert ua == ub[:14] + ub[15:]
start = r"\section*{What stays when we look again?}"
stop = r"\par\vfill"
assert a[a.index(start):a.index("\\clearpage\n\\appendix")] == b[b.index(start):b.index(stop, b.index(start))]
assert a[a.index("\\clearpage\n\\appendix"):] == b[b.index("\\clearpage\n\\appendix"):]
assert "conductances" in new[0].get_text() and "physical theory" in new[1].get_text()
assert "someone" in new[40].get_text()
text_diff = [n for n,(p,q) in enumerate(zip(old,new),1) if p.get_text() != q.get_text()]
render_diff = [n for n,(p,q) in enumerate(zip(old,new),1) if p.get_pixmap(dpi=96).samples != q.get_pixmap(dpi=96).samples]
assert text_diff == render_diff == [1,2,41]
print("Changed pages in extracted text and at 96 dpi", text_diff)
print("All 30 submission files match the manifest. The two A.2 sources have identical Lean references and numbered equation environments.")
