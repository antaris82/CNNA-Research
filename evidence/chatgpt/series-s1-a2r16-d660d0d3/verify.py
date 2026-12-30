"""Recheck the registered A.2 pair, its navigation and the changes from R15."""
import csv
import difflib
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

def normal(page):
    return " ".join(page.get_text().split())

def size(page, phrase):
    item, = [s for block in page.get_text("dict")["blocks"] for line in block.get("lines", [])
             for s in line["spans"] if phrase in s["text"]]
    return round(item["size"], 3)

def inspect(revision, pages, contents, count):
    pair = f"A.2R{revision}"
    record, = [r for r in rows(papers / "SERIES.tsv") if r["number"] == "A.2" and r["revision"] == revision]
    pdf_path, source_path = papers / record["pdf"], papers / record["source"]
    assert digests(pdf_path) == (record["pdf_sha256"], record["pdf_blob"])
    assert digests(source_path)[0] == record["source_sha256"]
    source = source_path.read_text(encoding="utf-8")
    assert "PAPER " + pair + " " in source
    document = fitz.open(pdf_path)
    assert len(document) == pages
    links = [page.get_links() for page in document]
    uris = [item["uri"] for group in links for item in group if "uri" in item]
    targets = [(item["nameddest"], item["page"] + 1) for group in links for item in group if "uri" not in item]
    assert len(targets) == count and all(1 <= page <= pages for name, page in targets)
    for n, group in enumerate(links, 1):
        footer, = [a for a in group if a.get("nameddest") == "cnna-contents"]
        assert footer["page"] + 1 == contents and footer["from"].y0 > 790
        assert normal(document[n-1]).endswith(f"Contents {n}")
    entries = []
    for pos in (contents-1, contents):
        page = document[pos]
        toc = [a for a in links[pos] if a.get("nameddest") != "cnna-contents"]
        assert len(toc) == 66
        if revision == "16":
            assert all((a["from"] & b["from"]).is_empty for i,a in enumerate(toc) for b in toc[i+1:])
        words = page.get_text("words")
        for a,b in zip(toc[::2],toc[1::2]):
            assert a["nameddest"] == b["nameddest"] and a["page"] == b["page"]
            digits = [w[4] for w in words if ((w[0]+w[2])/2, (w[1]+w[3])/2) in b["from"]]
            assert digits == [str(b["page"] + 1)]
            entries.append(b["page"] + 1)
    assert entries == [p for _,title,p in document.get_toc() if title != "Contents"]
    references = re.findall(r"https://github\.com/antaris82/CNNA-Research/blob/[0-9a-f]{40}/[^{}\s]+?\.lean(?:#L\d+(?:-L\d+)?)?", source.replace(r"\#", "#"))
    assert len(references) == 606 and len(set(references)) == 430
    assert set(references) == {s for s in uris if ".lean" in s}
    equations = re.findall(r"\\begin\{equation\}.*?\\end\{equation\}", source, re.S)
    assert len(equations) == 58
    print(pair, pages, "pages and returns, 66 entries,", count, "internal links, 606 Lean links to 430 targets")
    return document, source, references, equations, targets, uris

manifest = rows(root / "MANIFEST.tsv")
assert len(manifest) == 15
for row in manifest:
    for key, prefix in [("Source", "TeX"), ("PDF", "PDF")]:
        assert digests(papers / row[key]) == (row[prefix + "_SHA256"], row[prefix + "_blob"])
old, a, ra, ea, ta, ua = inspect("15", 48, 4, 266)
new, b, rb, eb, tb, ub = inspect("16", 49, 5, 269)
assert ra == rb and ea == eb
for pattern in [r"\\\((.*?)\\\)", r"\\\[(.*?)\\\]"]:
    assert re.findall(pattern, a, re.S) == re.findall(pattern, b, re.S)
pattern = r"(?<!\\)\$(.*?)(?<!\\)\$"
ma, mb = (re.findall(pattern, s, re.S) for s in (a, b))
added = [(op, mb[i:j]) for op, _, _, i, j in difflib.SequenceMatcher(None, ma, mb, autojunk=False).get_opcodes() if op != "equal"]
assert added == [("insert", ["1/8", "9/16"])]
intro = r"\textbf{Why yet another paper written with AI?}"
station = r"\par\clearpage"
assert a[a.index(intro):a.index(station,a.index(intro))] == b[b.index(intro):b.index(r"\par\endgroup\clearpage",b.index(intro))]
start = r"\section*{What stays when we look again?}"
assert a[a.index(start):] == b[b.index(start):].replace(r"\hyperlink{page.1}{page 1}", "page 1")
assert new.get_toc() == [[level,title,p + (p > 2)] for level,title,p in old.get_toc()]
expected = [(name, p + (p > 2)) for name,p in ta]
expected[4:4] = [("cnna-contents", 5), ("subsection.6.4", 22)]
expected.insert(230, ("page.1", 1))
assert tb == expected
assert [x["page"]+1 for x in new[2].get_links() if x.get("nameddest") == "subsection.6.4"] == [22]
assert "The step in Paper E.2 and the return path" in normal(new[21]) and "(6.8)" in normal(new[21])
assert "The table continues on page 41." in normal(new[3])
assert any(x.get("nameddest") == "section*.7" and x["page"] == 40 for x in new[3].get_links())
assert "Familiar What we start from" in normal(new[40])
assert "conductances" in normal(new[0]) and "“someone” of page 1." in normal(new[41])
assert any(x.get("nameddest") == "page.1" and x["page"] == 0 for x in new[41].get_links())
assert ua == ub[:14] + ub[15:]
assert ub[14] == "https://github.com/antaris82/CNNA-Research/blob/9f891f55d2f0d082095ab0cebfd40037eb08a0f5/papers/Y.1/CNNA_Y1R4_EN.pdf"
assert ub[15].endswith("/tree/evidence/chatgpt/series-s1-7ccf5859/papers/E.2")
assert "Why ask?" in normal(new[1]) and "It is not physics yet." in normal(new[2])
body_size = size(new[6], "What happens if we follow")
assert size(new[1], "Why is there a universe?") == size(new[2], "As a non-mathematician") == body_size
assert size(new[2], "Shut up and calculate?") == body_size and abs(body_size-10.909) < .001
# Text of #76, comment 8212581812, item 4, joined with a single space after removing Markdown delimiters.
approved = normal(new[2]).split("It is not physics yet. ",1)[1].split(" CNNA / Paper",1)[0]
assert hashlib.sha256(approved.encode()).hexdigest() == "c38a15fc4fb4a2982c3bbdd005595e9aacfa60b8d4a8b58da214d3bdb0dd4087"
clip = fitz.Rect(0, 0, 595, 788)
changed = [n for n in range(4,50) if old[n-2].get_pixmap(dpi=96,clip=clip).samples != new[n-1].get_pixmap(dpi=96,clip=clip).samples]
assert changed == [4,5,6,42], changed
print("R16 page numbers, printed contents, links, opening, seventh objection and acknowledgement verified.")
print("Pages 4 to 49 differing at 96 dpi after the shift, excluding footers", changed)
print("All 30 files match the submission manifest. The 58 numbered equations and Lean references agree.")
