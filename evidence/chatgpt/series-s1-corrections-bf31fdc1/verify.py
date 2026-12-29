"""Run from a checkout containing the supplied revisions. Requires Python 3.10+ and PyMuPDF."""
from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path
import re
from zipfile import ZipFile

import fitz

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
here = Path(__file__).resolve().parent
papers = here.parents[2] / "papers"


def rows(p):
    with p.open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def exact(p, digest):
    data = p.read_bytes()
    assert sha256(data).hexdigest() == digest, p
    return data


def inspect(p, digest):
    urls, local, pixels, texts = Counter(), Counter(), [], []
    with fitz.open(filetype="pdf", stream=exact(p, digest)) as doc:
        assert not doc.is_repaired
        for n, page in enumerate(doc, 1):
            pixels.append(sha256(page.get_pixmap(dpi=96, alpha=False).samples).digest())
            texts.append(" ".join(page.get_text().split()))
            assert texts[-1] and "\ufffd" not in texts[-1]
            for t in page.get_links():
                assert not t["from"].is_empty and t["from"].intersects(page.rect)
                if t.get("uri"):
                    urls[t["uri"]] += 1
                else:
                    assert t["nameddest"] and 0 <= t["page"] < len(doc)
                    local[n, t["page"]+1, t["nameddest"]] += 1
    return urls, local, pixels, texts


def leans(s):
    return [v.replace(r"\#", "#").replace(r"\_", "_")
            for v in re.findall(r"https://[^{} ]+\.lean[^{} ]*", s)]


changes = rows(here / "CHANGES.tsv")
anchors = rows(here.parent / "series-s1-terminology-3c693eca" / "ANCHORS.tsv")
data = rows(here / "FILES.tsv")
assert len(data) == 5 and len(changes) == 14
summary = Counter()
for row in data:
    no = row["paper"]
    old, new = row["old"], row["new"]
    oldfile = papers / no / ("CNNA_"+old.replace(".","")+"_EN.tex")
    newfile = papers / no / ("CNNA_"+new.replace(".","")+"_EN.tex")
    a = exact(oldfile, row["previous_tex_sha256"]).decode()
    b = exact(newfile, row["tex_sha256"]).decode()
    changed = [rec for rec in changes if rec["paper"] == new]
    lines = a.splitlines(keepends=True)
    for rec in changed:
        i = int(rec["line"]) - 1
        assert lines[i].count(rec["before"]) == 1
        lines[i] = lines[i].replace(rec["before"], "" if rec["after"] == "[removed]" else rec["after"])
    assert "".join(lines) == b
    assert leans(a) == leans(b) == [r["target"] for r in anchors if r["paper"] == no]
    for pattern in [r"\\(?:begin|end|seriesref|label|pageref|eqref|ref)\{[^}]+\}",
                    r"(?<!\\)\\\[.*?\\\]|(?<!\\)\\\(.*?\\\)|(?<!\\)\$(?:[^$\\]|\\.)*(?<!\\)\$",
                    r"\\begin\{(equation\*?|align\*?|gather\*?|tikzpicture)\}.*?\\end\{\1\}"]:
        assert [m[0] for m in re.finditer(pattern, a, re.S)] == [m[0] for m in re.finditer(pattern, b, re.S)]
    assert b.count(r"\hyperref[def:h6]") - a.count(r"\hyperref[def:h6]") == (2 if no == "E.2" else 0)
    o = inspect(oldfile.with_suffix(".pdf"),row["previous_pdf_sha256"])
    n = inspect(newfile.with_suffix(".pdf"),row["pdf_sha256"])
    assert len(o[2]) == len(n[2]) == int(row["pages"])
    assert o[0] == n[0], (no, o[0]-n[0], n[0]-o[0])
    assert {u for u in n[0] if ".lean" in u} == set(leans(b))
    if no == "E.2":
        assert "maximal-subtraction counter" in n[3][5]
        for origin in (9,25):
            assert "maximal-subtraction counter" in n[3][origin-1]
        assert n[1] == o[1] + Counter({(9,6,"section*.11"):1, (25,6,"section*.11"):1})
        assert "Folded chart" in n[3][41]
    else:
        assert o[1] == n[1]
    delta = [i for i,(l,r) in enumerate(zip(o[2],n[2],strict=True),1) if l != r]
    assert delta == {"C.1":[1,4],"D.2":[1,21],"E.2":[1,9,25,42],"F.1":[1,10],"H.1":[1,7]}[no], delta
    assert new in n[3][0]
    with ZipFile(here/"TYPESET.zip") as z:
        log=z.read(newfile.stem+".log").decode()
    assert not re.search(r"Overfull \\[hv]box|Missing character:|^! |^LaTeX Error:|^LaTeX Warning:|multiply defined|undefined references|rerun to get|rerunfilecheck Warning",log,re.M|re.I)
    print(new, "lines", ",".join(r["line"] for r in changed), "pages", len(n[2]),
          "rendered changes", delta, "Lean", len(leans(b)),
          "external", n[0].total(), "internal", o[1].total(), "->", n[1].total())
    summary.update(pages=len(n[2]), lean=len(leans(b)), external=n[0].total(), old_internal=o[1].total(),
                   new_internal=n[1].total(), changed_pages=len(delta))
print(dict(summary))
print("Byte-exact reconstruction from the change list. Mathematical content and all previous source targets unchanged.")
print("No new Lean or kernel execution. Review of the new files remains separate.")
