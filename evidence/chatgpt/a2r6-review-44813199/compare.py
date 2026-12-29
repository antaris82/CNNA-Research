"""Compare the two review proposals, including the cited section headings."""
from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import fitz


here = Path(__file__).resolve().parent
papers = here.parents[2] / "papers"
if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def rows(path):
    with path.open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def exact(path, digest):
    data = path.read_bytes()
    assert sha256(data).hexdigest() == digest, path
    return data


def pdf_info(pdf):
    links, destinations, pixels, pages = Counter(), Counter(), [], []
    with fitz.open(stream=pdf, filetype="pdf") as doc:
        assert len(doc) == 46 and not doc.is_repaired
        for p in doc:
            pix = p.get_pixmap(matrix=fitz.Matrix(1, 1), alpha=False)
            pixels.append(sha256(pix.samples).digest())
            pages.append(" ".join(p.get_text().split()))
            assert pages[-1]
            for t in p.get_links():
                if t.get("uri"):
                    links[t["uri"]] += 1
                else:
                    assert 0 <= t["page"] < len(doc) and t["nameddest"]
                    destinations[t["nameddest"]] += 1
    return links, destinations, pixels, pages


def proof(folder, rev):
    rec, = rows(folder / "PDF.tsv")
    stem = f"CNNA_A2R{rev}_EN"
    assert rec["pdf"] == stem + ".pdf" and rec["pages"] == "46"
    if rev == 5:
        assert rec["tex_sha256"] == "ea2f7c0b566c180b0dd00bfd9d55d1e5dfdd8b2ce5de8d5619487aced5d29fcb"
        assert rec["pdf_sha256"] == "1eb2c6d120533609c026e725fdd5db978b7bea9982de6c0918c5e29f1e6821d7"
    print(stem, "TeX", rec["tex_sha256"], "PDF", rec["pdf_sha256"])
    return exact(folder / (stem + ".tex"), rec["tex_sha256"]), pdf_info(
        exact(folder / rec["pdf"], rec["pdf_sha256"]))


old, p5 = proof(here.parent / "a2-terminology-2ef4149f", 5)
new, p6 = proof(here, 6)
assert p5[:2] == p6[:2]
print("External annotations", sum(p6[0].values()), "distinct URLs", len(p6[0]),
      "internal named links", sum(p6[1].values()), "same targets with multiplicities")
changed_pages = [i for i, (x, y) in enumerate(zip(p5[2], p6[2], strict=True), 1) if x != y]
print("Rendered both 46-page proofs at 72 dpi. Pages with pixel differences", changed_pages)
assert "(Paper A.1, §7)" in p6[3][4]
assert "bank mode alone" in p6[3][30] and "remains in the bank" in p6[3][30]
assert all(term in p6[3][43] for term in ("(Bottom)", "(Middle)", "(Top)"))
with TemporaryDirectory() as tmp:
    path = Path(tmp) / "main.tex"
    path.write_bytes(old)
    subprocess.run(["patch", "--batch", "--silent", "--forward", "--fuzz=0", str(path)],
                   input=(here / "R5_TO_R6.patch").read_bytes(), check=True, cwd=tmp)
    assert path.read_bytes() == new
a, b = old.decode(), new.decode()
lines = [i for i, (x, y) in enumerate(zip(a.splitlines(), b.splitlines(), strict=True), 1) if x != y]
assert lines == [130, 349, 1955, 2604]
print("Patch reproduced R6 exactly. Changed lines", lines)
patterns = {
    "parenthesised expressions": r"\\\(.*?\\\)",
    "dollar expressions": r"(?<!\\)\$(?:[^$\\]|\\.)*(?<!\\)\$",
    "unnumbered displays": r"\\\[.*?\\\]",
    "numbered equations": r"\\begin\{equation\}.*?\\end\{equation\}",
    "diagrams": r"\\begin\{tikzpicture\}.*?\\end\{tikzpicture\}",
    "code blocks": r"\\begin\{Verbatim\}.*?\\end\{Verbatim\}",
    "href arguments": r"\\href\{([^}]+)\}",
    "labels and references": r"\\(?:ref|eqref|label|claim|seriesref)\{([^}]+)\}",
    "hyperref keys": r"\\hyperref\[([^\]]+)\]",
    "Lean URLs": r"https://[^{} ]+\.lean[^{} ]*",
}
for what, pattern in patterns.items():
    first = re.findall(pattern, a, re.S)
    assert first and first == re.findall(pattern, b, re.S), what
    print(what, len(first), "unchanged in order")
urls = [x.replace(r"\#", "#").replace(r"\_", "_") for x in re.findall(patterns["Lean URLs"], b)]
assert len(urls) == 600 and set(urls) == {x for x in p6[0] if ".lean" in x}
print("Distinct Lean URLs", len(set(urls)), "PDF annotations", sum(p6[0][u] for u in set(urls)))
log = (here / "CNNA_A2R6_EN.log").read_text()
assert not re.search(r"Overfull \\[hv]box|Missing character:|^! |^LaTeX Error:|LaTeX Warning: (?:Reference|Citation|There were undefined|Label\(s\) may have changed)|multiply defined|undefined references|rerun to get|rerunfilecheck Warning", log, re.I | re.M)
register = rows(papers / "SERIES.tsv")
for number, revision, page, section, heading in [
    ("A.1", "4", 13, 6, "Signed path differences"),
    ("A.1", "4", 14, 7, "Path-triple rational numbers"),
    ("D.2", "6", 8, 8, "A reversible outlet with a prepared history"),
    ("D.2", "6", 9, 9, "The observation window"),
]:
    row, = [r for r in register if r["number"] == number and r["revision"] == revision]
    tex = exact(papers / row["source"], row["source_sha256"]).decode()
    assert r"\section{" + heading + "}" in tex
    with fitz.open(stream=exact(papers / row["pdf"], row["pdf_sha256"]), filetype="pdf") as doc:
        body = " ".join(doc[page-1].get_text().split())
        assert f"{section} {heading}" in body, body[:100]
    print(f"{number}R{revision} page {page}, section {section}", heading)
print("Local comparison passed. No mathematical or release verdict is inferred.")
