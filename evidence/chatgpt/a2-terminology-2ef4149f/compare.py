"""Reproduce the local A.2R4 to A.2R5 comparison with PyMuPDF and patch."""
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
before = papers / "A.2" / "CNNA_A2R4_EN"
after = here / "CNNA_A2R5_EN"
if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def rows(path):
    with path.open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def check_file(path, digest):
    data = path.read_bytes()
    assert sha256(data).hexdigest() == digest, path
    print(path.name, digest)
    return data


def pdf_targets(data, pages):
    external, internal = Counter(), Counter()
    with fitz.open(stream=data, filetype="pdf") as doc:
        assert len(doc) == pages and not doc.is_repaired
        for p in doc:
            pix = p.get_pixmap(matrix=fitz.Matrix(1, 1), alpha=False)
            assert pix.width > 0 and pix.height > 0 and p.get_text().strip()
            for link in p.get_links():
                if link.get("uri"):
                    external[link["uri"]] += 1
                else:
                    assert 0 <= link["page"] < pages and link["nameddest"]
                    internal[link["nameddest"]] += 1
    print("Rendered pages", pages, "external annotations", sum(external.values()),
          "distinct URLs", len(external), "internal annotations", sum(internal.values()))
    return external, internal


def read(stem, tex_hash, pdf_hash, pages):
    tex = check_file(Path(str(stem) + ".tex"), tex_hash)
    pdf = check_file(Path(str(stem) + ".pdf"), pdf_hash)
    return tex, pdf_targets(pdf, pages)


reg, = [x for x in rows(papers / "SERIES.tsv") if x["number"] == "A.2" and x["revision"] == "4"]
candidate, = rows(here / "PDF.tsv")
assert candidate["pdf"] == "CNNA_A2R5_EN.pdf" and candidate["pages"] == "46"
assert reg["source_sha256"] == "6b24a5ce617ba23efeb82022992c564463ca14b9ea755e630921ec32f30e0e3c"
assert reg["pdf_sha256"] == "a9b36086140396773bbbae6daf24dba88fa56fe90fbe4158983a6704aa261f28"
old, t4 = read(before, reg["source_sha256"], reg["pdf_sha256"], 48)
new, t5 = read(after, candidate["tex_sha256"], candidate["pdf_sha256"], 46)
assert t4 == t5
print("Identical multisets of external URLs and named internal destinations")
with TemporaryDirectory() as tmp:
    path = Path(tmp) / "main.tex"
    path.write_bytes(old)
    subprocess.run(["patch", "--batch", "--silent", "--forward", "--fuzz=0", str(path)],
                   input=(here / "R4_TO_R5.patch").read_bytes(), check=True, cwd=tmp)
    assert path.read_bytes() == new
print("Patch reproduced candidate bytes")
a, b = old.decode(), new.decode()
lines4, lines5 = a.splitlines(), b.splitlines()
assert len(lines4) == len(lines5)
changed = {i for i, (x, y) in enumerate(zip(lines4, lines5), 1) if x != y}
print("Edited source lines", len(changed))
terms = rows(here / "TERMS.tsv")
assert len(terms) == 41
for item in terms:
    n = int(item["line"])
    assert item["source"] == reg["source"] and 1 <= n <= len(lines4)
    assert item["edit"] == ("changed" if n in changed else "retained")
print("Indexed terminology rows", len(terms), "distinct lines", len({x["line"] for x in terms}))
checks = {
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
for what, pattern in checks.items():
    first = re.findall(pattern, a, re.S)
    assert first and first == re.findall(pattern, b, re.S), what
    print(what, len(first), "unchanged in order")
urls = [x.replace(r"\#", "#").replace(r"\_", "_") for x in first]
assert len(urls) == 600 and set(urls) == {x for x in t5[0] if ".lean" in x}
print("Distinct Lean URLs", len(set(urls)), "PDF annotations", sum(t5[0][u] for u in set(urls)))
log = (here / "CNNA_A2R5_EN.log").read_text()
assert not re.search(r"Overfull \\[hv]box|Missing character:|^! |^LaTeX Error:|LaTeX Warning: (?:Reference|Citation|There were undefined|Label\(s\) may have changed)|multiply defined|undefined references|rerun to get|rerunfilecheck Warning", log, re.I | re.M)
print("Local comparison passed. This checks selected source structures and PDF targets.")
