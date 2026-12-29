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
    raise RuntimeError("Run with Python assertions enabled")

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def extract_lean(tex):
    return [s.replace("\\#", "#").replace("\\_", "_")
            for s in re.findall(r"https://[^{} ]+\.lean[^{} ]*", tex)]

def scan(rev):
    stem = papers / "A.2" / f"CNNA_A2R{rev}_EN"
    source, pdf = stem.with_suffix(".tex"), stem.with_suffix(".pdf")
    tex = source.read_text(encoding="utf-8")
    assert f"PAPER A.2R{rev} " in tex
    lean = extract_lean(tex)
    assert len(lean) == 600 and len(set(lean)) == 424
    labels = re.findall(r"\\(?:label|claim)\{([^{}]+)\}", tex)
    assert labels.count("#1") == 1
    labels.remove("#1")
    assert len(labels) == len(set(labels)) == 136
    targets = [a or b for a,b in re.findall(r"\\(?:eqref|ref)\{([^{}]+)\}|\\hyperref\[([^\]]+)\]", tex)]
    assert set(targets) <= set(labels)
    with fitz.open(pdf) as doc:
        assert len(doc) == {3: 47, 4: 48}[rev]
        assert f"A.2R{rev}" in doc[0].get_text()
        urls, dest = [], []
        for page in doc:
            assert page.get_pixmap().width > 0
            assert page.get_text().strip()
            for item in page.get_links():
                if item["kind"] == fitz.LINK_URI:
                    urls.append(item["uri"])
                else:
                    assert 0 <= item["page"] < len(doc)
                    dest.append((page.number + 1, item.get("nameddest"), item["page"] + 1))
        pins = [u for u in urls if ".lean" in u]
        assert set(pins) == set(lean)
        assert len(dest) == len(targets) == {3: 76, 4: 82}[rev]
        print(f"A.2R{rev}  {len(doc)} pages rendered, {len(targets)} internal links resolved, {len(urls)} URI annotations")
        print(f"TeX SHA-256  {digest(source)}\nPDF SHA-256  {digest(pdf)}")
        if rev == 4:
            for n, phrase in [(1,"What must be given"), (2,"The assumption has only moved"),
                              (19,"Where does the imaginary unit enter"), (36,"Stueckelberg"),
                              (40,"The paper opened by asking")]:
                assert phrase in " ".join(doc[n-1].get_text().split())
            for n, target, p in [(2,"6.2",18), (2,"8.3",31), (2,"8.1",30),
                                 (19,"8.1",30), (36,"8.1",30), (36,"6.2",18)]:
                assert (n, "subsection." + target, p) in dest
            row = next(csv.DictReader((here / "PDF.tsv").read_text().splitlines(), delimiter="\t"))
            assert (row["pdf"],row["pages"],row["engine"]) == (pdf.name,"48","xelatex")
            assert (digest(pdf),digest(source)) == (row["pdf_sha256"],row["tex_sha256"])
    return source, tex, lean, pins, labels, targets, urls

old, a, ax, ap, al, at, au = scan(3)
new, b, bx, bp, bl, bt, bu = scan(4)
assert digest(old) == "7a7e5dc562b7c98b70ed71c0d7b5e4bb752a002368001ea31fc022aa0b23ebb5"
assert digest(old.with_suffix(".pdf")) == "cddc079dd63017510344c79632b6915884d08e3c2f4f88a7c69f701e824c4136"
assert ax == bx and Counter(ap) == Counter(bp) and al == bl
assert not (Counter(au) - Counter(bu))
assert not (Counter(at) - Counter(bt))
print(f"Unchanged in order  {len(bx)} Lean URLs ({len(set(bx))} distinct), {len(bl)} concrete labels")
print(f"Unchanged as a multiset  {len(bp)} Lean URI annotations including wrapped links")
print("Additional references  ", sorted((Counter(bt) - Counter(at)).elements()))
print("Additional URI annotations  ", sorted((Counter(bu) - Counter(au)).elements()))
for name,count in [("equation",58),("Verbatim",2),("tikzpicture",4)]:
    pattern = r"\\begin\{" + name + r"\}.*?\\end\{" + name + r"\}"
    blocks = re.findall(pattern, a, re.S)
    assert len(blocks) == count and blocks == re.findall(pattern, b, re.S)
    print(f"Unchanged {name} blocks  {count}")
log = (here / "CNNA_A2R4_EN.log").read_text()
assert "Output written on main.pdf (48 pages)." in log
assert not re.search(r"Overfull|Underfull|Missing character|^! |undefined references|multiply defined|rerun to get|Label\(s\) may have changed",log,re.M | re.I)
assert [line.split(" Warning:")[0] for line in log.splitlines() if " Warning:" in line] == ["Package unicode-math"]*2
print("Final log  two unicode-math notices, no bad boxes or unresolved references")
with TemporaryDirectory() as work:
    tex = Path(work) / "A.2.tex"
    tex.write_bytes(new.read_bytes())
    subprocess.run(["patch","--batch","--silent","--fuzz=0","--reverse",str(tex)],
                   input=(here / "V2_TO_R4.patch").read_bytes(), cwd=work, check=True)
    assert digest(tex) == "a32347eae33376e9af9a9031279139ec12d952cccb4671bab8333343af170522"
    print("Reverse patch recovers V2  " + digest(tex))
print("PASS for manuscript identity, layout checks and reference comparison")
