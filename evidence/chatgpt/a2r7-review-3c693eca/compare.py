"""Reproduce the R6 to R7 comparison in a checkout with the recorded source objects."""
from collections import Counter
import csv
from hashlib import sha1, sha256
from pathlib import Path
import re
from subprocess import check_output, run
import sys
from tempfile import TemporaryDirectory

import fitz

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
here = Path(__file__).resolve().parent
repo = here.parents[2]
base = here.parent / "a2r6-review-44813199"
ref = "d78726ea42cc091791aaee126b2063b10414bc37"
frozen = Path(sys.argv[1]) if len(sys.argv) > 1 else None


def rows(p):
    with p.open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def exact(p, digest):
    data = p.read_bytes()
    assert sha256(data).hexdigest() == digest, p
    return data


def inspect(data):
    urls, local, pixels, texts = Counter(), Counter(), [], []
    with fitz.open(filetype="pdf", stream=data) as doc:
        assert len(doc) == 46 and not doc.is_repaired
        for n, page in enumerate(doc, 1):
            pixels.append(sha256(page.get_pixmap(dpi=96, alpha=False).samples).digest())
            texts.append(" ".join(page.get_text().split()))
            assert texts[-1] and "\ufffd" not in texts[-1]
            for t in page.get_links():
                assert not t["from"].is_empty and t["from"].intersects(page.rect)
                if t.get("uri"):
                    urls[n, t["uri"]] += 1
                else:
                    assert t["nameddest"] and 0 <= t["page"] < len(doc)
                    name = t["nameddest"]
                    dest = t["page"] + 1
                    # The new page-38 phantom section precedes the old page-46 anchors.
                    if dest == 46 and name.startswith("section*.") and data == pdf7:
                        name = "section*." + str(int(name.split(".")[-1]) - 1)
                    local[n, dest, name] += 1
    return urls, local, pixels, texts


def leans(s):
    return [v.replace(r"\#", "#").replace(r"\_", "_")
            for v in re.findall(r"https://[^{} ]+\.lean[^{} ]*", s)]


rec, = rows(here / "PDF.tsv")
assert (rec["pdf"], rec["pages"], rec["engine"]) == ("CNNA_A2R7_EN.pdf", "46", "xelatex")
old = exact(base / "CNNA_A2R6_EN.tex", "9bc01db89a752a148505706ee1b0db91f4843a06fa33ce18c9dc2effa8c1c7e7")
new = exact(here / "CNNA_A2R7_EN.tex", rec["tex_sha256"])
print("A.2R7 source", rec["tex_sha256"])
print("A.2R7 PDF", rec["pdf_sha256"])
with TemporaryDirectory() as tmp:
    p = Path(tmp) / "main.tex"
    p.write_bytes(old)
    run(["patch", "--silent", "--batch", "--forward", "--fuzz=0", str(p)], cwd=tmp,
        input=(here / "R6_TO_R7.patch").read_bytes(), check=True)
    assert p.read_bytes() == new
a, b = old.decode(), new.decode()
start = b.index(r"\textbf{The foil.}")
end = b.index("% 315 para")
assert start < end
opening = r"\textbf{Abstract.}"
def part(text, left, right):
    assert text.count(left) == 1
    offset=text.index(left)
    return text[offset:text.index(right,offset)]

assert part(a,opening,r"\section*{From words") == part(b,opening,r"\section*{From words")
assert part(a,r"% 2 section",r"\clearpage"+"\n"+r"\markboth{One tree, many views}{}"+"\n"+r"\textbf{8.") == part(b,r"% 2 section",r"\markboth{One tree, many views}{}"+"\n"+r"\textbf{8.")
assert part(a,r"\textbf{8. What survives a change", "The paper opened by asking") == part(b,r"\textbf{8. What survives a change", r"\phantomsection\label{why-continued}")
assert a[a.index("The original tree is available throughout."):] == b[b.index("The original tree is available throughout."):start] + b[end:]
across=part(b,r"\phantomsection\label{why-continued}",r"\bottomrule")
newrefs=re.findall(r"\\seriesref\{([^}]+)\}", across)
assert newrefs == "D.1 C.1 D.2 H.1 D.3 D.4 E.2 F.1 G.1 H.1".split()
assert b.count(r"\pageref{why-continued}")==b.count(r"\label{why-continued}")==1
simplified=b.replace(across,"").replace(r"\pageref{why-continued}", "")
print("Patch reconstructs R7 byte for byte. Abstract, main results, proof text and station descriptions preserved.")
print("Nine continuation rows, ten series citations and one new page reference.")
for k, pattern in [
        ("Numbered equations", r"\\begin\{equation\}.*?\\end\{equation\}"),
        ("Unnumbered displays", r"\\\[.*?\\\]"),
        ("Diagrams", r"\\begin\{tikzpicture\}.*?\\end\{tikzpicture\}"),
        ("Labels, claims and references", r"\\(?:ref|eqref|label|claim|seriesref|pageref)\{[^}]+\}")]:
    original = re.findall(pattern, a, re.S)
    assert original and original == re.findall(pattern, simplified, re.S)
    print(k, len(original), "unchanged")
table = rows(here / "TABLE.tsv")
assert [r["number"] for r in table] == newrefs
for r in table:
    assert r["row"]+" & " in across
    prior=exact(repo / "papers" / r["prior"], r["prior_sha256"]).splitlines(keepends=True)
    current=exact(repo / "papers" / r["current"], r["current_sha256"]).splitlines(keepends=True)
    for span in r["ranges"].split(","):
        lo,hi=map(int,span.split("-"))
        assert 1 <= lo <= hi <= len(prior)
        assert current[lo-1:hi] == prior[lo-1:hi]
print("All cited ranges of the nine table rows agree before and after the five corrections.")
add = leans(b[start:end])
assert len(leans(a)) == 600 and len(leans(b)) == 606 and len(set(add)) == len(add) == 6
assert not set(add).intersection(leans(a))
assert [u for u in leans(b) if u not in add] == leans(a)
print("Lean references 600 -> 606, all previous targets in order.")
sources = {}
for r in rows(here / "SOURCES.tsv"):
    revision = r["commit"]
    assert revision == ("a289477c3bd955d13f2642bae9fb41fff3df646c" if r["role"]=="opening" else ref)
    path = r["path"]
    raw = ((frozen / Path(path).name).read_bytes() if frozen else
           check_output(["git", "show", f"{revision}:{path}"], cwd=repo))
    assert sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest() == r["git_blob"]
    assert sha256(raw).hexdigest() == r["sha256"]
    sources[path] = raw.decode().splitlines()
assert len(sources) == 11
print("Eleven source objects verified by Git blob and SHA-256, including four for the opening.")
for src in rows(here / "SOURCES.tsv"):
    if src["role"] == "opening":
        assert any(src["commit"]+"/"+src["path"]+"#" in link for link in leans(a))
for u, name in zip(add, [
        "ff_foil_interface_two_errors", "ff_foil_separated_interval",
        "actual_commutator_action_scale", "response_action_scale_arity",
        "oscillator_actual_position_limit", "oscillator_middle_rate_is_top_derivative"], strict=True):
    path, lo, hi = re.fullmatch("https://github.com/antaris82/CNNA-Research/blob/" + ref +
                                r"/(.+\.lean)#L(\d+)-L(\d+)", u).groups()
    lines = sources[path]
    lo, hi = int(lo), int(hi)
    assert 1 <= lo <= hi < len(lines)
    assert re.match("theorem " + name + r"\b", lines[lo-1])
    assert lines[hi-1].strip() and lines[hi].strip() in {"", "end"}
    assert not re.search(r"\b(sorry|admit|native_decide)\b", "\n".join(lines[lo-1:hi]))
    print(Path(path).name, lo, hi, name)
pdf7 = exact(here / rec["pdf"], rec["pdf_sha256"])
o = inspect(exact(base / "CNNA_A2R6_EN.pdf", "65323b072026a3eecb4e507fd04b22c36866ce772941b3b04faa12ce31231a1c"))
n = inspect(pdf7)
series="https://github.com/antaris82/CNNA-Research/tree/evidence/chatgpt/series-s1-7ccf5859/papers/"
expected=o[0].copy()
for slug in ["C.1","D.2","D.3","D.4"]:
    assert expected[38,series+slug] >= 1
    expected[38,series+slug] -= 1
    expected[37,series+slug] += 1
expected.update((38, series+slug) for slug in newrefs)
expected.update((44, x) for x in add)
assert n[0]==expected
assert n[1] == o[1] + Counter({(2,38,"section*.3"):1})
assert set(leans(b)) == {u for _, u in n[0] if ".lean" in u}
print("External annotations", o[0].total(), "->", n[0].total(), "including all six new Lean links on page 44.")
print("Internal links",o[1].total(),"->",n[1].total(),"including page 2 to 38. Prior page targets preserved.")
for k, label in ((2, "96 dpi pixels"), (3, "text")):
    changed = [i for i, (x, y) in enumerate(zip(o[k], n[k], strict=True), 1) if x != y]
    print("Both PDFs rendered, 46 pages each. Differences in", label, changed)
    assert changed == [1, 2, 37, 38, 44]
assert "A.2R7" in n[3][0] and "The table continues on page 38." in n[3][1]
assert "Necessity has a separate Lean draft" in n[3][37]
assert re.sub(r"The foil\..*?(?=An isolated research candidate)", "", n[3][43]) == o[3][43]
assert all(s in n[3][43] for s in ("within Middle", "Other comparisons", "Rate and derivative",
                                   "need their own foil", "Preserved test pairings"))
log = (here / "CNNA_A2R7_EN.log").read_text()
assert not re.search(r"Overfull \\[hv]box|Missing character:|^! |^LaTeX Error:|^LaTeX Warning:|multiply defined|undefined references|rerun to get|rerunfilecheck Warning", log, re.I | re.M)
assert log.count("Package unicode-math Warning:") == 2 and "main.pdf (46 pages)" in log
print("Two unicode-math package warnings. No missing glyph, overfull box or unresolved reference.")
gtex = exact(repo / "papers/G.1/CNNA_G1R5_EN.tex", "89a2adabe969baa4c5e0a81c95e0af7ac0cba5389bceb20e43084b21954bc7c0").decode()
gpdf = exact(repo / "papers/G.1/CNNA_G1R5_EN.pdf", "54d4ea2036f988d5fcaea9db458c713989e0748c2e701a7873d9e12448cbe2d8")
assert "rotating two-mode control" in gtex.splitlines()[284]
with fitz.open(filetype="pdf", stream=gpdf) as doc:
    txt = [" ".join(page.get_text().split()) for page in doc]
    page, = [i for i, s in enumerate(txt, 1) if "rotating two-mode control" in s]
    assert not re.search(r"\bfoil\b", " ".join(txt), re.I)
    print("G.1R5 page", page, "uses rotating two-mode control.")
print("Editorial and source checks only. No new Lean execution or independent review.")
