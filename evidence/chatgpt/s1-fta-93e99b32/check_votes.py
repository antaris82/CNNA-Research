"""Bind the eight previous manuscript assessments to the exact pairs they address."""
import csv
import io
import sys
from check_links import baseline, digest, folder, git, read

submitted = "93e99b321e3db61d05f7c9825a5740159f7d3f7f"
files = "a32ac85ec4f72c1e6343a6b7d718c95d6f755332"
comments = {
    "claude_vote": ("8218689455", "2026-12-30T10:59:53Z"),
    "dot_vote": ("8218407434", "2026-12-30T10:48:21Z"),
}
expected = {("A.2", "18"), ("B.1", "11"), ("C.1", "11"), ("Z.1", "9")}
path = "papers/SERIES.tsv"
assert git("rev-parse", baseline + "^").decode().strip() == submitted
assert git("diff", "--name-only", submitted, baseline).decode().splitlines() == [path]

def register(pin):
    return list(csv.DictReader(read(pin, path).decode().splitlines(), delimiter="\t"))

before, after = register(submitted), register(baseline)
assert len(before) == len(after) == 110
out = io.StringIO()
writer = csv.writer(out, delimiter="\t", lineterminator="\n")
writer.writerow(["paper", "revision", "pair_commit", "source_sha256", "pdf_sha256", "field",
                 "comment", "created_utc", "scope"])
found = set()
for p, r in zip(before, after, strict=True):
    key = r["number"], r["revision"]
    if r["status"] != "review" or key not in expected:
        assert p == r
        continue
    assert {k for k in r if r[k] != p[k]} == set(comments)
    assert r["source_commit"] == r["pdf_evidence"] == files
    for field in ("pdf", "source"):
        name = "papers/" + r[field]
        original = read(files, name)
        assert original == read(submitted, name) == read(baseline, name)
        assert digest(original) == r[field + "_sha256"]
    for field, (cid, when) in comments.items():
        assert p[field] == "PENDING" and r[field].startswith("PASS") and r[field].endswith("#76/" + cid)
        assert ("CL-397 update due" in r[field]) == (r["number"] != "C.1")
        assert (key, field) not in found
        found.add((key, field))
        url = "https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-" + cid
        writer.writerow([*key, files, r["source_sha256"], r["pdf_sha256"], field, url, when, r[field]])
assert found == {(k, field) for k in expected for field in comments}
result = out.getvalue().encode()
if sys.argv[1:] == ["--write"]:
    (folder / "VOTES.tsv").write_bytes(result)
else:
    assert result == (folder / "VOTES.tsv").read_bytes()
print("Four previous pairs, eight vote fields, no other register change at", baseline)
