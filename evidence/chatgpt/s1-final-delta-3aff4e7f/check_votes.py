"""Reproduce the observed register transition. Read the two linked opinions for their meaning."""
import csv
from datetime import datetime
import io
import sys
import zipfile
from check_links import baseline, digest, folder, git, read

source = "2f0593d4550aca87894a99792db4ffc32cc4e228"
submission = "3522bb4096c74e17b59b7586e79c1976931410f0"
observed = "3aff4e7fa449e3f7ec472530beaca3a37aa12909"
trial = "388d0e7ee7e4a7caaeeca91d48de0d9ffe67d135"
archive = "evidence/chatgpt/x1-trial-20261230-104757/original/CNNA_X1_Probelauf_20261230_104757.zip"
register = "papers/SERIES.tsv"
expected = {"A.2": "17", "B.1": "10", "C.1": "10", "H.1": "11", "Z.1": "8"}
# Creation times and comment IDs were transcribed from GitHub issue 76. Git does not supply these.
events = {"dot_vote": ("8216586717", "2026-12-30T09:34:08Z"),
          "claude_vote": ("8216897159", "2026-12-30T09:46:53Z")}

def collect():
    with zipfile.ZipFile(io.BytesIO(read(trial, archive))) as z:
        data = z.read("refs/2026-12-30.tsv")
    assert digest(data) == "389b95aa27e5c979cab0f1e3cf76c7bb22ee581431591dab1413ed62a53bc7aa"
    header, *refs = data.decode().splitlines()
    label, when = header.split("\t")
    assert label == "# observed_utc" and when == "2026-12-30T09:47:57.796639Z"
    branch = "refs/heads/evidence/chatgpt/series-s1-7ccf5859"
    assert [r["object_sha"] for r in csv.DictReader(refs, delimiter="\t") if r["ref"] == branch] == [observed]
    for h, parent in [(baseline, observed), (observed, submission + " 9c9c869710d63483c5fd01ec338f561e8ddb026a"), (submission, source)]:
        assert git("log", "-1", "--format=%P", h).decode().strip() == parent
    assert git("diff", "--name-only", observed, baseline).decode().splitlines() == [register]
    recorded = git("log", "-1", "--format=%cI", baseline).decode().strip()
    assert read(submission, register) == read(observed, register)
    def rows(h):
        return list(csv.DictReader(read(h, register).decode().splitlines(), delimiter="\t"))
    before, after = rows(observed), rows(baseline)
    buf = io.StringIO()
    out = csv.writer(buf, delimiter="\t", lineterminator="\n")
    out.writerow(["paper", "role", "comment", "created_utc", "observed_utc", "before", "entry_committer_time",
                  "entered", "source_sha256", "pdf_sha256"])
    changed = {}
    votes = []
    for a, b in zip(before, after, strict=True):
        if a == b:
            continue
        n = a["number"]
        assert n not in changed and a["status"] == "review"
        assert {k for k in a if a[k] != b[k]} == set(events)
        assert a["source_commit"] == a["pdf_evidence"] == source
        changed[n] = a["revision"]
        for col in ["source", "pdf"]:
            path = "papers/" + a[col]
            raw = read(source, path)
            assert digest(raw) == a[col + "_sha256"]
            assert all(raw == read(h, path) for h in (submission, observed, baseline))
        for field, (cid, posted) in events.items():
            assert datetime.fromisoformat(posted) < datetime.fromisoformat(when) < datetime.fromisoformat(recorded)
            assert a[field] == "PENDING" and b[field].endswith("#76/" + cid)
            status = "CHANGES REQUIRED" if (n, field) == ("B.1", "claude_vote") else "PASS"
            assert b[field].startswith(status + " ")
            votes.append(status)
            out.writerow([n + "R" + a["revision"], field, "https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-" + cid,
                          posted, when, a[field], recorded, b[field], a["source_sha256"], a["pdf_sha256"]])
    assert changed == expected and votes.count("PASS") == 9 and votes.count("CHANGES REQUIRED") == 1
    assert sum(r[field].startswith("PASS") for r in after if r["status"] == "review" for field in events) == 27
    return buf.getvalue().encode()

if __name__ == "__main__":
    result = collect()
    path = folder / "VOTES.tsv"
    if sys.argv[1:] == ["--write"]:
        path.write_bytes(result)
    else:
        assert not sys.argv[1:] and path.read_bytes() == result
    print("Five unchanged TeX/PDF pairs, ten entries, nine PASS and one CHANGES REQUIRED. Only vote fields changed.")
