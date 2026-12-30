"""Reproduce the three vote-only transitions and Dot's bounded X.1 replay."""
from datetime import datetime, timezone
from pathlib import Path
import csv
import io
import subprocess
import sys
import tempfile
import zipfile
from inputs import digest, folder, git, read

trial = "388d0e7ee7e4a7caaeeca91d48de0d9ffe67d135"
trial_dir = "evidence/chatgpt/x1-trial-20261230-104757/"
dot = "0e4d7feb5b0f9f5f214aba48c68641a7502ab2a4"
dot_dir = "evidence/dot/x1-trial-review-388d0e7e/"
reader = "86df2c55a26c03a63b69128bd692952b0ee03d53"
pilot = "bbeeba2b3ba08aa85af945356c761bd6c27bf7da"
register = "papers/SERIES.tsv"

# Comment IDs, creation times and scope are transcribed from issue 76. Git does not supply these.
batches = [
    ("2f0593d4550aca87894a99792db4ffc32cc4e228", "3522bb4096c74e17b59b7586e79c1976931410f0",
     "3aff4e7fa449e3f7ec472530beaca3a37aa12909", "9a766b776c2e9bad783a7972c087fc85a381b137",
     {"A.2R17", "B.1R10", "C.1R10", "H.1R11", "Z.1R8"},
     (("dot_vote", "8216586717", "09:34:08"), ("claude_vote", "8216897159", "09:46:53"))),
    ("a32ac85ec4f72c1e6343a6b7d718c95d6f755332", "93e99b321e3db61d05f7c9825a5740159f7d3f7f", "93e99b321e3db61d05f7c9825a5740159f7d3f7f", "f8747862e479d6b93b247ad5c12a187278d11078",
     {"A.2R18", "B.1R11", "C.1R11", "Z.1R9"},
     (("dot_vote", "8218407434", "10:48:21"), ("claude_vote", "8218689455", "10:59:53"))),
    ("a0110581ea83843d80110db99d09b428c576555c", "afa4a224bef9ecf47fbb3500f035bb773e5b3c69", "afa4a224bef9ecf47fbb3500f035bb773e5b3c69", "6c835c819651654b33cf6b979bdc74f1a2632149",
     {"A.2R19", "B.1R12", "Z.1R10"},
     (("claude_vote", "8219147124", "11:18:27"), ("dot_vote", "8219170379", "11:19:26"))),
]

def timestamp(commit):
    return datetime.fromisoformat(git("show","-s","--format=%cI",commit).decode().strip()).astimezone(timezone.utc)

def table():
    raw = read(trial, trial_dir+"original/CNNA_X1_Probelauf_20261230_104757.zip")
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        b = z.read("refs/2026-12-30.tsv")
    assert digest(b) == "389b95aa27e5c979cab0f1e3cf76c7bb22ee581431591dab1413ed62a53bc7aa"
    head, *rows = b.decode().splitlines()
    assert head == "# observed_utc\t2026-12-30T09:47:57.796639Z"
    assert [r.split("\t")[1] for r in rows if r.startswith("refs/heads/evidence/chatgpt/series-s1-7ccf5859\t")]==[batches[0][2]]
    observed = head.split("\t")[1]
    out = io.StringIO()
    write = csv.writer(out, delimiter="\t", lineterminator="\n").writerow
    write(["revision","field","pair_commit","submission_commit","comment","posted_utc","register_before",
           "trial_observation_utc","entry_commit","entry_committer_utc","before","after","source_sha256","pdf_sha256"])
    for i, (pin, submission, parent, entry, expected, comments) in enumerate(batches):
        assert git("log","-1","--format=%P",entry).decode().strip() == parent
        assert git("log","-1","--format=%P",submission).decode().strip() == pin
        assert git("diff","--name-only",parent,entry).decode().splitlines()==[register]
        assert read(submission,register)==read(parent,register)
        def parse(h):
            return list(csv.DictReader(read(h,register).decode().splitlines(),delimiter="\t"))
        changed = set()
        for a,b in zip(parse(parent),parse(entry),strict=True):
            if a==b:
                continue
            label = a["number"]+"R"+a["revision"]
            assert label not in changed and a["status"]=="review"
            changed.add(label)
            assert {k for k in a if a[k]!=b[k]}=={"claude_vote","dot_vote"}
            assert a["source_commit"]==a["pdf_evidence"]==pin
            for key in ("source","pdf"):
                path = "papers/"+a[key]
                data = read(pin,path)
                assert a[key+"_sha256"]==digest(data)
                assert all(read(h,path)==data for h in (submission,parent,entry))
            for field,cid,t in comments:
                posted = "2026-12-30T"+t+"Z"
                assert timestamp(submission)<datetime.fromisoformat(posted)<timestamp(entry)
                if i==0:
                    assert datetime.fromisoformat(posted)<datetime.fromisoformat(observed)<timestamp(entry)
                correction = (label,field)==("B.1R10","claude_vote")
                assert a[field]=="PENDING" and b[field].endswith("#76/"+cid)
                assert b[field].startswith("CHANGES REQUIRED " if correction else "PASS ")
                if i==1:
                    assert ("CL-397 update due" in b[field])==(label!="C.1R11")
                if i==2:
                    assert "insertion only" in b[field] and "update due" not in b[field]
                write([label,field,pin,submission,"https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-"+cid,posted,
                       parent,observed if i==0 else "",entry,timestamp(entry).isoformat(),
                       a[field],b[field],a["source_sha256"],a["pdf_sha256"]])
        assert changed==expected
    return out.getvalue().encode()

def bounded(replay):
    assert git("log","-1","--format=%P",dot).decode().strip()==trial
    for rev, prefix, name, size in [(dot,dot_dir,"DOT_SHA256SUMS",3),(trial,trial_dir,"SHA256SUMS",9)]:
        manifest = read(rev,prefix+name).decode().splitlines()
        assert len(manifest)==size
        for line in manifest:
            sha,path = line.split("  ",1)
            assert digest(read(rev,prefix+path))==sha
    log = read(dot,dot_dir+"independent_trial.log")
    cases = read(trial,trial_dir+"FAILURE_CASES.tsv").decode().splitlines()[1:]
    assert len(cases)==16 and [s.replace("\t"," ") for s in cases]==log.decode().splitlines()[-16:]
    if not replay:
        return
    with tempfile.TemporaryDirectory() as work:
        top = Path(work)
        def put(path, rev, source):
            target = top/path
            target.parent.mkdir(parents=True,exist_ok=True)
            target.write_bytes(read(rev,source))
        prior = "cnna-xy-split-review/independent-inputs/"
        for out,source in (("pilot.md","2026-12-30.md"), ("initial.tsv","refs/initial.tsv"),
                           ("refs-2026-12-30.tsv","refs/2026-12-30.tsv")):
            put(prior+out,pilot,"papers/reports/"+source)
        code = "papers/X.1/Daily/observe.py"
        put("cnna-xy-split-v2-review/"+code,reader,code)
        put("review/independent_trial.py",dot,dot_dir+"independent_trial.py")
        for suffix in ("FAILURE_CASES.tsv","original/CNNA_X1_Probelauf_20261230_104757.zip",
                       "original/CNNA_X1_Pruefprotokoll_20261230.md","original/CNNA_X1_Commits_20261230_104757.tsv"):
            put("review/"+suffix,trial,trial_dir+suffix)
        output = subprocess.check_output([sys.executable,"-I","-B","independent_trial.py"],cwd=top/"review")
        assert output==log
        print("PASS archived Dot test rerun in a temporary directory, output byte-identical")

if __name__=="__main__":
    assert sys.argv[1:] in ([],["--write"],["--dot-replay"])
    data = table()
    tsv = folder/"VOTES.tsv"
    if sys.argv[1:]==["--write"]:
        tsv.write_bytes(data)
    else:
        assert data==tsv.read_bytes()
    bounded(sys.argv[1:]==["--dot-replay"])
    print("PASS 10 + 8 + 6 vote fields, 5 + 4 + 3 unchanged pairs, 16 recorded rejection messages")
