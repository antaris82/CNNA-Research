"""Follow the same files through assessment, registration and replacement."""
from collections import Counter
import csv
import io
import re
import sys
from inputs import digest, folder, git, new_pin, read
from register import batches, register

submitted = "afa4a224bef9ecf47fbb3500f035bb773e5b3c69"
pairs = "a0110581ea83843d80110db99d09b428c576555c"
inventory = "729fa12db6cc2e9ff60554a10c66a9a41616c421"
columns = ("claude_vote", "dot_vote")
new = {"A.2": "19", "B.1": "12", "Z.1": "10"}
history = [batches[0][2], batches[0][3], batches[1][1], batches[1][3], submitted, batches[2][3]]
expected = [(18,0,10,0),(27,1,0,0),(20,0,8,0),(28,0,0,6),(22,0,6,0),(28,0,0,0)]

def rows(h):
    return list(csv.DictReader(read(h, register).decode().splitlines(), delimiter="\t"))

def active(h):
    selected = [r for r in rows(h) if r["status"]=="review"]
    assert len(selected)==len({r["number"] for r in selected})==14
    return {r["number"]:r for r in selected}

def summary():
    buf=io.StringIO()
    write=csv.writer(buf,delimiter="\t",lineterminator="\n").writerow
    write(["commit","active_pairs","pass","changes_required","pending","pass_with_CL397_update_due","revisions_waiting_for_votes"])
    for h, want in zip(history, expected, strict=True):
        records=active(h)
        values=[r[k] for r in records.values() for k in columns]
        counts=(sum(v.startswith("PASS ") for v in values),sum(v.startswith("CHANGES REQUIRED ") for v in values),
                values.count("PENDING"), sum(v.startswith("PASS ") and "CL-397 update due" in v for v in values))
        assert counts==want and sum(counts[:3])==28
        labels=[no+"R"+r["revision"] for no,r in records.items() if any(r[k]=="PENDING" for k in columns)]
        write([h,len(records),*counts,",".join(labels) or "-"])
    return buf.getvalue().encode()

def transitions():
    for earlier, later in ((history[1],history[2]),(history[3],history[4])):
        old,now=active(earlier),active(later)
        archived=rows(later)
        assert old.keys()==now.keys()
        changed={n for n in old if old[n]!=now[n]}
        assert changed==({"A.2","B.1","C.1","Z.1"} if earlier==history[1] else set(new))
        for n in changed:
            prev,cur=old[n],now[n]
            assert archived.count(dict(prev,status="historical proof"))==1
            assert int(cur["revision"])==int(prev["revision"])+1
            assert all(cur[k]=="PENDING" for k in columns)
            for k in ("source","pdf"):
                assert cur[k]!=prev[k]
                assert digest(read(later,"papers/"+prev[k]))==prev[k+"_sha256"]
                assert digest(read(later,"papers/"+cur[k]))==cur[k+"_sha256"]
    assert active(history[3])["C.1"]==active(submitted)["C.1"]
    for h,p in [(submitted,pairs),(pairs,inventory),(inventory,history[3])]:
        assert git("log","-1","--format=%P",h).decode().strip()==p
    assert read(pairs,register)==read(history[3],register)
    changed=set(git("diff","--name-only",inventory,pairs).decode().splitlines())
    selected=active(submitted)
    assert changed=={"papers/"+selected[n][k] for n in new for k in ("source","pdf")}
    for n,revision in new.items():
        row=selected[n]
        assert row["revision"]==revision and row["pdf_evidence"]==row["source_commit"]==pairs
        for k in ("pdf","source"):
            path="papers/"+row[k]
            assert read(pairs,path)==read(submitted,path)
    assert not git("diff","--name-only",history[0],history[-1],"--","papers/X.1","papers/Y.1","papers/reports","*.lean")
    # Count occurrences in the 14 stored active sources, independently of any PDF line wraps.
    pattern=re.compile(r"/blob/([0-9a-f]{40})/([^}\s]+?\.lean)(?:\\?#L(\d+)(?:-L(\d+))?)?")
    def links(h,n):
        return Counter(pattern.findall(read(h,"papers/"+active(h)[n]["source"]).decode()))
    counts=Counter()
    for n in selected:
        a,b=links(history[3],n),links(submitted,n)
        assert not a-b and (b-a).total()=={"A.2":1,"B.1":6,"Z.1":1}.get(n,0)
        assert all(t[0]==new_pin for t in (b-a))
        counts.update(b)
    assert (counts.total(),len(counts),len({t[1] for t in counts}))==(2910,2602,1023)

if __name__=="__main__":
    assert sys.argv[1:] in ([],["--write"])
    data=summary()
    transitions()
    if sys.argv[1:]==["--write"]:
        (folder/"STATES.tsv").write_bytes(data)
    else:
        assert data==(folder/"STATES.tsv").read_bytes()
    print("PASS six selections, two revision changes, all archived votes retained and 28 internal passes after entry")
