"""Read the committed evidence. No proof module is built and no archive code is executed."""
from collections import Counter
import csv
import io
import json
import re
import tarfile
import zipfile
from check_links import batch, digest, fta, git, proof, read, snapshot

second = "6c7722616ee74e8e0ef168728ac6b24f42722a2c"
host = "7e49bf0f142ac3fb058cc295956005fd06a76505"
folder = "evidence/dot/cl397-fta-review-0e2e717c/"
author = "evidence/chatgpt/cl397-fta-a6374033/"
earlier = "a63740334ef141ccc813a6149a1b44d1bad835fb"
assert git("rev-parse", fta + ":").decode().strip() == "e13b70827fb6f2c10909a0cc5837ea16d91c1d11"
payload = read(host, folder + "dot-cl397-replay.tar.gz")
assert digest(payload) == "17865742b3eb933fb7316868e69a47c02637ef8dc406122ff5f00367dc29dbda"
with tarfile.open(fileobj=io.BytesIO(payload), mode="r:gz") as t:
    data = {}
    for member in t:
        if member.isdir():
            continue
        name = member.name.removeprefix("./")
        assert member.isfile() and name not in data
        data[name] = t.extractfile(member).read()
assert data["REPORT_DOT.md"] == read(host, folder + "REPORT_DOT.md")
for row in data["SHA256SUMS"].decode().splitlines():
    sha, path = row.split("  ", 1)
    assert digest(data[path.removeprefix("./")]) == sha, path
z = data["replay-25.zip"]
assert z == read(fta, author + "replay-25.zip")
with zipfile.ZipFile(io.BytesIO(z)) as src:
    for row in src.read("SHA256SUMS").decode().splitlines():
        sha, path = row.split("  ", 1)
        assert digest(src.read(path)) == sha, path
    records = json.loads(src.read("logs/summary.json"))
    assert records == json.loads(read(fta, author + "summary.json"))
    assert records["proof_modules"] == records["kernel_replays"] == 25
    assert "4.35.0" in records["lean"]
    assert src.read("logs/fresh.log").splitlines()[-1] == b"Fresh native build PASS 1114"
    stock = {row[0]: row[1:] for row in json.loads(data["stock-binding.json"])}
    deps = list(csv.DictReader(src.read("dependencies.tsv").decode().splitlines(), delimiter="\t"))
    assert len({r["module"] for r in deps}) == len(deps) == len(stock) == 1114
    for commit in [snapshot, earlier]:
        objects = batch([commit + ":" + r["path"] for r in deps])
        for r, (blob, b) in zip(deps, objects, strict=True):
            sha, pin, artifact, kind, _ = stock[r["module"]]
            assert sha == r["sha256"] == digest(b) and pin == blob
            assert re.fullmatch("[0-9a-f]{64}", artifact)
    modes = {}
    common = set()
    prior = json.loads(read("4ce8e38a9bec3a34c797a82a12cbd3ae9ecfedd6",
                            "evidence/chatgpt/omega-polar-followup-1f91a212/summary.json"))
    for m, sha, artifact, mode, _ in json.loads(data["candidate-artifacts.json"]):
        assert m not in modes and re.fullmatch("[0-9a-f]{64}", artifact)
        modes[m] = mode
        b = src.read("lean/" + m + ".lean")
        assert b == read(fta, proof + m + ".lean")
        assert digest(b) == sha == records["source_hashes"][m]
        if prior["source_hashes"].get(m) == sha:
            common.add(m)
        root = "reused/" if mode.startswith("first-package") else "independent-logs/"
        assert ("replaying " + m).encode() in data[root + m + ".kernel.log"]
        assert ("replaying " + m).encode() in src.read("logs/" + m + ".kernel.log")
    assert len(common) == 7
    assert Counter(modes.values()) == {"fresh Build+Kernel PASS": 22, "first-package Build+Kernel PASS": 3}
    assert {m for m in modes if modes[m].startswith("first-package")} == {"Quadratic", "Deflation", "Boundaries"}
    def profiles(raw):
        result = {}
        for line in raw.decode().splitlines():
            if line.startswith("MOD\t"):
                continue
            tag, module, name, axioms = line.split("\t")
            assert tag == "DECL" and module in modes and name not in result
            result[name] = (module, tuple(sorted(re.findall(r"[\w.]+", axioms))))
        return result
    checked = profiles(data["independent-logs/audit.log"])
    assert checked == profiles(src.read("logs/audit.log")) and len(checked) == 879
    assert Counter(a for m, a in checked.values()) == {
        (): 336, ("Quot.sound",): 185, ("propext",): 5, ("Quot.sound", "propext"): 353}
    def explicit(raw):
        lines = raw.decode().splitlines()
        assert len(lines) == 343
        return sorted(lines)
    assert explicit(src.read("logs/print-axioms.log")) == explicit(data["independent-logs/print-axioms.log"])
    assert data["independent-logs/execute.log"].splitlines() == [b"true"] * 9

prefix = "CNNA.WordPolar.Track."
edges = {}
for row in data["independent-replay.log"].decode().splitlines():
    if row.startswith("DEP\t"):
        tag, start, end, result = row.split("\t")
        assert (start, end) not in edges
        edges[start, end] = result
for start in ["byDegree", "fundamental", "solve"]:
    name = prefix + "FTA." + start
    assert edges[name, prefix + "FTA.byDegree"] == "true"
    for end in ["ApproximateMonic", "from_approximate", "FTA.producer", "FTA.approximateMonic", "FTA.viaLists"]:
        assert edges[name, prefix + end] == "false"
    assert edges[name, "Classical.choice"] == "false"
review = read(second, "evidence/claude/cl397-fta-review/REPORT.md").decode()
assert all(x in review for x in [fta, "25/25", "130 s", "71 s", "UnaryPath.concat", "1.114"])
print("Source and host manifests, 1114 input bindings, 25 module logs, seven shared sources checked.")
print("879 profiles, 343 explicit queries, nine probes and recorded dependency exclusions agree.")
print("The additional interpreter timings come from the separate review report.")
