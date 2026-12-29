"""Cross-check Claude's existing D.2 and E.1 output against the pinned series files."""
from collections import Counter
import csv
from hashlib import sha256
import json
from pathlib import Path
import re
import sys


root = Path(__file__).resolve().parents[3]
stage = root / "candidates/staging/chatgpt/series-d2-replay-7ccf5859"
if len(sys.argv) != 3 or not __debug__:
    raise SystemExit("Run python3 match_logs.py <D.2 evidence directory> <E1_probe.log> with assertions enabled")
host = Path(sys.argv[1])
e1 = Path(sys.argv[2])


def tab(path):
    with path.open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def exact(path, digest):
    data = path.read_bytes()
    assert sha256(data).hexdigest() == digest, path
    return data.decode("utf-8")


profiles = tab(root / "papers/review/native-profiles.tsv")
sources = tab(stage / "sources.tsv")
modules = [row["module"] for row in sources]
assert len(modules) == len(set(modules)) == 18
hashes = exact(host / "SHA256SUMS", "ba09d5905f2bfbf6d5d46dab321103a21d19ee3397ca2708a369ff3f999226ce")
pairs = [line.split() for line in hashes.splitlines()]
assert len(pairs) == 26 and {p.name for p in stage.glob("*.lean")} == {file for _, file in pairs}
for digest, file in pairs:
    exact(stage / file, digest)
for item in sources:
    assert [item["source_sha256"], item["module"] + ".lean"] in pairs
build = exact(host / "build.txt", "3b476892686bc2cf669ae0c4b82a0c847a32491697ed886e7c95a7620fa590d9")
runs = [line.split() for line in build.splitlines()]
assert [name for name, status, duration in runs] == modules
assert all(status == "0" for name, status, duration in runs)
assert sum(int(item["public_queries"]) for item in sources) == 330
assert sum(row["area"] == "D.2 stock" for row in profiles) == 7


def compare(area, source, logfile, digest, count, import_count):
    driver = source.read_text(encoding="utf-8")
    imports = re.findall(r"^import (\S+)$", driver, re.M)
    assert len(set(imports)) == len(imports) == import_count
    if area == "D.2":
        assert imports == modules
    expected = [r for r in profiles if r["area"].startswith(area)]
    spec = {r["declaration"]: r["axioms"] for r in expected}
    requests = re.findall(r"^#print axioms (\S+)$", driver, re.M)
    assert requests == re.findall(r"^#check (\S+)$", driver, re.M)
    assert len(expected) == len(spec) == len(requests) == len(set(requests)) == count
    output = exact(logfile, digest)
    assert not re.search(r"\b(?:warning|error):|Classical\.choice|sorryAx", output, re.I)
    lines = [line for line in output.splitlines() if line and not line.startswith(" ")]
    assert len(lines) == 2 * count
    actual = {}
    for name, signature, line in zip(requests, lines[::2], lines[1::2], strict=True):
        assert signature.split()[0] == name, signature
        match = re.fullmatch(r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[(.*?)\])", line)
        assert match and match[1] == name, line
        dependencies = match[2].split(", ") if match[2] else []
        assert set(dependencies) <= {"propext", "Quot.sound"}
        actual[name] = " ".join(sorted(dependencies)) or "none"
    assert actual == spec
    return {"imports": import_count, "matched_declarations": count,
            "axioms": dict(sorted(Counter(actual.values()).items())), "output_sha256": digest}


result = {
    "scope": "Comparison of saved files only. No local Lean execution or independent kernel replay.",
    "D.2": {
        "evidence_commit": "3ab6fd5cce5bc4047854dc0788abed553ac0b8e5",
        "matching_lean_digests_including_driver_and_supplements": len(pairs),
        "zero_status_build_rows": len(runs),
        "module_queries": 330, "stock_queries": 7,
        **compare("D.2", stage / "D2All.lean", host / "D2All.log",
                  "ce671e14fa68cc67103f869f43c7feff3165d8c57acc374be8ded366bcb6708f", 337, 18)
    },
    "E.1": {
        "evidence_commit": "c7d5601516086b465f9a312b5fdd038c4164b9a2",
        **compare("E.1", root / "papers/E.1/Probe.lean", e1,
                  "d2e5407f59c92feb1f151806c32ac834d72e897ebe891fc04b5a74d74636f0cf", 64, 9)
    }
}
print(json.dumps(result, indent=2))
