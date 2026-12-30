"""Reproduce the path and range counts for exactly the fourteen S1 texts of this submission."""
from collections import Counter, defaultdict
from pathlib import Path
import csv
import hashlib
import io
import re
import subprocess
import sys
import tomllib

if not __debug__:
    raise SystemExit("Run Python without optimization.")
folder = Path(__file__).resolve().parent
repo = folder.parents[2]
papers = repo / "papers"
snapshot = "1f91a2127cb34fcc04724cb8ab4554310972d50e"
baseline = "f8747862e479d6b93b247ad5c12a187278d11078"
revised = {"A.2": 19, "B.1": 12, "Z.1": 10}
fta = "0e2e717c45d7fe7471ee9a5ae7654a837e85e4d1"
proof = "candidates/staging/chatgpt/cl397-fta-a6374033/lean/"
added = {
    "A.2": ["FRoot:79:101"],
    "B.1": ["FNative:13:54", "FCoeffs:68:79", "FLists:81:105", "FResidual:17:120",
            "FNear:59:69", "FRoot:79:101"],
    "Z.1": ["FNative:13:54"],
}
pattern = re.compile(r'https://github\.com/antaris82/CNNA-Research/blob/([0-9a-f]{40})/([^{}\s]+?\.lean)(?:\\?#L(\d+)(?:-L(\d+))?)?')

def git(*args, data=None):
    return subprocess.check_output(["git", "-C", str(repo), *args], input=data)

def read(pin, path):
    return git("show", pin + ":" + path)

def digest(b):
    return hashlib.sha256(b).hexdigest()

def batch(queries):
    raw = git("cat-file", "--batch", data=("".join(q + "\n" for q in queries)).encode())
    f = io.BytesIO(raw)
    for q in queries:
        header = f.readline().decode().strip().split()
        assert len(header) == 3 and header[1] == "blob", (q, header)
        sha, _, size = header
        b = f.read(int(size))
        assert hashlib.sha1(("blob " + size + "\0").encode() + b).hexdigest() == sha
        assert f.read(1) == b"\n"
        yield sha, b
    assert not f.read()

def previous():
    text = read(baseline, "papers/SERIES.tsv").decode()
    selected = [r for r in csv.DictReader(text.splitlines(), delimiter="\t") if r["status"] == "review"]
    assert len(selected) == len({r["number"] for r in selected}) == 14
    return selected

def paths():
    inventory = {p: m.split()[2] for line in git("ls-tree", "-rz", snapshot).decode().split("\0")
                 if line for m, p in [line.split("\t", 1)] if p.endswith(".lean")}
    native = set()
    for lib in tomllib.loads(read(snapshot, "lakefile.toml").decode())["lean_lib"]:
        for mod in lib["globs"]:
            path = (lib.get("srcDir", ".") + "/" + mod.replace(".", "/") + ".lean").removeprefix("./")
            assert path in inventory and path not in native
            native.add(path)
    prefix = "CONTINUUM_RESEARCH/MATHLIB_BRIDGE/"
    comp = {p for p in inventory if p.startswith(prefix) and "/" in p[len(prefix):]
            and p[len(prefix):].split("/")[0] in ("Kinematics", "Dynamics", "Bridge", "FoilCandidate")}
    assert not native & comp and (len(native), len(comp), len(inventory)) == (3427, 719, 6219)
    links, old = defaultdict(list), Counter()
    for r in previous():
        n = r["number"]
        rev = revised.get(n, int(r["revision"]))
        name = "CNNA_" + n.replace(".", "") + f"R{rev}_EN.tex"
        before = (papers / r["source"]).read_bytes()
        assert digest(before) == r["source_sha256"]
        prior = Counter(pattern.findall(before.decode()))
        old.update(prior)
        current = pattern.findall((papers / n / name).read_text(encoding="utf-8"))
        extra = Counter((fta, proof + module + ".lean", lo, hi)
                        for module, lo, hi in (key.split(":") for key in added.get(n, [])))
        assert prior + extra == Counter(current), (name, prior + extra - Counter(current), Counter(current) - prior - extra)
        for pin, path, start, end in current:
            links[path].append((n + "R" + str(rev), pin, start, end))
    assert old.total() == 2902 and len(old) == 2596
    pairs = sorted(set((pin, p) for p in links for _, pin, _, _ in links[p]))
    files = {}
    for pair, (blob, data) in zip(pairs, batch([c + ":" + p for c, p in pairs]), strict=True):
        files[pair] = blob, len(data.decode("utf-8").splitlines())
    table = io.StringIO()
    writer = csv.writer(table, delimiter="\t", lineterminator="\n")
    writer.writerow(["path", "class_at_1f91a212", "snapshot_blob", "cited_blobs", "papers", "occurrences", "targets"])
    classes = Counter()
    seen, total = set(), 0
    for p, items in sorted(links.items()):
        cat = "native" if p in native else "comparison" if p in comp else "other" if p in inventory else "outside"
        classes.update([cat])
        blobs, labels, targets = set(), set(), set()
        for label, pin, start, end in items:
            sha, length = files[pin, p]
            assert 1 <= int(start or 1) <= int(end or start or 1) <= length, (pin, p, start, end, length)
            blobs.add(sha)
            labels.add(label)
            targets.add((pin, p, start, end))
        if p in inventory:
            assert blobs == {inventory[p]}
        writer.writerow([p, cat, inventory.get(p, "-"), ",".join(sorted(blobs)), ",".join(sorted(labels)), len(items), len(targets)])
        seen.update(targets)
        total += len(items)
    print(total, "links,", len(seen), "targets,", len(pairs), "pinned files,", len(links), "paths", dict(classes))
    assert (total, len(seen), len(pairs), len(links)) == (2910, 2602, 1142, 1023)
    assert classes == {"native": 696, "comparison": 46, "other": 107, "outside": 174}
    return table.getvalue().encode()

if __name__ == "__main__":
    data = paths()
    if sys.argv[1:]:
        Path(sys.argv[1]).write_bytes(data)
    else:
        assert data == (folder / "PATHS.tsv").read_bytes()
