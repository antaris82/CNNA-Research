"""Finite author checks, independent of the Lean replay. Run with python3 -B."""
import csv
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote

root = Path(__file__).resolve().parent


def require(ok, label):
    if not ok:
        raise RuntimeError(label)


def run(*args, capture=False):
    return subprocess.run([sys.executable, "-B", *args], cwd=root,
                          stdout=subprocess.PIPE if capture else None,
                          check=True).stdout


def files():
    manifest = {s.split("  ", 1)[1] for s in (root / "SHA256SUMS").read_text().splitlines()}
    manifest.add("SHA256SUMS")
    index = {unquote(s) for s in re.findall(r"\]\(([^)]+)\)", (root / "FILES.md").read_text())
             if not s.startswith("https://")}
    require(index == manifest, ("index difference", index ^ manifest))
    for name in sorted(manifest):
        require((root / name).is_file(), name)
    links = "\n".join(f.read_text() for f in (root / "links").glob("*.md"))
    sources = set()
    for name in ("products", "studies", "rigidity"):
        for row in (root / "evidence" / (name + ".tsv")).read_text().splitlines():
            _, _, path = row.split("\t")
            sources.add(path)
    mapped = {unquote(p) for p in re.findall(r"/blob/e6d305002d94a83ffc8160b5973891c2a087a6b7/([^)]+)\)", links)}
    require(len(sources) == 1338 and sources <= mapped, "external source index")
    print("study files and indexed external inputs", len(manifest), len(sources), flush=True)


def trial_check():
    with (root / "evidence/completions_9.csv").open(newline="") as stream:
        rows = list(csv.DictReader(stream))
    require(rows[0]["arm"] == "" and rows[0]["block"] == "0", "startup")
    with (root / "heralds/synthetic.csv").open(newline="") as stream:
        reader = csv.reader(stream)
        require(next(reader) == ["run", "trial", "A", "B"], "example header")
        expected = [["model", r["block"], str(int(r["arm"] == "A")), str(int(r["arm"] == "B"))]
                    for r in rows[1:]]
        require(list(reader) == expected, "synthetic mapping")
    run("heralds/test_ordered_heralds.py")
    output = run("heralds/ordered_heralds.py", "--exploratory", "heralds/synthetic.csv", capture=True)
    require(b"BA 752 5247 " in output and output == (root / "heralds/synthetic.log").read_bytes(),
            "trial script output")
    require(run("heralds/long_lags.py", capture=True) == (root / "heralds/long_lags.log").read_bytes(),
            "exploratory bounds")
    print("trial tests and two exploratory returns OK", flush=True)


if __name__ == "__main__":
    files()
    trial_check()
    run("check_review9.py")
    print("Finite checks complete. No Lean compilation or experimental data analysis performed.")
