from pathlib import Path
import argparse
import csv
import hashlib
import json
import os
import re
import subprocess
import sys
import traceback

parser = argparse.ArgumentParser(description="Review native Paper B and C staging modules")
parser.add_argument("out", type=Path, help="new directory outside the checkout")
parser.add_argument("--paper", choices=["B", "C", "both"], default="both")
args = parser.parse_args()
here = Path(__file__).resolve().parent
root = here.parents[2]
out = args.out.resolve()
if out == root or root in out.parents:
    raise SystemExit("output must be outside the repository")
out.mkdir(parents=True, exist_ok=False)
env = dict(os.environ)
env.pop("LEAN_PATH", None)
env.setdefault("LEAN_NUM_THREADS", "1")
req = json.loads((here / "REQUEST.json").read_text())
proof = root / req["review_path"]
ledger = {"status": "incomplete", "target": req["review_commit"], "steps": {}, "papers": {}}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def manifest(path, base):
    lines = path.read_text().splitlines()
    for line in lines:
        digest, name = line.split("  ", 1)
        require(sha(base / name) == digest, "hash mismatch " + name)
    return len(lines)


def save():
    (out / "result.json").write_text(json.dumps(ledger, indent=2, sort_keys=True) + "\n")


def run(label, command, paths=None):
    cmd = [str(x) for x in command]
    local_env = dict(env)
    if paths:
        local_env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
    print("+", *cmd, flush=True)
    job = subprocess.run(cmd, cwd=root, env=local_env, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, check=False)
    (out / (label + ".log")).write_bytes(job.stdout)
    ledger["steps"][label] = {"command": cmd, "exit": job.returncode,
                               "LEAN_PATH": local_env.get("LEAN_PATH")}
    save()
    require(job.returncode == 0, label + " failed, see " + label + ".log")
    return job.stdout.decode("utf-8", errors="replace")


def preflight():
    manifest(here / "SHA256SUMS", here)
    head = run("head", ["git", "rev-parse", "HEAD"]).strip()
    ledger["checkout"] = head
    parent = run("parent", ["git", "rev-parse", "HEAD^"]).strip()
    require(parent == req["review_commit"], "use the host request commit")
    tree = run("tree", ["git", "rev-parse", parent + "^{tree}"]).strip()
    require(tree == req["review_tree"], "review tree mismatch")
    for name, digest in req["review_files_sha256"].items():
        require(sha(proof / name) == digest, "unexpected file " + name)
    require(manifest(proof / "SHA256SUMS", proof) == 7, "staging file count")
    ledger["input_files"] = manifest(proof / "inputs.sha256", root)
    require(ledger["input_files"] == 1253, "dependency file count")
    require("version 4.35.0" in run("version", ["lean", "--version"]), "wrong toolchain")
    with (proof / "declarations.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    require(len(rows) == len({row["name"] for row in rows}) == 26, "declaration list")
    return rows


def check_paper(paper, spec, rows):
    mod = spec["module"]
    src = proof / (mod + ".lean")
    text = src.read_text()
    imports = re.findall(r"^import (\S+)$", text, re.M)
    require(imports == spec["imports"], "unexpected imports")
    require(not re.search(r"\b(sorry|sorryAx|admit|unsafe|axiom|Mathlib|native_decide|Classical|classical|set_option)\b", text), "source policy")
    group = [r for r in rows if r["paper"] == paper]
    require(len(group) == spec["declarations"], "declaration count")
    names = [r["name"] for r in group]
    for r in group:
        require(r["sha256"] == sha(src) and r["module"] == mod, "source binding")
        prefix = r["kind"] + " " + r["name"].split(".")[-1] + " "
        require(text.splitlines()[int(r["line"]) - 1].startswith(prefix), "anchor " + prefix)
    work = out / paper
    work.mkdir()
    target = work / (mod + ".olean")
    lib = root / ".lake/build/lib/lean"
    run(paper + "-dependencies", ["lake", "build", *["+" + m + ":olean" for m in imports]])
    paths = [work, lib]
    entry = ledger["papers"][paper]
    entry["root_olean_sha256"] = {
        m: sha(lib.joinpath(*m.split(".")).with_suffix(".olean")) for m in imports}
    run(paper + "-build", ["lean", "-DwarningAsError=true", "-R", proof, "-o", target, src], paths)
    entry["olean_sha256"] = sha(target)
    entry["source_sha256"] = sha(src)
    errors = []
    for name in [*imports, mod]:
        label = paper + "-kernel-" + name
        try:
            replay = run(label, ["leanchecker", "--verbose", name], paths)
            require("replaying " + name in replay.splitlines(), "missing replay marker " + name)
        except Exception as exc:
            errors.append(str(exc))
    query = work / ("Probe" + paper + ".lean")
    query.write_text("import " + mod + "\n" +
                     "".join("#check @" + n + "\n#print axioms " + n + "\n" for n in names))
    result = run(paper + "-axioms", ["lean", "-DwarningAsError=true", "-R", work, query], paths)
    profiles = {}
    for n in names:
        found = re.findall("^'" + re.escape(n) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", result, re.M)
        if len(found) != 1:
            errors.append("missing or duplicate axiom output " + n)
            continue
        axioms = {v.strip() for v in found[0].split(",") if v.strip()}
        profiles[n] = sorted(axioms)
        if axioms - {"propext", "Quot.sound"}:
            errors.append("unexpected axioms " + n)
    entry["axioms"] = profiles
    require(not errors, " / ".join(errors))


try:
    all_rows = preflight()
    for p, spec in req["papers"].items():
        if args.paper not in (p, "both"):
            continue
        ledger["papers"][p] = {"status": "incomplete"}
        try:
            check_paper(p, spec, all_rows)
            ledger["papers"][p]["status"] = "passed"
        except Exception as exc:
            ledger["papers"][p].update(status="failed", error=str(exc))
            (out / (p + "-exception.log")).write_text(traceback.format_exc())
            print(p, str(exc), file=sys.stderr)
        save()
    ok = bool(ledger["papers"]) and all(v["status"] == "passed" for v in ledger["papers"].values())
    ledger["status"] = ("passed" if args.paper == "both" else "selected_paper_passed") if ok else "failed"
except Exception as exc:
    ledger.update(status="blocked", error=str(exc))
    (out / "exception.log").write_text(traceback.format_exc())
    print(str(exc), file=sys.stderr)
finally:
    save()
    files = sorted(p for p in out.rglob("*") if p.is_file() and p.suffix in (".log", ".json", ".lean"))
    (out / "SHA256SUMS").write_text("".join(sha(f) + "  " + f.relative_to(out).as_posix() + "\n" for f in files))
print(ledger["status"])
sys.exit(0 if ledger["status"] in ("passed", "selected_paper_passed") else 1)
