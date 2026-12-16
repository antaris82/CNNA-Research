#!/usr/bin/env python3
"""ChatGPT-authored exact-base registration request. No push, no reservations, no seals."""
import json
import os
from pathlib import Path
import sqlite3
import subprocess
import sys
import tempfile

def require(test, message):
    if not test:
        raise RuntimeError(message)

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def run(*args):
    subprocess.run(args, check=True)

def main():
    require(not sys.flags.optimize, "optimized Python forbidden")
    root = Path(git("rev-parse", "--show-toplevel"))
    os.chdir(root)
    folder = Path(__file__).resolve().parent
    spec = json.loads((folder / "registration.json").read_text())
    base = spec["base_sha"]
    target = git("rev-parse", "HEAD")
    require(git("rev-list", "--parents", "-n", "1", target).split() == [target, base], "handoff must be direct child of exact base; reconcile if main advanced")
    require(git("rev-parse", "--is-shallow-repository") == "false", "full history required")
    require(not git("-c", "core.fsmonitor=false", "status", "--porcelain"), "clean checkout required")
    require(not Path("knowledge/PUBLICATION_HOLD.json").exists(), "publication hold active")
    require(git("ls-remote", "--refs", "origin", "refs/heads/main").split()[:1] == [base], "remote main moved; stop")
    for path, sha in spec["files"].items():
        require(git("hash-object", str(folder / path)) == sha, f"source/evidence mismatch: {path}")
    require(spec["author"] == "chatgpt", "invalid author")
    sys.path.insert(0, str(root / "knowledge"))
    import validate_review
    validate_review.preflight()
    db = root / "knowledge" / "RESEARCH.sqlite"
    with tempfile.TemporaryDirectory(prefix="cnna-eq-register-") as tmp:
        edited = Path(tmp) / "edited.sqlite"
        with sqlite3.connect(f"file:{db}?mode=ro", uri=True) as src, sqlite3.connect(edited) as dst:
            cols = [row[1] for row in src.execute("PRAGMA table_info(proof_obligations)")]
            require(cols == spec["columns"], "unexpected canonical schema")
            stamp = src.execute("SELECT head FROM _review_catalogue_head").fetchone()
            require(stamp == (spec["expected_catalogue_head"],), "catalogue author chain moved")
            ids = {x[0] for x in src.execute("SELECT id FROM proof_obligations")} | {x[0] for x in src.execute("SELECT id FROM _review_changes")}
            require(all(r[0] not in ids for r in spec["rows"]), "task ID collision; stop and reconcile")
            src.backup(dst)
            dst.executemany("INSERT INTO proof_obligations VALUES (?,?,?,?,?,?,?,?)", spec["rows"])
            dst.commit()
        validate_review.run_review("publish-delta", str(edited), "--table", "proof_obligations", "--actor", "chatgpt", "--note", "Owner-directed Paper E event identity: exact unbuilt research source handoff CL-121–126; no candidate ready or release decision.")
    validate_review.finalize()
    with sqlite3.connect(f"file:{db}?mode=ro", uri=True) as c:
        for row in spec["rows"]:
            require(c.execute("SELECT status,assignee FROM _review_changes WHERE id=?", (row[0],)).fetchone() == ("open", None), "new task not open and unassigned")
            print("CNNA_HANDOFF_OPEN", row[0], row[1])
    print("REGISTRATION_LOCAL_PASS_ONLY: inspect author delta; commit on this exact branch; full gate and exact host lease still required.")

if __name__ == "__main__":
    main()
