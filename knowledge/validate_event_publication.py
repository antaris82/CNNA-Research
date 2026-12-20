"""Reduced publication tier: append-only event commits, optionally one new sealed candidate.

Every commit in BASE..TARGET must have exactly one parent and may only ADD regular
files (mode 100644) at
  knowledge/events/<actor>/<32 hex>.json         (review.py events; add only), or
and may add, modify or delete regular files only inside an OPEN claim directory
  candidates/<task>/<claim>/...                  (drafts/checkpoints and the sealing submission),
where OPEN means: production replay of the exact parent reports the task
in_progress with the matching claim and assignee, and no event in the parent
names the directory as candidate_dir (sealed directories are immutable). An added event naming an open directory seals it and must have state
candidate_ready, partial or blocked; an added event naming a sealed directory is a
review event and must not have one of these author states.
Everything else (other paths, renames, mode changes, symlinks, submodules, merges)
is refused.
Content binding (event path/actor/id, manifest digest == resolution_revision, file
list, report sections) is then enforced by the production replay
(`review.py rebuild`, `review.py conflicts --assert-clear`) on the exact target.
Everything else needs the full gate (validate_publication.py).

A PASS is technical evidence for this tier only, not an approval.
"""
import argparse
import json
import os
import re
import subprocess
import sys
import sqlite3
import tempfile
from pathlib import Path

import validate_publication as p
import validate_review as v

HOLD = p.HOLD
EVENT = re.compile(r"knowledge/events/(chatgpt|claude|dot)/[0-9a-f]{32}\.json")
CAND = re.compile(r"(candidates/(?:CL-[0-9]+[a-z]?|CR-[a-z]+-[0-9a-f]{32})/[0-9a-f]{32})/.+")
CAND_STATES = {"candidate_ready", "partial", "blocked"}


def gitc(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True)


def added_files(repo, commit):
    """Return [(path, newmode, status)] for commit against its single parent."""
    parents = gitc(repo, "rev-list", "--parents", "-n", "1", commit).split()[1:]
    p.require(len(parents) == 1, f"{commit}: exactly one parent required (no merges)")
    raw = gitc(repo, "diff", "--raw", "-z", "--no-renames", "--no-abbrev", parents[0], commit)
    tokens = raw.split("\0")
    out = []
    for i in range(0, len(tokens) - 1, 2):
        meta, path = tokens[i], tokens[i + 1]
        if not meta:
            break
        _old, new, _a, _b, status = meta.lstrip(":").split(" ")
        out.append((path, new, status, parents[0]))
    return out


def events_at(repo, commit):
    """All event JSON objects in a commit, read with one cat-file batch."""
    names = gitc(repo, "ls-tree", "-r", "--name-only", commit, "--", "knowledge/events").split("\n")
    names = [n for n in names if n.endswith(".json")]
    if not names:
        return {}
    blob = subprocess.run(["git", "-C", str(repo), "cat-file", "--batch"],
                          input="".join(f"{commit}:{n}\n" for n in names).encode(),
                          capture_output=True, check=True).stdout
    out, i = {}, 0
    for n in names:
        header_end = blob.index(b"\n", i)
        size = int(blob[i:header_end].split()[2])
        out[n] = json.loads(blob[header_end + 1:header_end + 1 + size])
        i = header_end + 1 + size + 1
    return out


def active_claims_at(repo, commit):
    """Use production replay, not historical reservation presence, at the exact parent."""
    env = {k: x for k, x in os.environ.items() if not k.startswith("PYTHON")}
    with tempfile.TemporaryDirectory(prefix="cnna-claim-") as tmp:
        checkout = Path(tmp) / "parent"
        subprocess.run(["git", "-C", str(repo), "worktree", "add", "--detach", str(checkout), commit], check=True, stdout=subprocess.DEVNULL)
        try:
            for args in (("rebuild",), ("conflicts", "--assert-clear")):
                subprocess.run([*p.PY, "knowledge/review.py", *args], cwd=checkout, env=env, check=True)
            with sqlite3.connect(checkout / "knowledge/RESEARCH.sqlite") as db:
                return {(task, claim): actor for task, claim, actor in db.execute(
                    "SELECT id, claim_id, assignee FROM _review_changes WHERE status='in_progress'")}
        finally:
            subprocess.run(["git", "-C", str(repo), "worktree", "remove", "--force", str(checkout)], check=True)


def open_claim(evs, d, active):
    """Only a currently active claim with its original author may be edited."""
    task, claim = d.split("/")[1:3]
    actor = active.get((task, claim))
    reservation = evs.get(f"knowledge/events/{actor}/{claim}.json", {})
    reserved = (actor in {"dot", "claude", "chatgpt"} and reservation.get("state") == "in_progress"
                and reservation.get("change_id") == task and reservation.get("actor") == actor)
    sealed = any(x.get("candidate_dir") == d for x in evs.values())
    return reserved, sealed


def classify(repo, base, target):
    """Structural check of BASE..TARGET; returns the summary dict or raises ValueError."""
    p.require(all(re.fullmatch(r"[0-9a-f]{40}", x) for x in (base, target)), "full SHA-1 commit IDs required")
    subprocess.run(["git", "-C", str(repo), "merge-base", "--is-ancestor", base, target], check=True)
    commits = gitc(repo, "rev-list", "--reverse", f"{base}..{target}").split()
    p.require(commits, "empty publication range")
    p.require(not gitc(repo, "ls-tree", base, "--", HOLD), "publication hold is active")
    n_events, cand_dirs = 0, set()
    claims = {}
    def active(parent):
        if parent not in claims:
            claims[parent] = active_claims_at(repo, parent)
        return claims[parent]
    for c in commits:
        files = added_files(repo, c)
        p.require(files, f"{c}: empty commit")
        evs = None
        for path, mode, status, parent in files:
            p.require(status in "AMD" and len(status) == 1, f"{c}: {path}: status {status} not allowed")
            p.require(status == "D" or mode == "100644", f"{c}: {path}: regular non-executable file required (mode {mode})")
            p.require(path != HOLD, "use the dedicated hold publication validator")
            if EVENT.fullmatch(path):
                p.require(status == "A", f"{c}: {path}: only additions allowed (status {status})")
                n_events += 1
                x = json.loads(gitc(repo, "show", f"{c}:{path}"))
                if x.get("candidate_dir"):
                    evs = evs if evs is not None else events_at(repo, parent)
                    d = x["candidate_dir"]
                    if any(y.get("candidate_dir") == d for y in evs.values()):
                        p.require(x.get("state") not in CAND_STATES,
                                  f"{path}: {d} is already sealed; author state would re-seal it")
                    else:
                        p.require(x.get("state") in CAND_STATES, f"{path}: names an unsealed candidate with state {x.get('state')!r}")
                        reserved, _ = open_claim(evs, d, active(parent))
                        p.require(reserved, f"{path}: {d} is not an open claim directory")
                        task, claim = d.split("/")[1:3]
                        p.require(x.get("actor") == active(parent)[(task, claim)], "candidate submission author differs from active assignee")
                continue
            m = CAND.fullmatch(path)
            p.require(m, f"{c}: {path}: not allowed in the event-only tier; use the full gate")
            d = m.group(1)
            evs = evs if evs is not None else events_at(repo, parent)
            p.require(not any(x.get("candidate_dir") == d for x in evs.values()), f"{c}: {d}: sealed candidates are immutable")
            reserved, sealed = open_claim(evs, d, active(parent))
            p.require(reserved, f"{c}: {d}: no in_progress reservation for this claim")
            cand_dirs.add(d)
    p.require(not gitc(repo, "ls-tree", target, "--", HOLD), "publication hold is active")
    return {"commits": commits, "events": n_events, "candidates": sorted(cand_dirs), "hold": False}


def check(base, target):
    require_env()
    p.require(v.git("rev-parse", "--is-shallow-repository") == "false", "full checkout required")
    p.require(not v.git("replace", "-l"), "Git replace refs are forbidden")
    for x in (base, target):
        p.require(v.git("rev-parse", x + "^{commit}") == x, f"{x} is not an exact commit")
    summary = classify(v.ROOT, base, target)
    tree = p.check_tree(target)
    env = {k: x for k, x in os.environ.items()
           if not k.startswith("PYTHON") or k in p.PY_ENV_OK - {"PYTHONOPTIMIZE"}}
    for args in (("knowledge/review.py", "rebuild"), ("knowledge/review.py", "conflicts", "--assert-clear")):
        print("CNNA_EVENT_STEP " + " ".join(args), flush=True)
        v.run(*p.PY, *args, env=env)
        p.require(p.check_tree(target) == tree, "validated tree changed")
    result = dict(summary, schema=1, base=base, target=target, tree=tree,
                  python=sys.version.split()[0], status="EVENT_ONLY_PASS")
    print("CNNA_EVENT_PUBLICATION " + json.dumps(result, sort_keys=True), flush=True)
    return result


def require_env():
    p.require(not sys.flags.optimize, "Python optimization is forbidden")
    injected = sorted(k for k in os.environ if k.startswith("PYTHON") and k not in p.PY_ENV_OK)
    p.require(sys.flags.ignore_environment or not injected,
              "PYTHON* environment variables are forbidden: " + ", ".join(injected))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("check")
    c.add_argument("--base", required=True)
    c.add_argument("--target", required=True)
    a = ap.parse_args()
    check(a.base, a.target)


if __name__ == "__main__":
    main()
