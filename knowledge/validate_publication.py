"""Run the complete catalogue CI check set locally on an exact committed tree.

Read-only with respect to the remote. A PASS is technical evidence, not approval
or a server-enforced branch rule. Use a clean, disposable, full checkout.
"""
import argparse
import json
import os
import re
import subprocess
import sys

import validate_review as v

TESTS = (
    "knowledge/test_validate_review.py",
    "knowledge/test_workflow.py",
    "knowledge/test_paper_scope.py",
    "knowledge/test_config_migrations.py",
    "knowledge/test_identity_scopes.py",
    "knowledge/test_validate_publication.py",
    "knowledge/test_validate_event_publication.py",
    "knowledge/test_publication_queue.py",
)

# A committed hold blocks every publication until a full-gate repair removes it.
HOLD = "knowledge/PUBLICATION_HOLD.json"


def require(condition, message):
    if not condition:
        raise ValueError(message)


# Harmless interpreter variables that may stay; every other PYTHON* variable
# (PYTHONPATH, PYTHONHOME, PYTHONSTARTUP, PYTHONPYCACHEPREFIX, ...) can load or
# redirect code and is refused for the gate and stripped for its children.
PY_ENV_OK = {"PYTHONUNBUFFERED", "PYTHONIOENCODING", "PYTHONUTF8",
             "PYTHONDONTWRITEBYTECODE", "PYTHONHASHSEED", "PYTHONOPTIMIZE"}

# Python children: ignore PYTHON* variables (PYTHONPATH, PYTHONSTARTUP,
# PYTHONOPTIMIZE, ...) and the user site directory; do not write bytecode.
PY = (sys.executable, "-E", "-s", "-B")


def check_tree(target):
    require(v.git("rev-parse", "HEAD") == target, "HEAD changed or is not the target")
    # assume-unchanged (lowercase tag) and skip-worktree ("S") entries hide
    # worktree edits from git status; refuse them instead of trusting status.
    flagged = [line for line in v.git("ls-files", "-v").splitlines()
               if line[:1].islower() or line[:1] == "S"]
    require(not flagged, "index has assume-unchanged/skip-worktree entries")
    require(not v.git("-c", "core.fsmonitor=false", "status", "--porcelain",
                      "--untracked-files=all"), "checkout is not clean")
    return v.git("rev-parse", "HEAD^{tree}")


def validate(base, target):
    require(not sys.flags.optimize, "Python optimization is forbidden")
    injected = sorted(k for k in os.environ if k.startswith("PYTHON") and k not in PY_ENV_OK)
    require(sys.flags.ignore_environment or not injected,
            "PYTHON* environment variables are forbidden: " + ", ".join(injected))
    require(all(re.fullmatch(r"[0-9a-f]{40}", x) for x in (base, target)), "full SHA-1 commit IDs required")
    require(v.git("rev-parse", "--is-shallow-repository") == "false", "full checkout required")
    require(not v.git("replace", "-l"), "Git replace refs are forbidden")
    require(v.git("rev-parse", base + "^{commit}") == base, "base is not the exact commit")
    require(v.git("rev-parse", target + "^{commit}") == target, "target is not the exact commit")
    v.run("git", "merge-base", "--is-ancestor", base, target)
    tree = check_tree(target)
    require(not v.git("ls-tree", target, "--", HOLD),
            "publication hold is active (" + HOLD + "); the repair commit must remove it")
    event_changes = v.git("diff", "--name-status", "--no-renames", base, target, "--", "knowledge/events")
    require(all(line.startswith("A\tknowledge/events/") for line in event_changes.splitlines()),
            "published review events are append-only")
    # Grandchildren started by the suites inherit env, not flags: strip PYTHON*.
    env = {k: x for k, x in os.environ.items()
           if not k.startswith("PYTHON") or k in PY_ENV_OK - {"PYTHONOPTIMIZE"}}
    v.run("git", "fsck", "--full", "--strict", env=env)
    steps = []
    for path in TESTS:
        print("CNNA_LOCAL_STEP " + path, flush=True)
        v.run(*PY, path, env=env)
        steps.append(path)
        require(check_tree(target) == tree, "validated tree changed")
    for args in (("knowledge/task_workflow.py", "check-legacy-provenance"),
                 ("knowledge/review.py", "rebuild"),
                 ("knowledge/review.py", "conflicts", "--assert-clear"),
                 ("build.py", "--verify-only"),
                 ("knowledge/chatgpt_queue.py",)):
        print("CNNA_LOCAL_STEP " + " ".join(args), flush=True)
        v.run(*PY, *args, env=env)
        steps.append(" ".join(args))
        require(check_tree(target) == tree, "validated tree changed")
    result = {"schema": 1, "base": base, "target": target, "tree": tree,
              "python": sys.version.split()[0], "python_child_flags": list(PY[1:]),
              "steps": steps,
              "status": "STATIC_PASS_ONLY"}
    print("CNNA_LOCAL_PUBLICATION " + json.dumps(result, sort_keys=True), flush=True)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", required=True)
    parser.add_argument("--target", required=True)
    args = parser.parse_args()
    validate(args.base, args.target)


if __name__ == "__main__":
    main()
