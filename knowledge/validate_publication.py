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
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_tree(target):
    require(v.git("rev-parse", "HEAD") == target, "HEAD changed or is not the target")
    require(not v.git("status", "--porcelain", "--untracked-files=all"), "checkout is not clean")
    return v.git("rev-parse", "HEAD^{tree}")


def validate(base, target):
    require(not sys.flags.optimize, "Python optimization is forbidden")
    require(all(re.fullmatch(r"[0-9a-f]{40}", x) for x in (base, target)), "full SHA-1 commit IDs required")
    require(v.git("rev-parse", "--is-shallow-repository") == "false", "full checkout required")
    require(not v.git("replace", "-l"), "Git replace refs are forbidden")
    require(v.git("rev-parse", base + "^{commit}") == base, "base is not the exact commit")
    require(v.git("rev-parse", target + "^{commit}") == target, "target is not the exact commit")
    v.run("git", "merge-base", "--is-ancestor", base, target)
    tree = check_tree(target)
    env = dict(os.environ, PYTHONOPTIMIZE="0")
    v.run("git", "fsck", "--full", "--strict", env=env)
    steps = []
    for path in TESTS:
        print("CNNA_LOCAL_STEP " + path, flush=True)
        v.run(sys.executable, path, env=env)
        steps.append(path)
        require(check_tree(target) == tree, "validated tree changed")
    for args in (("knowledge/review.py", "rebuild"),
                 ("knowledge/review.py", "conflicts", "--assert-clear"),
                 ("build.py", "--verify-only"),
                 ("knowledge/chatgpt_queue.py",)):
        print("CNNA_LOCAL_STEP " + " ".join(args), flush=True)
        v.run(sys.executable, *args, env=env)
        steps.append(" ".join(args))
        require(check_tree(target) == tree, "validated tree changed")
    result = {"schema": 1, "base": base, "target": target, "tree": tree,
              "python": sys.version.split()[0], "steps": steps,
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
