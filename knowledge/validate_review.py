"""Shared, fail-closed validation entry points; no remote publication."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import review
import scoped_reopen

ROOT = Path(__file__).resolve().parents[1]
REQUEST = "knowledge/validation_requests"
REQUEST_FILES = {f"{REQUEST}/request.json", f"{REQUEST}/request.py"}


def run(*args, **kwargs):
    return subprocess.run(args, cwd=ROOT, check=True, **kwargs)


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def check_review_args(*args):
    """Parse using the production CLI, without executing or emitting events."""
    return review.build_parser().parse_args(list(args))


def review_args(actor, phase, kind, target, revision, state, *, note, approval=None):
    args = ["review", actor, phase, kind, target, revision, state, "--note", note]
    if approval is not None:
        args += ["--approval", approval]
    check_review_args(*args)
    return args


def change_args(actor, target, state, *, note, resolution_revision=None,
                candidate=None, integration=None):
    args = ["change", actor, target, state, "--note", note]
    for flag, value in (("--resolution-revision", resolution_revision),
                        ("--candidate", candidate), ("--integration", integration)):
        if value is not None:
            args += [flag, value]
    check_review_args(*args)
    return args


def _review(*args):
    run(sys.executable, "knowledge/review.py", *args)


def run_review(*args):
    parsed = check_review_args(*args)
    # Mutating review/change commands already rebuild in production review.main.
    # All other state-dependent operations explicitly rebuild before use.
    if parsed.cmd not in {"rebuild", "review", "change", "open-change", "followup", "erratum"}:
        _review("rebuild")
    _review(*args)


def preflight():
    _review("rebuild")
    _review("conflicts", "--assert-clear")


def finalize():
    preflight()
    run(sys.executable, "build.py", "--verify-only")
    run(sys.executable, "knowledge/chatgpt_queue.py")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def validate_request(base):
    """Run one reviewed branch request on its exact base in a disposable CI checkout."""
    require(os.environ.get("GITHUB_ACTIONS") == "true", "request mode requires a disposable GitHub Actions checkout")
    require(re.fullmatch(r"[0-9a-f]{40}", base) is not None, "invalid base SHA")
    require(not git("status", "--porcelain"), "request checkout must be clean")
    manifest = json.loads((ROOT / REQUEST / "request.json").read_text(encoding="utf-8"))
    if manifest.get("schema") == 2:
        scoped_reopen.manifest(manifest)
        pinned = manifest["base_sha"]
        run("git", "merge-base", "--is-ancestor", pinned, base)
        run("git", "merge-base", "--is-ancestor", pinned, "HEAD")
        paths = set(git("diff", "--name-only", "-z", pinned, "HEAD").split("\0")) - {""}
        require(paths == {f"{REQUEST}/request.json"}, "typed request may change only request.json")
        run("git", "checkout", "--detach", pinned)
        scoped_reopen.run_typed(manifest, sys.modules[__name__])
        return
    require(manifest == {"schema": 1, "base_sha": base}, "request base differs from PR base; regenerate against current main")
    run("git", "merge-base", "--is-ancestor", base, "HEAD")
    paths = set(git("diff", "--name-only", "-z", base, "HEAD").split("\0")) - {""}
    require(paths == REQUEST_FILES, "validation-only PR may change exactly request.json and request.py")
    source = (ROOT / REQUEST / "request.py").read_bytes()
    compile(source, "request.py", "exec")
    with tempfile.TemporaryDirectory(prefix="cnna-validation-") as directory:
        script = Path(directory) / "request.py"
        script.write_bytes(source)
        run("git", "checkout", "--detach", base)
        require(git("rev-parse", "HEAD") == base, "checkout base mismatch")
        preflight()
        env = dict(os.environ, PYTHONPATH=str(ROOT / "knowledge"), PYTHONOPTIMIZE="0")
        run(sys.executable, "-B", str(script), env=env)
        finalize()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser("preflight")
    sub.add_parser("finalize")
    request = sub.add_parser("request")
    request.add_argument("--base", required=True)
    args = parser.parse_args()
    if args.command == "request":
        validate_request(args.base)
    elif args.command == "preflight":
        preflight()
    else:
        finalize()


if __name__ == "__main__":
    main()
