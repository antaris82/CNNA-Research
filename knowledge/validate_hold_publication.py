"""Independent emergency hold: validate a single addition without catalogue replay."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

HOLD = "knowledge/PUBLICATION_HOLD.json"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def identity(repo, commit):
    require(re.fullmatch(r"[0-9a-f]{40}", commit), "full commit ID required")
    require(git(repo, "rev-parse", commit + "^{commit}").decode().strip() == commit, "not exact commit")
    require(git(repo, "rev-parse", "--is-shallow-repository").strip() == b"false", "full checkout required")
    require(not git(repo, "replace", "-l").strip(), "replace refs forbidden")
    return git(repo, "rev-parse", commit + "^{tree}").decode().strip()


def validate_record(record, base, tree, log):
    keys = {"schema", "failed_commit", "tree", "failed_step", "log_sha256", "actor", "note", "exit_code"}
    require(type(record) is dict and set(record) == keys, "invalid hold schema fields")
    require(type(record["schema"]) is int and record["schema"] == 1, "invalid hold schema version")
    require(record["failed_commit"] == base and record["tree"] == tree, "hold must bind exact failed base and tree")
    require(record["actor"] == "claude", "only Claude may set the periodic hold")
    require(type(record["exit_code"]) is int and 0 < record["exit_code"] < 126, "genuine failed command required; interruption is not failure")
    for key in ("failed_step", "note"):
        require(isinstance(record[key], str) and record[key].strip(), "nonempty " + key + " required")
    require(bool(log) and record["log_sha256"] == hashlib.sha256(log).hexdigest(), "hold log digest mismatch")
    require(not any(line.startswith(b"CNNA_LOCAL_PUBLICATION ") for line in log.splitlines()), "successful gate marker in failure log")
    return record


def check(repo, base, target, log):
    require(not sys.flags.optimize, "Python optimization forbidden")
    tree = identity(repo, base)
    target_tree = identity(repo, target)
    require(git(repo, "rev-list", "--parents", "-n", "1", target).decode().split() == [target, base], "hold must be one direct child of failed base")
    require(not git(repo, "ls-tree", base, "--", HOLD), "hold already exists")
    raw = git(repo, "diff", "--raw", "-z", "--no-renames", "--no-abbrev", base, target).split(b"\0")
    require(len(raw) == 3 and raw[1] == HOLD.encode() and raw[2] == b"", "hold must be the sole changed path")
    meta = raw[0].split()
    require(len(meta) == 5 and meta[0] == b":000000" and meta[1] == b"100644" and meta[4] == b"A", "hold must add a regular non-executable file")
    def no_duplicate_keys(pairs):
        out = {}
        for k, value in pairs:
            require(k not in out, "duplicate hold key")
            out[k] = value
        return out
    record = json.loads(git(repo, "show", f"{target}:{HOLD}"), object_pairs_hook=no_duplicate_keys)
    validate_record(record, base, tree, log)
    result = {"schema": 1, "base": base, "target": target, "tree": target_tree,
              "log_sha256": record["log_sha256"], "status": "HOLD_PUBLICATION_PASS"}
    print("CNNA_HOLD_PUBLICATION " + json.dumps(result, sort_keys=True), flush=True)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[1])
    sub = parser.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("check")
    c.add_argument("--base", required=True)
    c.add_argument("--target", required=True)
    c.add_argument("--log", type=Path, required=True)
    h = sub.add_parser("hold")
    h.add_argument("--commit", required=True)
    h.add_argument("--step", required=True)
    h.add_argument("--log", type=Path, required=True)
    h.add_argument("--exit-code", type=int, required=True)
    h.add_argument("--note", required=True)
    args = parser.parse_args()
    log = args.log.read_bytes()
    if args.cmd == "check":
        check(args.repo, args.base, args.target, log)
    else:
        require(not sys.flags.optimize, "Python optimization forbidden")
        tree = identity(args.repo, args.commit)
        require(git(args.repo, "rev-parse", "HEAD").decode().strip() == args.commit, "HEAD must equal failed base")
        record = {"schema": 1, "failed_commit": args.commit, "tree": tree,
                  "failed_step": args.step, "log_sha256": hashlib.sha256(log).hexdigest(),
                  "actor": "claude", "note": args.note, "exit_code": args.exit_code}
        validate_record(record, args.commit, tree, log)
        with (args.repo / HOLD).open("x", encoding="utf-8") as f:
            json.dump(record, f, indent=2, sort_keys=True)
            f.write("\n")


if __name__ == "__main__":
    main()
