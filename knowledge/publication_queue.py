"""Draft CNNA publication train; no mathematical decisions or event generation.

Only an activated policy on the remote canonical main enables coordinator writes.
Inbox requests are immutable envelope commits, never merged into main.
All transitions use exact remote-ref leases; final publication also uses --atomic.
"""
import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sqlite3
import tomllib
import sys
import tempfile
import uuid

MAIN = "refs/heads/main"
CONTROL = "refs/heads/publication/control"
INBOX = "refs/heads/publication/inbox/"
APPROVALS = "refs/heads/publication/scope-approval/"
SCOPE = "knowledge/paper_scope.json"
SCOPE_APPROVAL = ".cnna-scope-approval.json"
SCOPE_REPORT = ".cnna-scope-review.txt"
MIRROR = "refs/cnna-publication/mirror/"
POLICY = "knowledge/publication_queue_policy.json"
HOLD = "knowledge/PUBLICATION_HOLD.json"
REQUEST = ".cnna-publication-request.json"
STATE = "state.json"
ACTORS = {"chatgpt", "claude", "dot"}
KINDS = {"events", "full_intent", "full"}
MODES = {"events", "full"}
SHA = re.compile(r"[0-9a-f]{40}")
UID = re.compile(r"[0-9a-f]{32}")
EVENT = re.compile(r"knowledge/events/(chatgpt|claude|dot)/([0-9a-f]{32})\.json")
CATALOGUE = re.compile(r"knowledge/catalogue_events/(chatgpt|claude|dot)/([0-9a-f]{32})\.json")
CLAIM = re.compile(r"candidates/((?:CL-[0-9]+[a-z]?|CR-[a-z]+-[0-9a-f]{32}))/([0-9a-f]{32})/.+")
REF = re.compile(re.escape(INBOX) + r"(chatgpt|claude|dot)/([0-9a-f]{32})")
APPROVAL_REF = re.compile(re.escape(APPROVALS) + r"(chatgpt|claude|dot)/([0-9a-f]{32})")
POLICY_DRAFT = {"schema": 1, "status": "draft"}
POLICY_ACTIVE = {"schema": 1, "status": "active"}


class QueueError(RuntimeError):
    pass


def require(ok, message):
    if not ok:
        raise QueueError(message)


def encode(x):
    return (json.dumps(x, sort_keys=True, indent=2, ensure_ascii=False) + "\n").encode()


def utc():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def read_json(data, description):
    try:
        # Refuse duplicate keys instead of interpreting whichever entry came last.
        def unique(items):
            result = {}
            for k, v in items:
                require(k not in result, f"duplicate JSON key {k} in {description}")
                result[k] = v
            return result
        return json.loads(data, object_pairs_hook=unique)
    except (ValueError, UnicodeError) as e:
        raise QueueError(f"invalid JSON in {description}: {e}") from e


class Git:
    def __init__(self, path, remote="origin"):
        self.path = Path(path).resolve()
        require(bool(remote) and not remote.startswith("-"), "invalid configured remote")
        self.remote = remote
        self.env = {k: v for k, v in os.environ.items()
                    if not k.startswith(("GIT_", "PYTHON"))}
        # Inherit normal authentication configuration, but not injected Git object/index/config paths.
        require(self.text("rev-parse", "--is-shallow-repository") == "false",
                "full Git history required")
        require(not self.text("replace", "-l"), "replace refs forbidden")

    def run(self, *args, data=None, check=True, env=None, cwd=None):
        p = subprocess.run(["git", "-C", str(cwd or self.path), *args],
                           input=data, capture_output=True, env=env or self.env)
        if check and p.returncode:
            raise QueueError(f"git {args[0]} failed ({p.returncode}): "
                             + p.stderr.decode(errors="replace").strip())
        return p

    def text(self, *args, **kw):
        return self.run(*args, **kw).stdout.decode().strip()

    def exact(self, commit):
        require(isinstance(commit, str) and SHA.fullmatch(commit), "full commit SHA required")
        require(self.text("rev-parse", commit + "^{commit}") == commit, "not an exact commit")
        return commit

    def tree(self, commit):
        return self.text("rev-parse", self.exact(commit) + "^{tree}")

    def parents(self, commit):
        return self.text("rev-list", "--parents", "-n", "1", self.exact(commit)).split()[1:]

    def ancestor(self, a, b):
        self.exact(a); self.exact(b)
        return self.run("merge-base", "--is-ancestor", a, b, check=False).returncode == 0

    def file(self, commit, path):
        return self.run("show", f"{self.exact(commit)}:{path}").stdout

    def has(self, commit, path):
        return bool(self.text("ls-tree", self.exact(commit), "--", path))

    def changes(self, base, target):
        raw = self.run("diff", "--raw", "-z", "--no-renames", "--no-abbrev", base, target).stdout
        xs = raw.split(b"\0")
        require(xs[-1] == b"" and (len(xs) - 1) % 2 == 0, "malformed git diff")
        result = []
        for i in range(0, len(xs) - 1, 2):
            meta, path = xs[i].decode(), xs[i+1].decode()
            oldmode, newmode, _, _, status = meta.lstrip(":").split()
            result.append((path, oldmode, newmode, status))
        return result

    def commit_files(self, parent, files, message, evidence=()):
        # Temporary index: no change to the caller's checkout or index.
        with tempfile.TemporaryDirectory(prefix="cnna-queue-index-") as tmp:
            env = dict(self.env, GIT_INDEX_FILE=str(Path(tmp) / "index"))
            self.run("read-tree", parent or "--empty", env=env)
            for path, data in files.items():
                blob = self.text("hash-object", "-w", "--stdin", data=data)
                self.run("update-index", "--add", "--cacheinfo",
                         f"100644,{blob},{path}", env=env)
            tree = self.text("write-tree", env=env)
            args = ["commit-tree", tree] + (["-p", parent] if parent else [])
            for oid in dict.fromkeys(evidence):
                self.exact(oid)
                if oid != parent:
                    args += ["-p", oid]
            return self.text(*args, data=(message + "\n").encode())

    def remote_refs(self):
        raw = self.text("ls-remote", "--refs", self.remote, MAIN, CONTROL, INBOX + "*", APPROVALS + "*")
        out = {}
        for line in raw.splitlines():
            oid, ref = line.split("\t")
            require(SHA.fullmatch(oid) and (ref in {MAIN, CONTROL} or REF.fullmatch(ref) or APPROVAL_REF.fullmatch(ref)),
                    f"unexpected publication ref {ref}")
            require(ref not in out, "duplicate remote ref")
            out[ref] = oid
        require(MAIN in out, "remote main is missing")
        return out

    def snapshot(self):
        # Fetch all evidence branches/tags into a separate namespace, never reset main.
        # Do not prune archived evidence refs. Only current ls-remote refs enter the queue.
        before = self.remote_refs()
        self.run("fetch", "--no-tags", self.remote,
                 "+refs/heads/*:" + MIRROR + "heads/*",
                 "+refs/tags/*:" + MIRROR + "tags/*")
        after = self.remote_refs()
        require(all(before.get(r) == after.get(r) for r in (MAIN, CONTROL)),
                "canonical refs advanced during snapshot; fetch again")
        # A newly arriving immutable inbox ref is next-pass work, not a reason to
        # invalidate the current snapshot (or a lengthy already sealed gate).
        refs = {}
        for ref, oid in before.items():
            require(after.get(ref) == oid, f"existing ref changed during snapshot ({ref})")
            local = MIRROR + ref.removeprefix("refs/")
            require(self.text("rev-parse", local) == oid,
                    f"fetched object does not match observed ref ({ref})")
            refs[ref] = oid
        return refs

    def cas(self, ref, expected, target):
        self.exact(target)
        require(not expected or self.ancestor(expected, target), f"non-fast-forward {ref}")
        p = self.run("push", f"--force-with-lease={ref}:{expected or ''}",
                     self.remote, f"{target}:{ref}", check=False)
        after = self.remote_refs().get(ref)
        require(after == target, f"ref update not confirmed for {ref}; inspect remote before retry "
                f"(push exit {p.returncode})")
        # A nonzero push can mean the server applied the update before the connection failed.
        return after

    def atomic_publish(self, old_control, new_control, base, target):
        require(self.ancestor(base, target) and base != target, "publication must advance main")
        require(self.ancestor(old_control, new_control), "control must advance")
        require(self.remote_refs().get(MAIN) == base, "atomic publication not confirmed: main already moved before push")
        p = self.run("push", "--porcelain", "--atomic", f"--force-with-lease={MAIN}:{base}",
                     f"--force-with-lease={CONTROL}:{old_control}", self.remote,
                     f"{target}:{MAIN}", f"{new_control}:{CONTROL}", check=False)
        try:
            after = self.remote_refs()
            exact = after[MAIN] == target and after.get(CONTROL) == new_control
        except (QueueError, OSError):
            exact = False
        if not exact:
            # A later publication/window may already have advanced the refs.
            # Only read/fetch evidence, never resend this push.
            try:
                recovered = reconcile_publication(self, target, new_control)
                after = recovered["refs"]
            except (QueueError, OSError, ValueError, KeyError, TypeError) as e:
                raise QueueError(f"atomic publication not confirmed (push exit {p.returncode}); "
                                 f"inspect with reconcile --target {target} --receipt {new_control}; "
                                 f"never retry a stale gate: {e}") from e
        # Git may omit an already-up-to-date ref from the transaction. Readback
        # proves postconditions, not unconditional two-ref advancement.
        reports = [line for line in p.stdout.decode(errors="replace").splitlines()
                   if ":" + MAIN + "\t" in line]
        main_noop = reports[0].startswith("=\t") if len(reports) == 1 and p.returncode == 0 else None
        return {"refs": after, "push_exit": p.returncode, "main_noop": main_noop,
                "guarantee": "exact_postconditions_only" if exact else "receipt_history_and_main_ancestry"}


def valid_request(x, ref, envelope, g):
    keys = {"schema", "actor", "ticket", "kind", "created_utc", "base", "target",
            "slot", "supersedes", "note", "scope_approval", "scope_authors"}
    require(isinstance(x, dict) and set(x) == keys and type(x["schema"]) is int and
            x["schema"] == 1, "invalid request schema")
    require(x["actor"] in ACTORS and x["kind"] in KINDS and UID.fullmatch(x["ticket"]),
            "invalid request identity")
    require(ref == INBOX + x["actor"] + "/" + x["ticket"], "request ref does not bind actor/ticket")
    require(isinstance(x["note"], str) and bool(x["note"].strip()), "request note required")
    try:
        stamp = dt.datetime.fromisoformat(x["created_utc"])
        require(stamp.tzinfo is not None, "UTC timestamp required")
    except (ValueError, TypeError) as e:
        raise QueueError("bad request timestamp") from e
    for field in ("slot", "supersedes"):
        require(x[field] is None or isinstance(x[field], str) and UID.fullmatch(x[field]),
                f"bad {field}")
    require(x["kind"] == "full" or x["slot"] is None,
            "only a full proposal can name a slot")
    authors = x["scope_authors"]
    require(isinstance(authors, list) and all(isinstance(z, str) and z in ACTORS for z in authors)
            and authors == sorted(set(authors)), "invalid scope author declaration")
    require((x["scope_approval"] is not None and x["actor"] in authors) or
            (x["scope_approval"] is None and not authors),
            "scope approval requires submitter-declared scope authors (and only scope approvals)")
    g.exact(x["base"]); g.exact(x["target"])
    require(g.parents(envelope) == [x["target"]], "request envelope parent is not its target")
    require(g.changes(x["target"], envelope) == [(REQUEST, "000000", "100644", "A")],
            "request envelope must add exactly its metadata file")
    if x["kind"] == "full_intent":
        require(x["base"] == x["target"] and x["scope_approval"] is None, "intent must not contain a proposal or approval")
    else:
        require(x["base"] != x["target"] and g.ancestor(x["base"], x["target"]),
                "proposal must advance exact base")
        scope_changed = check_proposal(g, x)
        a = x["scope_approval"]
        require((a is not None) == scope_changed, "paper_scope changes require exact independent scope approval (and only those changes)")
        if a is not None:
            require(isinstance(a, dict) and set(a) == {"ref", "envelope"} and
                    isinstance(a["ref"], str) and APPROVAL_REF.fullmatch(a["ref"]), "invalid scope approval reference")
            g.exact(a["envelope"])
    return x


# Normal full batches transport data and proof sources, not executable gate
# infrastructure or policy. Default deny unknown paths (including Python import
# shadows, symlinks, git config and new executable extensions).
SOURCE_ROOTS = {"Foundation", "GlobalOmega", "Interdisciplinary", "Interfaces",
                "LocalStars", "Pending", "Research", "Verification",
                "CONTINUUM_RESEARCH", "PHASE_II", "PHASE_III"}
DATA_ROOTS = ("knowledge/catalogue_events/", "knowledge/config_migrations/",
              "knowledge/integrations/", "knowledge/reports/", "knowledge/ci_evidence/")
DATA_SUFFIXES = {".json", ".txt", ".md", ".tsv", ".csv", ".log", ".patch", ".lean"}
NAME = r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
IMPORT_LINE = re.compile(r"import (" + NAME + r")\n")
MODULE_LINE = re.compile(r"  `(" + NAME + r")(,?)\n")
EXPORT_HEADER = "def exportProjectModules : Array Name := #[\n"


def ordered_subset(old, new):
    it = iter(new)
    return all(any(x == y for y in it) for x in old)


def export_parts(data):
    """Parse only the canonical top-level import block and literal module array.

    The remaining program is opaque and must remain byte-identical.
    """
    lines = data.decode("utf-8").splitlines(keepends=True)
    pos = 0
    imports = []
    while pos < len(lines) and IMPORT_LINE.fullmatch(lines[pos]):
        imports.append(IMPORT_LINE.fullmatch(lines[pos]).group(1))
        pos += 1
    require(imports and len(imports) == len(set(imports)),
            "MAINTENANCE_REQUIRED: noncanonical export imports")
    require(lines.count(EXPORT_HEADER) == 1, "MAINTENANCE_REQUIRED: export module array header")
    start = lines.index(EXPORT_HEADER)
    require(start >= pos and "]\n" in lines[start+1:], "MAINTENANCE_REQUIRED: export module array boundary")
    end = lines.index("]\n", start+1)
    entries, layout, commas = [], [], []
    for line in lines[start+1:end]:
        if line == "\n":
            layout.append(("blank", line))
            continue
        m = MODULE_LINE.fullmatch(line)
        require(m is not None, "MAINTENANCE_REQUIRED: export module array is not literal names")
        name, comma = m.groups()
        entries.append(name)
        layout.append(("name", name))
        commas.append(comma == ",")
    require(entries and len(entries) == len(set(entries)) and all(commas[:-1]),
            "MAINTENANCE_REQUIRED: duplicated or malformed export module list")
    return imports, tuple(lines[pos:start+1]), entries, layout, commas, tuple(lines[end:])


def additive_export(old, new):
    ai, am, ae, al, ac, az = export_parts(old)
    bi, bm, be, bl, bc, bz = export_parts(new)
    require(am == bm and az == bz and ordered_subset(ai, bi) and ordered_subset(ae, be),
            "MAINTENANCE_REQUIRED: export program changed or existing entries removed/reordered")
    # Keep blank lines and every original name in place relative to old entries.
    # Only new names, new imports and the required former-last comma may differ.
    old_names = set(ae)
    require([z for z in bl if z[0] == "blank" or z[1] in old_names] == al,
            "MAINTENANCE_REQUIRED: export module array layout changed")
    new_commas = dict(zip(be, bc))
    for k, was_comma in zip(ae, ac):
        require(new_commas[k] == was_comma or not was_comma and new_commas[k] and be[-1] != k,
                "MAINTENANCE_REQUIRED: existing export comma changed unexpectedly")
    require(set(bi) - set(ai) <= set(be),
            "MAINTENANCE_REQUIRED: new imports missing from canonical module list")


def normal_full_path(g, parent, commit, path, oldmode, newmode, status):
    require(status in {"A", "M"} and newmode == "100644" and oldmode in {"000000", "100644"},
            "normal full lane accepts only regular added/modified data files")
    if EVENT.fullmatch(path):
        return
    if path == SCOPE:
        require(status == "M", "governed scope must modify existing data")
        return
    if path == "lakefile.toml":
        # Permit only additive glob declarations in existing libraries, and
        # only additive default targets. No new dependencies, flags or hooks.
        def parsed(c):
            return tomllib.loads(g.file(c, path).decode())
        a, b = parsed(parent), parsed(commit)
        def take(d):
            return d.pop("lean_lib", []), d.pop("defaultTargets", [])
        al, at = take(a); bl, bt = take(b)
        require(a == b and len(al) == len(bl) and
                isinstance(at, list) and isinstance(bt, list) and
                ordered_subset(at, bt), "MAINTENANCE_REQUIRED: lakefile configuration changed")
        for old, new in zip(al, bl):
            og, ng = old.pop("globs", []), new.pop("globs", [])
            require(old == new and isinstance(og, list) and isinstance(ng, list) and
                    ordered_subset(og, ng) and all(isinstance(z, str) for z in ng),
                    "MAINTENANCE_REQUIRED: only appended library globs allowed")
        return
    if path == "tools/export/ExportDeps_All.lean":
        additive_export(g.file(parent, path), g.file(commit, path))
        return
    ext = Path(path).suffix
    # Inert data names; no .py, .sh, .so, executable modes or policy files.
    allowed = (path.split("/", 1)[0] in SOURCE_ROOTS and ext in {".lean", ".md", ".txt", ".tsv", ".json"}) or (
        path.startswith(DATA_ROOTS) and ext in DATA_SUFFIXES)
    require(allowed, "MAINTENANCE_REQUIRED: protected or unknown path " + path)
    if re.fullmatch(r"knowledge/integrations/[0-9a-f]{32}\.json", path):
        require(status == "A", "published integration receipts are immutable")


def check_proposal(g, x):
    """Additional queue-side author/path and linear-chain checks, NOT a production gate."""
    base, target, actor = x["base"], x["target"], x["actor"]
    commits = g.text("rev-list", "--reverse", f"{base}..{target}").splitlines()
    parent = base
    scope_changed = False
    for c in commits:
        require(g.parents(c) == [parent], "proposal must be a linear sequence of direct children")
        changes = g.changes(parent, c)
        require(changes, "empty proposal commit")
        for path, oldmode, newmode, status in changes:
            require(path not in {REQUEST, HOLD, SCOPE_APPROVAL, SCOPE_REPORT}, "envelope/hold cannot enter normal train")
            if path == SCOPE:
                scope_changed = True
            m = EVENT.fullmatch(path)
            if path.startswith("knowledge/events/"):
                require(m and m[1] == actor and status == "A" and newmode == "100644",
                        "proposal cannot modify other actor's or published events")
                data = read_json(g.file(c, path), path)
                require(data.get("actor") == actor and data.get("id") == m[2], "event actor/id mismatch")
            mcat = CATALOGUE.fullmatch(path)
            if path.startswith("knowledge/catalogue_events/"):
                require(mcat and mcat[1] == actor and status == "A" and newmode == "100644",
                        "proposal cannot publish another actor's catalogue delta")
                data = read_json(g.file(c, path), path)
                require(data.get("actor") == actor and data.get("id") == mcat[2],
                        "catalogue delta actor/id mismatch")
            if path.startswith("candidates/") and x["kind"] == "full":
                raise QueueError("full requests may not edit candidate directories; submit via reduced tier")
            if x["kind"] == "full":
                normal_full_path(g, parent, c, path, oldmode, newmode, status)
            if x["kind"] == "events":
                claim = CLAIM.fullmatch(path)
                require(m or claim, "non-reduced path in events request")
                if claim:
                    require(status in {"A", "M", "D"} and
                            (newmode == "100644" or status == "D" and oldmode == "100644"),
                            "invalid candidate mode or change")
                    require(not g.has(parent, f"candidates/{claim[1]}/{claim[2]}/MANIFEST.json"),
                            "sealed candidate manifest already exists")
                    # The actual active/immutable claim is additionally checked by production replay.
                    reservation = f"knowledge/events/{actor}/{claim[2]}.json"
                    require(g.has(parent, reservation), "candidate not reserved by request actor")
                    e = read_json(g.file(parent, reservation), reservation)
                    require(e.get("actor") == actor and e.get("state") == "in_progress" and
                            e.get("change_id") == claim[1] and e.get("id") == claim[2],
                            "candidate reservation does not match request actor/task")
        parent = c
    require(parent == target, "proposal target mismatch")
    return scope_changed


def scope_approval_binding(g, refs, x):
    """Check separately submitted, revision-bound scope-review evidence.

    The shared credential cannot authenticate which AI prepared the artifact.
    Coordinator/owner must inspect authorship and actual independent findings.
    """
    binding = x["scope_approval"]
    if binding is None:
        return None
    ref, env = binding["ref"], binding["envelope"]
    require(refs.get(ref) == env, "scope approval ref missing or changed")
    m = APPROVAL_REF.fullmatch(ref)
    require(m is not None and g.parents(env) == [x["target"]] and
            g.changes(x["target"], env) == sorted([
                (SCOPE_APPROVAL, "000000", "100644", "A"),
                (SCOPE_REPORT, "000000", "100644", "A")]),
            "scope approval envelope not bound to exact target")
    a = read_json(g.file(env, SCOPE_APPROVAL), ref)
    fields = {"schema", "actor", "ticket", "author", "authors", "base", "target",
              "tree", "decision", "scope_sha256", "report_sha256"}
    require(isinstance(a, dict) and set(a) == fields and a["schema"] == 1 and
            (a["actor"], a["ticket"]) == (m[1], m[2]) and a["decision"] == "approved",
            "invalid scope approval identity or decision")
    authors = a["authors"]
    require(isinstance(authors, list) and all(isinstance(z, str) and z in ACTORS for z in authors) and
            authors == sorted(set(authors)) and a["author"] == x["actor"] in authors and
            a["actor"] not in authors, "scope approval reviewer must be independent of all contributors")
    require(authors == x["scope_authors"], "scope approval authors differ from submitter declaration")
    require((a["base"], a["target"], a["tree"]) == (x["base"], x["target"], g.tree(x["target"])) and
            a["scope_sha256"] == sha256(g.file(x["target"], SCOPE)),
            "scope approval does not bind exact base/target/tree/scope")
    report = g.file(env, SCOPE_REPORT)
    require(report.strip() and a["report_sha256"] == sha256(report),
            "scope approval report missing or digest mismatch")
    return {"ref": ref, "envelope": env, **a}


def approve_scope(g, reviewer, author, base, target, report, coauthors=(), push=False):
    """Independent reviewer creates evidence, never publishes the proposal."""
    require(author in ACTORS and reviewer in ACTORS, "invalid scope actors")
    authors = sorted(set([author, *coauthors]))
    require(set(authors) <= ACTORS and reviewer not in authors,
            "scope approval reviewer must be independent of all contributors")
    g.exact(base); g.exact(target)
    require(base != target and g.ancestor(base, target), "scope review must match advancing proposal")
    require(check_proposal(g, {"kind":"full", "actor":author, "base":base, "target":target}),
            "proposal does not modify governed scope")
    require(isinstance(report, bytes) and report.strip(), "independent scope review report required")
    ticket = uuid.uuid4().hex
    ref = APPROVALS + reviewer + "/" + ticket
    a = {"schema":1,"actor":reviewer,"ticket":ticket,"author":author,"authors":authors,
         "base":base,"target":target,"tree":g.tree(target),"decision":"approved",
         "scope_sha256":sha256(g.file(target,SCOPE)),"report_sha256":sha256(report)}
    env = g.commit_files(target, {SCOPE_APPROVAL:encode(a),SCOPE_REPORT:report},
                         "CNNA independent scope approval " + ticket)
    scope_approval_binding(g, {ref:env}, {"actor":author,"base":base,"target":target,
                                           "scope_authors":authors,
                                           "scope_approval":{"ref":ref,"envelope":env}})
    if push:
        g.cas(ref,None,env)
    return {"ref":ref,"envelope":env,"approval":a,"published_to_inbox":push}


def make_request(g, actor, kind, base, target, note, slot=None, supersedes=None, push=False,
                 scope_approval=None, scope_authors=None):
    g.exact(base); g.exact(target)
    require(not g.has(target, REQUEST), "reserved envelope filename already present")
    x = {"schema": 1,"actor": actor,"ticket": uuid.uuid4().hex,"kind": kind,
         "created_utc": utc(),"base": base,"target": target,"slot": slot,
         "supersedes": supersedes,"note": note,"scope_approval":scope_approval,
         "scope_authors":[] if scope_authors is None else scope_authors}
    ref = INBOX + actor + "/" + x["ticket"]
    env = g.commit_files(target, {REQUEST: encode(x)}, "CNNA queue request " + x["ticket"])
    approval_refs = g.snapshot() if scope_approval is not None else {}
    valid_request(x, ref, env, g)
    if scope_approval is not None:
        scope_approval_binding(g, approval_refs, x)
    if push:
        g.cas(ref, None, env)
    return {"ref": ref, "envelope": env, "request": x, "published_to_inbox": push}


def get_request(g, refs, ref):
    require(REF.fullmatch(ref) and ref in refs, "request is not an immutable published inbox ref")
    env = refs[ref]
    x = read_json(g.file(env, REQUEST), ref)
    valid_request(x, ref, env, g)
    scope_approval_binding(g, refs, x)
    return x, env


def empty_state():
    return {"schema": 1, "generation": 0, "phase": "idle", "batch": None, "history": [], "retired": [], "pause": None, "maintenance": []}


def state_at(g, refs):
    if CONTROL not in refs:
        return empty_state()
    x = read_json(g.file(refs[CONTROL], STATE), CONTROL)
    require(isinstance(x, dict) and set(x) == set(empty_state()) and x["schema"] == 1 and
            type(x["generation"]) is int and x["generation"] > 0 and
            x["phase"] in {"idle", "collecting", "sealed", "paused"} and isinstance(x["history"], list) and isinstance(x["retired"], list),
            "invalid control state")
    require((x["phase"] in {"idle", "paused"}) == (x["batch"] is None) and
            (x["phase"] == "paused") == (x["pause"] is not None) and isinstance(x["maintenance"], list),
            "invalid active batch state")
    if x["batch"] is not None:
        b = x["batch"]
        require(set(b) == {"id","mode","base","tip","intent","items","created_utc"} and
                UID.fullmatch(b["id"]) and b["mode"] in MODES and isinstance(b["items"], list),
                "invalid active batch")
        g.exact(b["base"]); g.exact(b["tip"])
        require(g.ancestor(b["base"], b["tip"]), "invalid train ancestry")
        require((b["mode"] == "full") == (b["intent"] is not None), "bad full slot")
        tip = b["base"]
        for item in b["items"]:
            require(set(item) == {"ref", "envelope", "actor", "kind", "base", "target", "parent", "composed"} and
                    item["parent"] == tip and item["actor"] in ACTORS, "broken train item")
            g.exact(item["envelope"]); g.exact(item["target"]); g.exact(item["composed"])
            require(g.ancestor(tip, item["composed"]), "composed item ancestry mismatch")
            tip = item["composed"]
        require(tip == b["tip"], "train tip differs from items")
    return x


def activate_check(g, refs):
    require(g.has(refs[MAIN], POLICY), "publication queue has not been activated on canonical main")
    p = read_json(g.file(refs[MAIN], POLICY), POLICY)
    require(p == POLICY_ACTIVE and type(p["schema"]) is int,
            "publication queue is draft/inactive; no coordinator transition")
    require(not g.has(refs[MAIN], HOLD), "genuine publication hold; use separate hold/repair procedure")
    require(g.has(refs[MAIN], "knowledge/publication_queue.py") and
            g.file(refs[MAIN], "knowledge/publication_queue.py") == Path(__file__).read_bytes(),
            "coordinator script differs from active canonical version")


def advance(g, refs, s, message, extra=None, push=True, evidence=()):
    s["generation"] += 1
    files = {STATE: encode(s), **(extra or {})}
    target = g.commit_files(refs.get(CONTROL), files, "CNNA queue: " + message, evidence=evidence)
    if push:
        g.cas(CONTROL, refs.get(CONTROL), target)
    return target


def used_refs(s):
    out = {z["ref"] for z in s["retired"]}
    for previous in s["history"]:
        if previous.get("outcome") == "published":
            out.update(z["ref"] for z in previous["batch"]["items"])
        # An explicitly aborted full grant is retired; the author must request a
        # fresh intent rather than the collector immediately recreating the slot.
        if previous["batch"]["intent"] and previous.get("outcome") in {"published", "aborted"}:
            out.add(previous["batch"]["intent"]["ref"])
    if s["batch"]:
        out.update(z["ref"] for z in s["batch"]["items"])
        if s["batch"]["intent"]:
            out.add(s["batch"]["intent"]["ref"])
    return out


def published_refs(s):
    out = set()
    for entry in s["history"]:
        if entry.get("outcome") == "published":
            out.update(z["ref"] for z in entry["batch"]["items"])
            if entry["batch"]["intent"]:
                out.add(entry["batch"]["intent"]["ref"])
    return out


def replacement_chain(g, refs, s, ref, x):
    """Validate each immediate successor edge, including durable retired links.

    An aborted grant remains non-runnable, but the author may explicitly replace
    it. Published predecessors or active staged work cannot be superseded.
    """
    seen, chain = {ref}, []
    current = ref
    retired = {z["ref"]: z for z in s["retired"]}
    active = set()
    if s["batch"]:
        active.update(z["ref"] for z in s["batch"]["items"])
        if s["batch"]["intent"]:
            active.add(s["batch"]["intent"]["ref"])
    published = published_refs(s)
    while x["supersedes"]:
        old = INBOX + x["actor"] + "/" + x["supersedes"]
        require(old not in seen, "replacement cycle")
        require(old not in active and old not in published,
                "replacement predecessor already staged or published")
        if old in retired:
            record = retired[old]
            require(record["successor"] == current,
                    "replacement predecessor already consumed by another request")
            # A retired envelope remains reachable through control evidence.
            require(old not in refs or refs[old] == record["envelope"],
                    "retired request envelope changed")
            source_refs = {**refs, old: record["envelope"]}
            archived = read_json(g.file(record["envelope"], REQUEST), old)
            approval = archived.get("scope_approval")
            if approval and approval["ref"] not in source_refs:
                # Only this permanently retired predecessor may use its archived
                # evidence; a new/runnable request must have a live approval ref.
                source_refs[approval["ref"]] = approval["envelope"]
            y, env = get_request(g, source_refs, old)
        else:
            y, env = get_request(g, refs, old)
            chain.append({"ref": old, "envelope": env, "successor": current})
        require(y["kind"] == x["kind"], "replacement must preserve request kind")
        seen.add(old)
        current, x = old, y
    return chain


def reject_pending_replacement(g, refs, s, ref):
    for other in refs:
        if not other.startswith(INBOX) or other == ref or other in used_refs(s):
            continue
        try:
            y, _ = get_request(g, refs, other)
            chain = replacement_chain(g, refs, s, other, y)
        except (QueueError, KeyError, TypeError, ValueError):
            continue
        require(not any(z["ref"] == ref for z in chain),
                "request has an unconsumed replacement; admit successor instead")


def retire_replaced(g, refs, s, ref, x):
    reject_pending_replacement(g, refs, s, ref)
    chain = replacement_chain(g, refs, s, ref, x)
    s["retired"].extend(chain)
    retained = [z["envelope"] for z in chain]
    for z in chain:
        predecessor = read_json(g.file(z["envelope"], REQUEST), z["ref"])
        if predecessor["scope_approval"]:
            retained.append(predecessor["scope_approval"]["envelope"])
    return retained


def exact_event(g, commit, ident):
    require(isinstance(ident, str) and UID.fullmatch(ident),
            "NEEDS_REFRESH: invalid event reference")
    paths = [f"knowledge/events/{actor}/{ident}.json" for actor in sorted(ACTORS)]
    paths = [p for p in paths if g.has(commit, p)]
    require(len(paths) == 1, "NEEDS_REFRESH: referenced event missing or ambiguous")
    path = paths[0]
    data = read_json(g.file(commit, path), path)
    require(isinstance(data, dict) and data.get("id") == ident and data.get("actor") == EVENT.fullmatch(path)[1],
            "NEEDS_REFRESH: referenced event identity mismatch")
    return path, data


def sealed_manifest(g, commit, directory, task, claim, digest):
    path = directory + "/MANIFEST.json"
    require(g.has(commit, path), "NEEDS_REFRESH: missing sealed manifest")
    raw = g.file(commit, path)
    require(isinstance(digest, str) and re.fullmatch(r"[0-9a-f]{64}", digest)
            and sha256(raw) == digest, "NEEDS_REFRESH: candidate digest mismatch")
    m = read_json(raw, path)
    require(isinstance(m, dict) and m.get("schema") == 1 and m.get("change_id") == task and m.get("claim_id") == claim,
            "NEEDS_REFRESH: manifest does not bind candidate task/claim")
    return m


def bound_claim_source(g, event, tip):
    source, baseline = event.get("base_commit"), event.get("claim_baseline")
    require(event.get("task_protocol") == 2 and isinstance(source, str) and SHA.fullmatch(source)
            and isinstance(baseline, str) and re.fullmatch(r"[0-9a-f]{64}", baseline)
            and g.ancestor(source, tip),
            "NEEDS_REFRESH: claim source is not bound to retained ancestry")
    path = "knowledge/BASELINE.json"
    require(g.has(source, path) and g.has(tip, path)
            and sha256(g.file(source, path)) == baseline == sha256(g.file(tip, path)),
            "NEEDS_REFRESH: claim baseline does not match retained source and tip")


def sealed_attempt(g, commit, directory, task, claim, seal):
    manifest = sealed_manifest(g, commit, directory, task, claim, seal.get("resolution_revision"))
    _, reservation = exact_event(g, commit, claim)
    require(reservation.get("type") == "change" and reservation.get("state") == "in_progress"
            and reservation.get("change_id") == task and reservation.get("actor") == seal.get("actor"),
            "NEEDS_REFRESH: sealed attempt reservation mismatch")
    bound_claim_source(g, reservation, commit)
    require(seal.get("task_protocol") == 2
            and manifest.get("base_commit") == reservation["base_commit"]
            and manifest.get("baseline_sha256") == reservation["claim_baseline"],
            "NEEDS_REFRESH: sealed attempt source binding differs from reservation")
    authors = manifest.get("proof_authors")
    require(isinstance(authors, list) and all(isinstance(a, str) and a in ACTORS for a in authors)
            and authors == sorted(set(authors)) and 0 < len(authors) < len(ACTORS)
            and reservation["actor"] in authors and seal.get("proof_authors") == authors,
            "NEEDS_REFRESH: sealed attempt authorship mismatch")
    files = {}
    prefix = directory + "/"
    raw = g.run("ls-tree", "-r", "-z", commit, "--", directory).stdout
    for entry in raw.split(b"\0"):
        if not entry:
            continue
        header, path = entry.split(b"\t", 1)
        mode, kind, _ = header.decode().split()
        path = path.decode()
        require(path.startswith(prefix) and mode == "100644" and kind == "blob",
                "NEEDS_REFRESH: nonregular sealed attempt file")
        name = path[len(prefix):]
        if name != "MANIFEST.json":
            files[name] = sha256(g.file(commit, path))
    require("REPORT.md" in files and files == manifest.get("files"),
            "NEEDS_REFRESH: sealed attempt manifest file digests differ")


def reservation_order(e):
    return (e.get("type") == "change" and e.get("state") == "in_progress"
            and e.get("task_protocol") == 2 and e.get("actor") in {"claude", "chatgpt"}
            and isinstance(e.get("base_commit"), str) and SHA.fullmatch(e["base_commit"])
            and isinstance(e.get("claim_baseline"), str) and re.fullmatch(r"[0-9a-f]{64}", e["claim_baseline"]))


def range_footprint(g, base, target, allow_new_sealed_candidates=False):
    """Inspect every direct-child delta, not just the net diff of a range.

    In the candidate lane only complete, new, content-bound sealed attempts
    may be transported. Never update an existing draft or sealed directory.
    """
    keys, paths, events, directories = set(), set(), {}, {}
    event_commits = {}
    parent = base
    for commit in g.text("rev-list", "--reverse", f"{base}..{target}").splitlines():
        require(g.parents(commit) == [parent], "NEEDS_REFRESH: non-linear reduced history")
        touched = set()
        for path, oldmode, newmode, status in g.changes(parent, commit):
            require(status == "A" and oldmode == "000000" and newmode == "100644" and path not in paths,
                    "NEEDS_REFRESH: composition requires regular additions in every commit")
            paths.add(path)
            event = EVENT.fullmatch(path)
            if not event:
                match = CLAIM.fullmatch(path)
                require(allow_new_sealed_candidates and match,
                        "NEEDS_REFRESH: unsupported path; only regular events and new sealed candidates may compose")
                task, claim = match.groups()
                directory = f"candidates/{task}/{claim}"
                if directory not in touched:
                    require(not g.has(base, directory) and not g.has(parent, directory + "/MANIFEST.json"),
                            "NEEDS_REFRESH: candidate directory pre-existed base or was already sealed")
                    _, reservation = exact_event(g, parent, claim)
                    require(reservation.get("type") == "change" and reservation.get("state") == "in_progress"
                            and reservation.get("change_id") == task,
                            "NEEDS_REFRESH: candidate addition lacks bound reservation")
                    directories[directory] = (task, claim, reservation["actor"])
                    touched.add(directory)
                keys.update({("task", task), ("reference", claim), ("candidate", directory),
                             ("actor-claim", directories[directory][2])})
                continue
            e = read_json(g.file(commit, path), path)
            require(isinstance(e, dict), "NEEDS_REFRESH: malformed event object")
            kind = e.get("type")
            require(e.get("id") == event[2] and e.get("actor") == event[1] and e["id"] not in events,
                    "NEEDS_REFRESH: invalid event identity or duplicate event id")
            require(isinstance(kind, str) and kind in {"change", "followup_change", "review", "open_change"},
                    "NEEDS_REFRESH: unsupported event type for composition")
            events[e["id"]] = e
            event_commits[e["id"]] = commit
            keys.add(("event", e["id"]))
            for fld in ("previous", "approval", "submission", "claim_id", "worker_previous"):
                if e.get(fld):
                    require(isinstance(e[fld], str), "NEEDS_REFRESH: malformed event reference")
                    keys.add(("previous" if fld == "previous" else "reference", e[fld]))
            dependencies = e.get("blocking_dependencies", [])
            require(isinstance(dependencies, list) and all(isinstance(z, str) and UID.fullmatch(z) for z in dependencies),
                    "NEEDS_REFRESH: malformed blocking_dependencies")
            keys.update(("reservation-order" if reservation_order(e) else "reference", z) for z in dependencies)
            if kind in {"change", "followup_change"}:
                require(isinstance(e.get("change_id"), str), "NEEDS_REFRESH: missing task identity")
                keys.add(("task", e["change_id"]))
                if kind == "followup_change":
                    keys.add(("task", "CR-" + e["actor"] + "-" + e["id"]))
                # Preserve the shared Dot worker chain and each actor's serial claim key.
                if e["actor"] == "dot":
                    keys.add(("worker", "dot"))
                elif e.get("state") == "in_progress":
                    keys.add(("actor-claim", e["actor"]))
            else:
                require(isinstance(e.get("target_id"), str) and isinstance(e.get("target_kind"), str),
                        "NEEDS_REFRESH: missing review identity")
                keys.add(("record", e["target_kind"], e["target_id"]))
                if kind == "open_change":
                    keys.add(("task", "CR-" + e["actor"] + "-" + e["id"]))
        parent = commit
    require(parent == target, "NEEDS_REFRESH: range target mismatch")
    for directory, (task, claim, author) in directories.items():
        seals = [e for e in events.values() if e.get("candidate_dir") == directory
                 and e.get("state") in {"candidate_ready", "partial", "blocked"}]
        require(len(seals) == 1, "NEEDS_REFRESH: intervening candidate additions must be sealed once in this range")
        seal = seals[0]
        require(seal.get("type") == "change" and seal.get("actor") == author
                and seal.get("change_id") == task and seal.get("claim_id") == claim,
                "NEEDS_REFRESH: intervening seal does not bind reservation/author")
        sealed_at = event_commits[seal["id"]]
        sealed_attempt(g, sealed_at, directory, task, claim, seal)
        require(g.text("rev-parse", f"{sealed_at}:{directory}") == g.text("rev-parse", f"{target}:{directory}"),
                "NEEDS_REFRESH: candidate tree differs from sealing commit")
    return keys, paths, events, directories


def event_keys(g, base, target):
    keys, paths, _, _ = range_footprint(g, base, target)
    return keys, paths


def check_candidate_reviews(g, base, tip, events):
    """Strict exception: transport only exact positive candidate-review decisions."""
    require(events, "NEEDS_REFRESH: empty review request")
    for e in events.values():
        require(e.get("type") == "change" and e.get("task_protocol") == 2
                and e.get("state") in {"candidate_verified", "candidate_accepted"}
                and e.get("provenance_checked") is True and not e.get("candidate_dir"),
                "NEEDS_REFRESH: only exact independent candidate verification/acceptance may cross candidate additions")
        task, claim, digest = e.get("change_id"), e.get("claim_id"), e.get("resolution_revision")
        directory = f"candidates/{task}/{claim}"
        require(CLAIM.fullmatch(directory + "/MANIFEST.json"), "NEEDS_REFRESH: malformed reviewed candidate identity")
        manifest = sealed_manifest(g, base, directory, task, claim, digest)
        require(g.has(tip, directory + "/MANIFEST.json")
                and g.text("rev-parse", f"{base}:{directory}") == g.text("rev-parse", f"{tip}:{directory}"),
                "NEEDS_REFRESH: reviewed candidate tree changed")
        _, reservation = exact_event(g, base, claim)
        require(reservation.get("type") == "change" and reservation.get("state") == "in_progress"
                and reservation.get("change_id") == task
                and isinstance(manifest.get("base_commit"), str) and SHA.fullmatch(manifest["base_commit"])
                and isinstance(manifest.get("baseline_sha256"), str) and re.fullmatch(r"[0-9a-f]{64}", manifest["baseline_sha256"])
                and manifest.get("base_commit") == reservation.get("base_commit")
                and manifest.get("baseline_sha256") == reservation.get("claim_baseline"),
                "NEEDS_REFRESH: reviewed manifest source binding differs from reservation")
        authors = manifest.get("proof_authors")
        require(isinstance(authors, list) and all(isinstance(a, str) and a in ACTORS for a in authors)
                and len(authors) == len(set(authors)) and reservation["actor"] in authors
                and e["actor"] not in authors,
                "NEEDS_REFRESH: missing explicit independent candidate authorship")
        previous = e.get("previous")
        require(isinstance(previous, str) and UID.fullmatch(previous), "NEEDS_REFRESH: missing review predecessor")
        if previous in events:
            prev = events[previous]
        else:
            path, prev = exact_event(g, base, previous)
            require(g.has(tip, path) and g.file(base, path) == g.file(tip, path),
                    "NEEDS_REFRESH: review predecessor changed")
        allowed_prior = {"candidate_verified", "candidate_accepted", "integration_blocked"}
        if e["state"] == "candidate_verified":
            allowed_prior.add("candidate_ready")
        require(prev.get("type") == "change" and prev.get("change_id") == task and prev.get("claim_id") == claim
                and prev.get("state") in allowed_prior
                and prev.get("resolution_revision") == digest,
                "NEEDS_REFRESH: predecessor does not bind the same candidate")


REFERENCE_KEYS = {"reference", "previous", "reservation-order"}


def reference_footprint(keys):
    out = {}
    for key in keys:
        if key[0] in REFERENCE_KEYS:
            out.setdefault(key[1], set()).add(key[0])
    return out


def independent_order_pair(g, base, tip, ident, orders, decisions):
    """The only relaxed overlap is an author's order edge vs an independent review edge."""
    reservations = [e for e in orders.values() if ident in e.get("blocking_dependencies", [])]
    reviews = {k: e for k, e in decisions.items() if e.get("previous") == ident}
    require(reservations and reviews and all(reservation_order(e) for e in reservations),
            "NEEDS_REFRESH: overlapping decision references are not reservation order edges")
    require(all(e.get("type") == "change" and e.get("state") in {"candidate_verified", "candidate_accepted"}
                and all(o["actor"] != e["actor"] for o in reservations) for e in reviews.values()),
            "NEEDS_REFRESH: overlapping order edge requires independent candidate review")
    check_candidate_reviews(g, base, tip, reviews)
    for review in reviews.values():
        _, reviewed_claim = exact_event(g, base, review["claim_id"])
        require(all(o["actor"] == reviewed_claim["actor"] and g.ancestor(o["base_commit"], tip)
                    for o in reservations), "NEEDS_REFRESH: overlapping order edge not bound to reviewed proof author's claim history")


def check_composed_reservation_bases(g, request_base, events):
    for e in events.values():
        if e.get("type") == "change" and e.get("state") == "in_progress" and (
                "base_commit" in e or "claim_baseline" in e):
            source = e.get("base_commit")
            require(isinstance(source, str) and SHA.fullmatch(source)
                    and g.ancestor(source, request_base),
                    "NEEDS_REFRESH: reservation base_commit would leave canonical ancestry after composition")


def retained_regular_file(g, base, tip, path):
    """Read an existing byte-identical ordinary file at both exact revisions."""
    require(isinstance(path, str) and path and "\\" not in path
            and not any(part in {"", ".", ".."} for part in path.split("/"))
            and not any(char in path for char in ("\x00", "\n", "\r")),
            "NEEDS_REFRESH: invalid retained integration path")
    contents = []
    for commit in (base, tip):
        entries = g.run("ls-tree", "-z", "--full-tree", commit, "--", path).stdout.split(b"\0")
        require(len(entries) == 2 and entries[-1] == b""
                and b"\t" in entries[0], "NEEDS_REFRESH: missing retained integration file")
        header, name = entries[0].split(b"\t", 1)
        fields = header.split()
        require(len(fields) == 3 and fields[:2] == [b"100644", b"blob"]
                and name == path.encode(), "NEEDS_REFRESH: nonregular retained integration file")
        contents.append(g.file(commit, path))
    require(contents[0] == contents[1], "NEEDS_REFRESH: retained integration file changed")
    return contents[0]


def check_receipt_bound_integrations(g, base, tip, events):
    """Narrow transport exception: an already published native integration receipt."""
    for e in events.values():
        task, claim = e.get("change_id"), e.get("claim_id")
        require(e.get("type") == "change" and e.get("state") == "resolved_pending_review"
                and e.get("task_protocol") == 2 and not e.get("candidate_dir")
                and isinstance(task, str) and isinstance(claim, str),
                "NEEDS_REFRESH: not an exact protocol-2 integration event")
        directory = f"candidates/{task}/{claim}"
        require(CLAIM.fullmatch(directory + "/MANIFEST.json"),
                "NEEDS_REFRESH: invalid integrated candidate identity")
        path = f"knowledge/integrations/{claim}.json"
        require(e.get("integration_receipt") == path,
                "NEEDS_REFRESH: integration must name its exact canonical receipt")
        raw = retained_regular_file(g, base, tip, path)
        require(sha256(raw) == e.get("resolution_revision"),
                "NEEDS_REFRESH: integration receipt digest mismatch")
        receipt = read_json(raw, path)
        require(isinstance(receipt, dict) and receipt.get("schema") == 1
                and receipt.get("change_id") == task
                and receipt.get("build_status") == "integrated_host_pass",
                "NEEDS_REFRESH: not an existing native host-pass receipt")
        source = receipt.get("source_commit")
        require(isinstance(source, str) and SHA.fullmatch(source) and g.ancestor(source, base),
                "NEEDS_REFRESH: integrated source not in original canonical ancestry")
        digest = receipt.get("candidate_sha256")
        prev_path, prev = exact_event(g, base, e.get("previous"))
        retained_regular_file(g, base, tip, prev_path)
        require(prev.get("type") == "change" and prev.get("state") == "candidate_accepted"
                and prev.get("change_id") == task and prev.get("claim_id") == claim
                and prev.get("resolution_revision") == digest,
                "NEEDS_REFRESH: receipt must bind unchanged canonical candidate acceptance")
        check_candidate_reviews(g, base, tip, {prev["id"]: prev})
        manifest = sealed_manifest(g, base, directory, task, claim, digest)
        reservation_path, reservation = exact_event(g, base, claim)
        retained_regular_file(g, base, tip, reservation_path)
        bound_claim_source(g, reservation, base)
        bound_claim_source(g, reservation, tip)
        authors = set(manifest["proof_authors"])
        require(e.get("actor") in ACTORS and ACTORS - authors - {e["actor"]},
                "NEEDS_REFRESH: integration would leave no independent verifier")
        require("proof_authors" not in e or e["proof_authors"] == sorted(authors),
                "NEEDS_REFRESH: integration changes sealed proof authorship")
        evidence = receipt.get("evidence")
        require(isinstance(evidence, dict) and evidence,
                "NEEDS_REFRESH: integration receipt has no bound evidence")
        for evidence_path, expected in evidence.items():
            require(isinstance(expected, str) and re.fullmatch(r"[0-9a-f]{64}", expected)
                    and sha256(retained_regular_file(g, base, tip, evidence_path)) == expected,
                    "NEEDS_REFRESH: retained integration evidence digest mismatch")


def check_candidate_transport(g, base, tip, events, directories):
    """Known authored attempt steps, canonical reservations and digest-bound independent reviews."""
    reviews = {}
    integrations = {}
    for directory, (task, claim, author) in directories.items():
        path, reservation = exact_event(g, base, claim)
        require(reservation.get("actor") == author and reservation.get("change_id") == task
                and reservation.get("state") == "in_progress"
                and g.has(tip, path) and g.file(base, path) == g.file(tip, path),
                "NEEDS_REFRESH: candidate reservation must already exist unchanged at request base and tip")
        bound_claim_source(g, reservation, base)
        require(not g.has(tip, directory),
                "NEEDS_REFRESH: new candidate directory already exists at tip")
    for ident, e in events.items():
        state, kind = e.get("state"), e.get("type")
        directory = e.get("candidate_dir")
        require(isinstance(state, str) and (directory is None or isinstance(directory, str)),
                "NEEDS_REFRESH: malformed candidate transport event")
        if kind == "change" and state in {"candidate_ready", "partial", "blocked"} and directory in directories:
            continue  # exact seal and complete manifest already checked by range_footprint
        if kind == "followup_change" and state == "open" and e.get("task_protocol") == 2:
            require(any((e.get("change_id"), e.get("claim_id"), e.get("actor")) == binding
                        for binding in directories.values()),
                    "NEEDS_REFRESH: follow-up not bound to transported attempt")
            continue
        if kind == "change" and state == "in_progress" and e.get("task_protocol") == 2:
            require(not e.get("candidate_dir") and not e.get("claim_id"),
                    "NEEDS_REFRESH: only fresh reservations may cross candidate additions")
            bound_claim_source(g, e, base)
            require(sha256(g.file(tip, "knowledge/BASELINE.json")) == e["claim_baseline"],
                    "NEEDS_REFRESH: transported reservation baseline changed")
            continue
        if kind == "change" and state in {"candidate_verified", "candidate_accepted"}:
            reviews[ident] = e
            continue
        if kind == "change" and state == "resolved_pending_review":
            integrations[ident] = e
            continue
        raise QueueError("NEEDS_REFRESH: only exact independent candidate verification/acceptance,"
                         " sealed attempts, canonically bound new reservations and receipt-bound"
                         " integration events may cross candidate additions")
    if reviews:
        check_candidate_reviews(g, base, tip, reviews)
    if integrations:
        require(not directories and len(integrations) == len(events),
                "NEEDS_REFRESH: receipt transport exception requires an integration-event-only request")
        check_receipt_bound_integrations(g, base, tip, integrations)


def paths_overlap(left, right):
    if left & right:
        return True
    # Reject file/directory collisions, not merely identical leaf names.
    for paths, other in ((left, right), (right, left)):
        for path in paths:
            parts = path.split("/")
            if any("/".join(parts[:i]) in other for i in range(1, len(parts))):
                return True
    return False


def published_registration_footprint(g, base, tip, refs):
    """One already published native-registration window starting at base.

    Its exact full gate and acceptance receipt must be retained on canonical
    control. This is classification of trusted history, not a second full gate.
    Never classify an unpublished train tip or infer authority from a filename.
    """
    require(refs and MAIN in refs and CONTROL in refs and
            g.ancestor(refs[MAIN], tip),
            "NEEDS_REFRESH: canonical main/control snapshot required")
    state = state_at(g, refs)
    matches = [h for h in state["history"] if h.get("outcome") == "published"
               and h["batch"]["mode"] == "full" and h["batch"]["base"] == base
               and g.ancestor(h["batch"]["tip"], refs[MAIN])]
    require(len(matches) == 1, "NEEDS_REFRESH: no unique published full window at request base")
    receipt = matches[0]
    batch = receipt["batch"]
    target = batch["tip"]
    require(g.ancestor(target, tip) and not receipt["governed_data_bindings"] and
            len(batch["items"]) == 1 and UID.fullmatch(batch["id"]),
            "NEEDS_REFRESH: not an ungoverned exact full window")
    item = batch["items"][0]
    require(item["kind"] == "full" and item["base"] == item["parent"] == base and
            item["target"] == item["composed"] == target and
            g.ancestor(item["envelope"], refs[CONTROL]),
            "NEEDS_REFRESH: full proposal not retained exactly")
    request = read_json(g.file(item["envelope"], REQUEST), REQUEST)
    valid_request(request, item["ref"], item["envelope"], g)
    require(all(request[k] == item[k] for k in ("kind", "actor", "base", "target"))
            and request["scope_approval"] is None,
            "NEEDS_REFRESH: full envelope differs from retained item")
    log_path = f"gates/{batch['id']}.log"
    commits = g.text("log", "--first-parent", "--diff-filter=A", "--format=%H",
                     refs[CONTROL], "--", log_path).splitlines()
    require(len(commits) == 1, "NEEDS_REFRESH: missing/ambiguous canonical full gate receipt")
    published_at = commits[0]
    at = state_at(g, {CONTROL: published_at})
    parents = g.parents(published_at)
    require(parents and at["phase"] == "idle" and at["history"] and
            at["history"][-1] == receipt, "NEEDS_REFRESH: gate receipt not a canonical publication")
    prior = state_at(g, {CONTROL: parents[0]})
    require(prior["phase"] == "sealed" and prior["batch"] == batch and
            at["history"] == prior["history"] + [receipt] and
            at["generation"] == prior["generation"] + 1,
            "NEEDS_REFRESH: gate receipt does not complete exact sealed window")
    log = g.file(published_at, log_path)
    require(sha256(log) == receipt["gate_log_sha256"] and
            log == g.file(refs[CONTROL], log_path) and
            marker(log, "full", base, target, g.tree(target)) == receipt["gate"],
            "NEEDS_REFRESH: retained full gate evidence mismatch")

    # Permit only one migration's regular, individually bound additions.
    # Check every commit, including transient modifications; no blanket path
    # exception for PHASE_*, catalogue, receipts, or arbitrary evidence.
    config = {"lakefile.toml", "tools/export/ExportDeps_All.lean"}
    paths, parent = set(), base
    for commit in g.text("rev-list", "--reverse", f"{base}..{target}").splitlines():
        require(g.parents(commit) == [parent], "NEEDS_REFRESH: non-linear full window")
        for path, oldmode, newmode, status in g.changes(parent, commit):
            require(path not in paths and newmode == "100644" and
                    (path in config and (oldmode, status) == ("100644", "M") or
                     path not in config and (oldmode, status) == ("000000", "A")),
                    "NEEDS_REFRESH: non-additive or repeated full-window change")
            paths.add(path)
        parent = commit
    require(parent == target and config <= paths, "NEEDS_REFRESH: full window not a registration")
    migration_paths = {p for p in paths if re.fullmatch(r"knowledge/config_migrations/[0-9]{4}\.json", p)}
    catalogue_paths = {p for p in paths if CATALOGUE.fullmatch(p)}
    receipt_paths = {p for p in paths if re.fullmatch(r"knowledge/integrations/[0-9a-f]{32}\.json", p)}
    require(len(migration_paths) == len(catalogue_paths) == 1 and receipt_paths,
            "NEEDS_REFRESH: require one native migration, one additive catalogue delta and receipts")
    migration_path = next(iter(migration_paths))
    migration = read_json(g.file(target, migration_path), migration_path)
    # The full gate already ran the migration checker against this exact tree.
    # Derive the registration footprint from Git bytes, without importing or
    # executing a second local repository module in the coordinator.
    def inventory(commit):
        conf = tomllib.loads(g.file(commit, "lakefile.toml").decode())
        libraries = conf.pop("lean_lib")
        result = {}
        for lib in libraries:
            names = lib.pop("globs")
            for name in names:
                path = Path(lib.get("srcDir", ".")) / (name.replace(".", "/") + ".lean")
                require(re.fullmatch(NAME, name) and not path.is_absolute() and ".." not in path.parts
                        and name not in result, "NEEDS_REFRESH: malformed/duplicate native registration")
                result[name] = path.as_posix()
        require(len(result) == len(set(result.values())), "NEEDS_REFRESH: duplicate native source path")
        return conf, libraries, result
    old_conf, old_libs, before = inventory(base)
    new_conf, new_libs, after = inventory(target)
    ai, _, ae, _, _, _ = export_parts(g.file(base, "tools/export/ExportDeps_All.lean"))
    bi, _, be, _, _, _ = export_parts(g.file(target, "tools/export/ExportDeps_All.lean"))
    modules = {name: path for name, path in after.items() if name not in before}
    require(old_conf == new_conf and old_libs == new_libs and
            all(after.get(name) == path for name, path in before.items()) and
            set(ae) == set(before) and set(be) == set(after) and
            bi[:len(ai)] == ai and be[:len(ae)] == ae and set(bi[len(ai):]) == set(modules)
            and bool(modules), "NEEDS_REFRESH: registration inventory differs")
    sources = set(modules.values())
    require(migration["schema"] == 1 and type(migration["sequence"]) is int and
            migration_path == f"knowledge/config_migrations/{migration['sequence']:04d}.json" and
            migration["actor"] == item["actor"] and migration["before_commit"] == base and
            migration["modules"] == modules and sources <= paths and
            all(p.split("/", 1)[0] in SOURCE_ROOTS and p.endswith(".lean") for p in sources) and
            migration["old_hashes"] == {p: sha256(g.file(base, p)) for p in config} and
            migration["new_hashes"] == {p: sha256(g.file(target, p)) for p in config} and
            migration["baseline_sha256"] == sha256(g.file(base, "knowledge/BASELINE.json")),
            "NEEDS_REFRESH: migration registration or baseline binding differs")
    source = g.exact(migration["source_commit"])
    host = g.exact(migration["host_commit"])
    require(g.parents(source) == [base] and g.ancestor(source, target) and
            {p for p, _, _, _ in g.changes(base, source)} == sources | config,
            "NEEDS_REFRESH: not an exact additive source commit")
    require(all(g.file(source, p) == g.file(target, p) == g.file(host, p)
                for p in sources | config),
            "NEEDS_REFRESH: registered source or host bytes differ")
    allowed = config | sources | migration_paths | catalogue_paths | receipt_paths
    hashes = {}
    def bound(path, expected):
        require(path in paths and isinstance(expected, str) and
                re.fullmatch(r"[0-9a-f]{64}", expected), "NEEDS_REFRESH: unbound full evidence")
        if path not in hashes:
            hashes[path] = sha256(g.file(target, path))
        require(hashes[path] == expected, "NEEDS_REFRESH: full evidence hash differs")
        allowed.add(path)
    require(set(migration["evidence"]) == {"PREPARATION.json", "EnvironmentScoped.lean",
            "environment.tsv", "targeted_build.log", "endpoint_probe.log", "RUN.json"},
            "NEEDS_REFRESH: unexpected migration evidence")
    for name, digest in migration["evidence"].items():
        bound(migration_path[:-5] + "/" + name, digest)

    # The catalogue delta may only add anchors and module queue rows belonging
    # to these new modules; no record/task/claim/identity/scope edits.
    catalogue_path = next(iter(catalogue_paths))
    delta = read_json(g.file(target, catalogue_path), catalogue_path)
    m = CATALOGUE.fullmatch(catalogue_path)
    require(delta["actor"] == m[1] == item["actor"] and delta["id"] == m[2] and
            delta["schema"] == 1 and set(delta["tables"]) == {"anchors", "module_queue"},
            "NEEDS_REFRESH: unsupported catalogue delta")
    for table in delta["tables"].values():
        columns = table["columns"]
        require(set(table) == {"columns", "insert", "delete"} and
                table["delete"] == [] and isinstance(columns, list) and
                len(columns) == len(set(columns)) and {"module", "path", "source_sha256"} <= set(columns),
                "NEEDS_REFRESH: catalogue delta is not strictly additive")
        for row in table["insert"]:
            require(isinstance(row, list) and len(row) == len(columns),
                    "NEEDS_REFRESH: malformed catalogue row")
            data = dict(zip(columns, row))
            require(modules.get(data["module"]) == data["path"] and data["path"] in sources,
                    "NEEDS_REFRESH: catalogue row outside added registration")
            bound(data["path"], data["source_sha256"])

    # Reuse the published acceptance bindings (no expensive historical rebuild
    # in status/append/seal). Recheck exact event and manifest identity and roles.
    bindings = receipt["acceptance_bindings"]
    require(isinstance(bindings, list) and len(bindings) == len(receipt_paths) and
            {b["receipt"] for b in bindings} == receipt_paths,
            "NEEDS_REFRESH: full receipt acceptance coverage differs")
    keys = set()
    for binding in bindings:
        path = binding["receipt"]
        bound(path, binding["receipt_sha256"])
        data = read_json(g.file(target, path), path)
        claim = Path(path).stem
        task, digest = data["change_id"], data["candidate_sha256"]
        require(data["schema"] == 1 and data["build_status"] == "integrated_host_pass" and
                data["source_commit"] == source and digest == binding["candidate_sha256"] and
                CLAIM.fullmatch(f"candidates/{task}/{claim}/MANIFEST.json"),
                "NEEDS_REFRESH: receipt is not exact native host-pass integration")
        ep = binding["acceptance"]
        event_match = EVENT.fullmatch(ep)
        require(event_match is not None, "NEEDS_REFRESH: malformed acceptance path")
        actual, accepted = exact_event(g, base, event_match[2])
        require(actual == ep and sha256(g.file(base, ep)) == binding["acceptance_sha256"] and
                accepted["state"] == "candidate_accepted" and accepted["change_id"] == task and
                accepted["claim_id"] == claim and accepted["resolution_revision"] == digest and
                accepted["actor"] == binding["acceptor"],
                "NEEDS_REFRESH: retained acceptance does not bind integration")
        check_candidate_reviews(g, base, target, {accepted["id"]: accepted})
        manifest = sealed_manifest(g, base, f"candidates/{task}/{claim}", task, claim, digest)
        authors = set(manifest["proof_authors"])
        require(authors == set(binding["proof_authors"]) and
                binding["verifier"] in ACTORS - authors and binding["acceptor"] in ACTORS - authors
                and ACTORS - authors - {item["actor"]},
                "NEEDS_REFRESH: full receipt role binding differs")
        require(("task", task) not in keys, "NEEDS_REFRESH: duplicate integrated task")
        keys.update({("task", task), ("reference", claim),
                     ("reference", accepted["id"]), ("reference", accepted["previous"])})
        require(isinstance(data["evidence"], dict) and data["evidence"],
                "NEEDS_REFRESH: unbound integration evidence")
        for evidence_path, expected in data["evidence"].items():
            require(evidence_path in sources | migration_paths or evidence_path.startswith(migration_path[:-5] + "/") or
                    any(evidence_path.startswith(r[:-5] + "/") for r in receipt_paths),
                    "NEEDS_REFRESH: integration evidence outside exact migration/receipt directories")
            bound(evidence_path, expected)
    require(paths == allowed, "NEEDS_REFRESH: additional full-window paths not bound to native registration")
    # Only ordinary reduced history can follow this one full window. Do not
    # extend the exception to a staged full, a second full, or maintenance.
    b, bp, events, directories = range_footprint(g, target, tip, allow_new_sealed_candidates=True)
    return keys | b, paths | bp, events, directories


def composition_allowed(g, x, tip, refs=None):
    require(x["kind"] == "events" and g.ancestor(x["base"], tip),
            "NEEDS_REFRESH: only ancestor-based reduced requests may compose")
    a, ap, incoming, incoming_dirs = range_footprint(g, x["base"], x["target"], allow_new_sealed_candidates=True)
    crossed_registration = False
    try:
        b, bp, intervening, intervening_dirs = range_footprint(g, x["base"], tip, allow_new_sealed_candidates=True)
    except QueueError:
        # Only the intervening range gets the new exception; the incoming
        # range above remains strictly reduced and original bytes are retained.
        if refs is None:
            raise
        try:
            b, bp, intervening, intervening_dirs = published_registration_footprint(g, x["base"], tip, refs)
        except (KeyError, TypeError, ValueError, AttributeError) as e:
            raise QueueError("NEEDS_REFRESH: malformed published registration binding") from e
        crossed_registration = True
    # First retain reservation ancestry and review identity checks; no byte rewriting.
    check_composed_reservation_bases(g, x["base"], incoming)
    if incoming_dirs or intervening_dirs or crossed_registration:
        check_candidate_transport(g, x["base"], tip, incoming, incoming_dirs)
    require(not (paths_overlap(ap, bp) or a & b), "NEEDS_REFRESH: overlapping event/candidate paths or decision targets")
    ar, br = reference_footprint(a), reference_footprint(b)
    require(not (incoming.keys() & br.keys() or intervening.keys() & ar.keys()),
            "NEEDS_REFRESH: cross-request decision dependency")
    for ident in sorted(ar.keys() & br.keys()):
        if ar[ident] == {"reservation-order"} and br[ident] == {"previous"}:
            independent_order_pair(g, x["base"], tip, ident, incoming, intervening)
        elif br[ident] == {"reservation-order"} and ar[ident] == {"previous"}:
            independent_order_pair(g, x["base"], tip, ident, intervening, incoming)
        else:
            raise QueueError("NEEDS_REFRESH: overlapping decision references")
    # A linked record may be affected by a task action. Conservatively avoid
    # mixing record review/open-change with task decisions across sibling ranges.
    require(not (any(k[0] == "task" for k in a) and any(k[0] == "record" for k in b) or
                 any(k[0] == "record" for k in a) and any(k[0] == "task" for k in b)),
            "NEEDS_REFRESH: possible task/record dependency")


def compose(g, x, tip, refs=None):
    if x["base"] == tip:
        return x["target"]
    composition_allowed(g, x, tip, refs)
    parent = x["base"]
    for c in g.text("rev-list", "--reverse", f"{parent}..{x['target']}").splitlines():
        changes = g.changes(parent, c)
        require(all((EVENT.fullmatch(p) or CLAIM.fullmatch(p)) and status == "A"
                    and oldmode == "000000" and mode == "100644"
                    for p, oldmode, mode, status in changes), "NEEDS_REFRESH: non-additive reduced chain")
        files = {p: g.file(c, p) for p, _, _, _ in changes}
        require(all(not g.has(tip, p) for p in files), "NEEDS_REFRESH: event or candidate path exists")
        tip = g.commit_files(tip, files, "CNNA composition of authored commit " + c)
        parent = c
    return tip


def check_composition(g, item, refs=None):
    if item["base"] == item["parent"]:
        require(item["composed"] == item["target"], "exact-tip proposal changed")
        return
    composition_allowed(g, item, item["parent"], refs)
    original = g.changes(item["base"], item["target"])
    actual = g.changes(item["parent"], item["composed"])
    require(original == actual and all(g.file(item["target"], p) == g.file(item["composed"], p)
                                      for p, _, _, _ in actual),
            "composed event/candidate bytes or paths changed")
    # Preserve the per-commit sequence as well as the final bytes.
    a = g.text("rev-list", "--reverse", f"{item['base']}..{item['target']}").splitlines()
    b = g.text("rev-list", "--reverse", f"{item['parent']}..{item['composed']}").splitlines()
    require(len(a) == len(b), "composed commit sequence changed")
    pa, pb = item["base"], item["parent"]
    for ca, cb in zip(a, b):
        require(g.parents(cb) == [pb] and g.changes(pa, ca) == g.changes(pb, cb) and
                all(g.file(ca, p) == g.file(cb, p) for p, _, _, _ in g.changes(pa, ca)),
                "composed commit does not preserve authored events/candidate bytes")
        pa, pb = ca, cb


def begin(g, mode, intent_ref=None):
    refs = g.snapshot()
    activate_check(g, refs)
    s = state_at(g, refs)
    require(s["phase"] == "idle" and mode in MODES, "publication window already active or bad mode")
    require((mode == "full") == bool(intent_ref), "full window requires one published full intent")
    intent = None
    retained = []
    if intent_ref:
        require(intent_ref not in used_refs(s), "full intent already consumed")
        x, env = get_request(g, refs, intent_ref)
        require(x["kind"] in {"full_intent", "full"}, "not a full intent or ready proposal")
        if x["kind"] == "full":
            require(x["slot"] is None and x["base"] == refs[MAIN], "ready full proposal must match canonical main")
        retained = retire_replaced(g, refs, s, intent_ref, x) + [env]
        if x["scope_approval"]:
            retained.append(x["scope_approval"]["envelope"])
        intent = {"ref": intent_ref, "envelope": env, "actor": x["actor"], "ticket": x["ticket"]}
    s["phase"] = "collecting"
    s["batch"] = {"id": uuid.uuid4().hex,"mode": mode,"base": refs[MAIN],"tip": refs[MAIN],
                  "intent": intent,"items": [],"created_utc": utc()}
    if intent and x["kind"] == "full":
        s["batch"]["items"].append({"ref": intent_ref, "envelope": env,
            **{k: x[k] for k in ("actor", "kind", "base", "target")},
            "parent": x["base"], "composed": x["target"]})
        s["batch"]["tip"] = x["target"]
    advance(g, refs, s, "open publication window", evidence=retained)
    return s


def check_published_claims(g, x, canonical_base):
    """No proof/candidate submission can rely on a merely staged reservation."""
    if x["kind"] != "events":
        return
    actor = x["actor"]
    parent = x["base"]
    for c in g.text("rev-list", "--reverse", f"{parent}..{x['target']}").splitlines():
        for path, _, _, _ in g.changes(parent, c):
            claim = CLAIM.fullmatch(path)
            if EVENT.fullmatch(path):
                e = read_json(g.file(c, path), path)
                if e.get("candidate_dir") and e.get("state") in {"candidate_ready", "partial", "blocked"}:
                    claim = CLAIM.fullmatch(e["candidate_dir"] + "/MANIFEST.json")
                    require(claim is not None, "malformed candidate directory")
            if claim:
                reservation = f"knowledge/events/{actor}/{claim[2]}.json"
                require(g.has(canonical_base, reservation),
                        "candidate requires a reservation already published on canonical main")
        parent = c


def validate_frozen(g, refs, s, phase):
    activate_check(g, refs)
    require(s["phase"] == phase, f"expected {phase} batch")
    b = s["batch"]
    require(refs[MAIN] == b["base"], "main moved outside queue; abort this batch and reconcile")
    require(b["mode"] != "full" or len(b["items"]) <= 1, "full window accepts only one proposal")
    for item in b["items"]:
        x, env = get_request(g, refs, item["ref"])
        require(env == item["envelope"] and all(x[k] == item[k] for k in ("actor","kind","base","target")),
                "immutable inbox entry changed")
        if b["mode"] == "events":
            require(x["kind"] == "events", "non-event item in reduced train")
        else:
            require(x["kind"] == "full" and x["actor"] == b["intent"]["actor"] and
                    (x["slot"] == b["id"] or x["slot"] is None and item["ref"] == b["intent"]["ref"]),
                    "full item does not match frozen grant")
        check_published_claims(g, x, b["base"])
        check_composition(g, item, refs)
    if b["intent"]:
        i = b["intent"]
        x, env = get_request(g, refs, i["ref"])
        require(env == i["envelope"] and x["kind"] in {"full_intent", "full"} and
                x["actor"] == i["actor"] and x["ticket"] == i["ticket"], "intent changed")
    return b


def append(g, ref):
    refs = g.snapshot()
    s = state_at(g, refs)
    b = validate_frozen(g, refs, s, "collecting")
    require(ref not in used_refs(s), "inbox request already staged or published")
    x, env = get_request(g, refs, ref)
    if b["mode"] == "full":
        require(dt.datetime.now(dt.timezone.utc) - dt.datetime.fromisoformat(b["created_utc"]) < dt.timedelta(minutes=10),
                "short finalization grant expired; abort and resubmit ready full proposal")
        require(not b["items"] and x["kind"] == "full" and
                x["actor"] == b["intent"]["actor"] and x["slot"] == b["id"],
                "full slot only accepts one exact proposal from its granted author")
    else:
        require(x["kind"] == "events", "event train only accepts reduced-tier requests")
    check_published_claims(g, x, b["base"])
    retained = retire_replaced(g, refs, s, ref, x)
    if x["scope_approval"]:
        retained.append(x["scope_approval"]["envelope"])
    composed = compose(g, x, b["tip"], refs)
    b["items"].append({"ref": ref, "envelope": env,
                       **{k: x[k] for k in ("actor","kind","base","target")},
                       "parent": b["tip"], "composed": composed})
    b["tip"] = composed
    advance(g, refs, s, "append authored reduced bytes or exact full proposal",
            evidence=retained + [env, composed])
    return s


def seal(g):
    refs = g.snapshot()
    s = state_at(g, refs)
    b = validate_frozen(g, refs, s, "collecting")
    require(b["items"] and b["tip"] != b["base"], "cannot seal an empty window")
    s["phase"] = "sealed"
    advance(g, refs, s, "seal exact train")
    return s


def pause(g, reason):
    """Owner-coordinated maintenance/fallback fence, not a bypass publisher."""
    require(isinstance(reason, str) and reason.strip(), "pause reason required")
    refs = g.snapshot()
    require(g.has(refs[MAIN], POLICY) and read_json(g.file(refs[MAIN], POLICY), POLICY) == POLICY_ACTIVE,
            "only an activated queue can be paused")
    s = state_at(g, refs)
    require(s["phase"] != "paused", "queue is already paused")
    if s["batch"]:
        s["history"].append({"outcome": "aborted", "batch": s["batch"], "reason": reason,
                             "observed_main": refs[MAIN], "utc": utc()})
    s["phase"], s["batch"] = "paused", None
    s["pause"] = {"base": refs[MAIN], "reason": reason, "utc": utc()}
    advance(g, refs, s, "owner maintenance fence")
    return s


def maintenance_evidence(g, s, manifest_path):
    require(s["phase"] == "paused", "owner must pause queue before maintenance")
    p = Path(manifest_path).resolve()
    require(not p.is_relative_to(g.path), "maintenance manifest must be outside checkout")
    m = read_json(p.read_bytes(), str(p))
    require(isinstance(m, dict) and set(m) == {"schema", "base", "target", "tree", "authors", "reviews", "gate"}
            and m["schema"] == 1, "bad maintenance manifest schema")
    base, target = g.exact(m["base"]), g.exact(m["target"])
    require(base == s["pause"]["base"] and g.ancestor(base, target) and base != target and
            m["tree"] == g.tree(target), "maintenance identity differs from paused base/target/tree")
    authors = m["authors"]
    require(isinstance(authors, list) and authors and len(authors) == len(set(authors)) and
            set(authors) <= ACTORS and len(authors) < len(ACTORS), "invalid maintenance authorship")
    def artifact(ref):
        require(isinstance(ref, dict) and set(ref) == {"path", "sha256"}, "bad evidence reference")
        path = (p.parent / ref["path"]).resolve()
        require(not path.is_relative_to(g.path), "maintenance evidence must be outside checkout")
        data = path.read_bytes()
        require(sha256(data) == ref["sha256"], "maintenance evidence digest mismatch")
        return data
    # Owner must inspect/authenticate actual independent reviewers; neither
    # strings nor hashes prove which AI authored the evidence.
    seen, attached = set(), {}
    require(isinstance(m["reviews"], list) and m["reviews"], "independent maintenance review required")
    for r in m["reviews"]:
        require(isinstance(r, dict) and set(r) == {"actor", "base", "target", "tree", "decision", "evidence"} and
                r["actor"] in ACTORS - set(authors) and r["actor"] not in seen and
                (r["base"], r["target"], r["tree"], r["decision"]) == (base, target, m["tree"], "approved"),
                "maintenance reviewer must be independent and bind exact revision")
        seen.add(r["actor"])
        attached["review-" + r["actor"] + ".txt"] = artifact(r["evidence"])
    gate = artifact(m["gate"])
    marker(gate, "full", base, target, m["tree"])
    attached["gate.log"] = gate
    attached["manifest.json"] = encode(m)
    return m, attached


def check_maintenance(g, manifest_path):
    """Read-only preflight; does not execute changed gate code or publish."""
    refs = g.snapshot()
    s = state_at(g, refs)
    m, _ = maintenance_evidence(g, s, manifest_path)
    require(refs[MAIN] in {m["base"], m["target"]}, "main not at reviewed maintenance boundary")
    return {"base": m["base"], "target": m["target"], "tree": m["tree"],
            "approval_identity": "owner_attested_not_authenticated_by_queue"}


def resume(g, expected_main, review_note, manifest_path=None):
    require(isinstance(review_note, str) and review_note.strip(), "owner reconciliation evidence required")
    refs = g.snapshot()
    activate_check(g, refs)
    require(refs[MAIN] == g.exact(expected_main), "maintenance main does not match expected revision")
    s = state_at(g, refs)
    require(s["phase"] == "paused" and g.ancestor(s["pause"]["base"], expected_main),
            "maintenance must be paused and canonical history fast-forward")
    extra = {}
    if s["pause"]["base"] != expected_main:
        require(manifest_path, "changed main requires exact independently reviewed maintenance manifest")
        m, attached = maintenance_evidence(g, s, manifest_path)
        require(m["target"] == expected_main, "maintenance manifest is not canonical main")
        extra = {f"maintenance/{expected_main}/{k}": data for k, data in attached.items()}
    s["maintenance"].append({**s["pause"], "resumed_main": expected_main,
                             "review_note": review_note, "resumed_utc": utc(),
                             "manifest_sha256": sha256(encode(m)) if extra else None})
    s["phase"], s["pause"] = "idle", None
    advance(g, refs, s, "resume reviewed maintenance", extra=extra)
    return s


def abort(g, reason, expected_control=None):
    require(isinstance(reason, str) and reason.strip(), "abort reason required")
    refs = g.snapshot()
    require(expected_control is None or refs.get(CONTROL) == expected_control,
            "expired grant was already replaced; do not abort another batch")
    s = state_at(g, refs)
    require(s["phase"] in {"collecting","sealed"}, "no active batch")
    s["history"].append({"outcome": "aborted", "batch": s["batch"], "reason": reason,
                         "observed_main": refs[MAIN], "utc": utc()})
    s["phase"], s["batch"] = "idle", None
    advance(g, refs, s, "abort publication window")
    return s


def marker(log, mode, base, target, tree):
    prefix, status = (("CNNA_EVENT_PUBLICATION ", "EVENT_ONLY_PASS") if mode == "events"
                      else ("CNNA_LOCAL_PUBLICATION ", "STATIC_PASS_ONLY"))
    lines = log.decode(errors="replace").splitlines()
    matched = [x[len(prefix):] for x in lines if x.startswith(prefix)]
    require(len(matched) == 1 and lines[-1].startswith(prefix), "missing/ambiguous final production gate marker")
    data = read_json(matched[0], "gate marker")
    require(all(data.get(k) == v for k, v in
                {"base":base,"target":target,"tree":tree,"status":status,"schema":1}.items()),
            "gate identity/status mismatch")
    return data


def reconcile_publication(g, target, receipt_commit):
    """Read-only remote reconciliation; verify the exact historical receipt and
    first-parent control ancestry, not just a matching main commit or a message.
    """
    refs = None
    for _ in range(3):
        try:
            refs = g.snapshot()
            break
        except (QueueError, OSError):
            continue
    require(refs is not None, "unable to obtain stable remote snapshot")
    g.exact(target); g.exact(receipt_commit)
    require(CONTROL in refs and g.ancestor(target, refs[MAIN]),
            "target not reachable from observed canonical main")
    chain = g.text("rev-list", "--first-parent", refs[CONTROL]).splitlines()
    require(receipt_commit in chain, "receipt is not on canonical first-parent control history")
    at = state_at(g, {CONTROL: receipt_commit})
    parent = g.parents(receipt_commit)
    require(parent and at["phase"] == "idle" and at["history"],
            "receipt commit does not complete a publication")
    prior = state_at(g, {CONTROL: parent[0]})
    receipt = at["history"][-1]
    require(receipt.get("outcome") == "published" and receipt["batch"]["tip"] == target and
            prior["phase"] == "sealed" and prior["batch"] == receipt["batch"] and
            at["history"] == prior["history"] + [receipt] and
            at["generation"] == prior["generation"] + 1,
            "receipt does not bind the exact sealed batch/target")
    batch = receipt["batch"]
    log = g.file(receipt_commit, f"gates/{batch['id']}.log")
    require(sha256(log) == receipt["gate_log_sha256"] and
            marker(log, batch["mode"], batch["base"], target, g.tree(target)) == receipt["gate"],
            "historical receipt gate evidence mismatch")
    now = state_at(g, {CONTROL: refs[CONTROL]})
    require(sum(entry == receipt for entry in now["history"]) == 1,
            "current control does not preserve exact publication receipt")
    return {"target": target, "receipt": receipt_commit, "batch": batch["id"],
            "refs": {MAIN: refs[MAIN], CONTROL: refs[CONTROL]},
            "guarantee": "receipt_history_and_main_ancestry"}


def acceptance_bindings(g, b):
    """Bind new integration receipts to currently accepted canonical claims.
    The trusted base replay, not an author's note or target event, is decisive.
    """
    base, target = b["base"], b["tip"]
    receipts = [p for p, _, _, status in g.changes(base, target)
                if re.fullmatch(r"knowledge/integrations/[0-9a-f]{32}\.json", p) and status == "A"]
    if not receipts:
        return []
    with tempfile.TemporaryDirectory(prefix="cnna-queue-acceptances-") as tmp:
        work = Path(tmp) / "base"
        g.run("worktree", "add", "--detach", str(work), base)
        try:
            for args in (("rebuild",), ("conflicts", "--assert-clear")):
                p = subprocess.run([sys.executable, "-E", "-s", "-B", "knowledge/review.py", *args],
                                   cwd=work, env=g.env, capture_output=True)
                require(p.returncode == 0, "canonical acceptance replay failed: " +
                        p.stderr.decode(errors="replace")[-2000:])
            dbpath = work / "knowledge/RESEARCH.sqlite"
            require(dbpath.is_file(), "canonical replay did not produce projection")
            with sqlite3.connect(dbpath.as_uri() + "?mode=ro", uri=True) as db:
                db.row_factory = sqlite3.Row
                bindings = []
                for path in receipts:
                    receipt = read_json(g.file(target, path), path)
                    claim = Path(path).stem
                    row = db.execute("SELECT id,status,claim_id,candidate_digest,latest,proof_authors,"
                                     "candidate_verifier,candidate_acceptor FROM _review_changes "
                                     "WHERE id=?", (receipt.get("change_id"),)).fetchone()
                    require(row is not None and row["status"] == "candidate_accepted" and
                            row["claim_id"] == claim and row["candidate_digest"] == receipt.get("candidate_sha256"),
                            "receipt has no current exact canonical acceptance: " + path)
                    authors = set((row["proof_authors"] or "").split(","))
                    require(bool(authors) and authors <= ACTORS and
                            row["candidate_verifier"] in ACTORS - authors and
                            row["candidate_acceptor"] in ACTORS - authors,
                            "receipt acceptance is not independently provenance-bound: " + path)
                    actor, eid = row["candidate_acceptor"], row["latest"]
                    require(isinstance(eid, str) and UID.fullmatch(eid), "bad acceptance event identity")
                    ep = f"knowledge/events/{actor}/{eid}.json"
                    event = read_json(g.file(base, ep), ep)
                    require(event.get("state") == "candidate_accepted" and
                            event.get("change_id") == row["id"] and
                            event.get("resolution_revision") == row["candidate_digest"] and
                            event.get("actor") == actor and event.get("id") == eid,
                            "canonical acceptance event does not bind receipt")
                    bindings.append({"receipt": path, "receipt_sha256": sha256(g.file(target, path)),
                                     "candidate_sha256": row["candidate_digest"], "acceptance": ep,
                                     "acceptance_sha256": sha256(g.file(base, ep)),
                                     "proof_authors": sorted(authors), "verifier": row["candidate_verifier"],
                                     "acceptor": actor})
                return bindings
        finally:
            g.run("worktree", "remove", "--force", str(work))


def run_gate(g, b, log_path):
    base, target = b["base"], b["tip"]
    with tempfile.TemporaryDirectory(prefix="cnna-queue-gate-") as tmp:
        work = Path(tmp) / "work"
        g.run("worktree", "add", "--detach", str(work), target)
        try:
            require(g.text("rev-parse", "HEAD", cwd=work) == target and
                    not g.text("status","--porcelain", cwd=work), "wrong or dirty gate checkout")
            script = ("knowledge/validate_event_publication.py" if b["mode"] == "events"
                      else "knowledge/validate_publication.py")
            require(g.file(base, script) == g.file(target, script),
                    "trusted base gate script changed: use separate maintenance")
            args = [sys.executable, "-E", "-s", "-B", script]
            if b["mode"] == "events": args += ["check"]
            args += ["--base", base, "--target", target]
            # The output path is create-only and outside the disposable worktree.
            with Path(log_path).open("xb") as f:
                p = subprocess.run(args, cwd=work, env=g.env, stdout=f, stderr=subprocess.STDOUT)
            require(p.returncode == 0, f"gate failed (exit {p.returncode}); retained log {log_path}")
            require(g.text("rev-parse", "HEAD", cwd=work) == target and
                    not g.text("status","--porcelain", cwd=work), "gate changed the tested checkout")
            return marker(Path(log_path).read_bytes(), b["mode"], base, target, g.tree(target))
        finally:
            g.run("worktree","remove","--force",str(work))


def publish(g, log_path, review_note):
    require(isinstance(review_note, str) and review_note.strip(),
            "publisher must document required independent reviews/evidence inspection")
    refs = g.snapshot()
    s = state_at(g, refs)
    b = validate_frozen(g, refs, s, "sealed")
    require(b["items"] and b["base"] != b["tip"], "empty sealed train")
    log_path = Path(log_path).resolve()
    require(not log_path.is_relative_to(g.path), "gate log must be outside publisher checkout")
    approvals = acceptance_bindings(g, b) if b["mode"] == "full" else []
    governed_bindings = []
    for item in b["items"]:
        x, _ = get_request(g, refs, item["ref"])
        binding = scope_approval_binding(g, refs, x)
        if binding:
            governed_bindings.append(binding)
    data = run_gate(g, b, log_path)
    log = Path(log_path).resolve().read_bytes()
    # Gate identity is rechecked on exact bytes that are retained in the receipt commit.
    require(marker(log, b["mode"], b["base"], b["tip"], g.tree(b["tip"])) == data,
            "gate log changed")
    # Do not fetch unrelated new inbox/evidence refs after the expensive gate.
    # Check only the sealed identities against current remote refs; new inbox
    # arrivals are allowed and are not dependencies of the validated target.
    fresh = g.remote_refs()
    require(fresh[MAIN] == refs[MAIN] and fresh.get(CONTROL) == refs.get(CONTROL),
            "control or main moved while gate was running; do not publish")
    validate_frozen(g, fresh, s, "sealed")
    receipt = {"outcome": "published", "batch": b, "gate": data, "gate_log_sha256": sha256(log),
               "acceptance_bindings": approvals, "governed_data_bindings": governed_bindings, "review_note": review_note, "transport_guarantee": "exact_postconditions_only", "utc": utc()}
    s["history"].append(receipt)
    s["phase"], s["batch"] = "idle", None
    new_ctl = advance(g, refs, s, "publish validated window",
                      {f"gates/{b['id']}.log": log}, push=False)
    transport = g.atomic_publish(refs[CONTROL], new_ctl, b["base"], b["tip"])
    return {"transport": transport,"main": b["tip"], "control": new_ctl, "batch": b["id"], "gate": data,
            "gate_log_sha256": receipt["gate_log_sha256"]}


def status(g):
    refs = g.snapshot()
    s = state_at(g, refs)
    pending = []
    used = used_refs(s)
    tip = s["batch"]["tip"] if s["phase"] == "collecting" else refs[MAIN]
    for ref, env in refs.items():
        if not ref.startswith(INBOX):
            continue
        if ref in used:
            continue
        # A malformed untrusted inbox must not hide all healthy requests.
        try:
            x, _ = get_request(g, refs, ref)
            replacement_chain(g, refs, s, ref, x)
            if x["kind"] == "full_intent":
                label = "awaiting_slot"
            elif x["kind"] == "full":
                b = s["batch"]
                label = "ready_full" if x["slot"] is None and x["base"] == refs[MAIN] and s["phase"] == "idle" else ("eligible" if s["phase"] == "collecting" and b["mode"] == "full" and
                         b["intent"]["actor"] == x["actor"] and b["id"] == x["slot"]
                         and x["base"] == tip and not b["items"] else "needs_grant_or_refresh")
            else:
                label = "queued_or_needs_refresh"
                if s["phase"] == "idle" or s["phase"] == "collecting" and s["batch"]["mode"] == "events":
                    try:
                        if x["base"] != tip:
                            composition_allowed(g, x, tip, refs)
                        label = "eligible"
                    except QueueError:
                        pass
            pending.append({"ref":ref,"envelope":env,"status":label,"request":x})
        except (QueueError, KeyError, TypeError, ValueError) as e:
            pending.append({"ref":ref,"envelope":env,"status":"invalid","reason":str(e)})
    superseded = {INBOX + i["request"]["actor"] + "/" + i["request"]["supersedes"]
                  for i in pending if i.get("request", {}).get("supersedes") and i["status"] != "invalid"}
    for i in pending:
        if i["ref"] in superseded and i["status"] != "invalid":
            i["status"] = "superseded_pending_audit"
    pending.sort(key=lambda i: (i.get("request", {}).get("created_utc", ""), i["ref"]))
    return {"main":refs[MAIN],"control":refs.get(CONTROL),"state":s,"pending":pending}



def collect(g, max_items=16, seal_when_ready=False):
    """One bounded coordinator pass, never publishes main or invents an author decision.

    Ready full proposals precede a short publishing window; alternate after a
    successful full window. Within a class created_utc/ref order is advisory.
    """
    require(type(max_items) is int and 1 <= max_items <= 256, "max_items must be 1..256")
    view = status(g)
    s = view["state"]
    if s["phase"] in {"sealed", "paused"}:
        return view
    if s["phase"] == "collecting" and s["batch"]["mode"] == "full" and not s["batch"]["items"]:
        age = dt.datetime.now(dt.timezone.utc) - dt.datetime.fromisoformat(s["batch"]["created_utc"])
        if age >= dt.timedelta(minutes=10):
            abort(g, "short finalization grant expired before completed proposal",
                  expected_control=view["control"])
            return status(g)
    if s["phase"] == "idle":
        intents = [x for x in view["pending"] if x["status"] == "ready_full"]
        events = [x for x in view["pending"] if x["status"] == "eligible" and
                  x["request"]["kind"] == "events"]
        done = [x for x in s["history"] if x.get("outcome") == "published"]
        prefer_events = bool(done and done[-1]["batch"]["mode"] == "full" and events)
        if intents and not prefer_events:
            begin(g, "full", intents[0]["ref"])
            if seal_when_ready:
                seal(g)
            return status(g)  # complete ready proposal; no long preparation lock
        if not events:
            return view
        begin(g, "events")
        view = status(g)
    for _ in range(max_items):
        b = view["state"]["batch"]
        eligible = [x for x in view["pending"] if x["status"] == "eligible" and
                    x["request"]["kind"] == b["mode"]]
        if not eligible:
            break
        append(g, eligible[0]["ref"])
        view = status(g)
        if b["mode"] == "full":
            break
    if seal_when_ready and view["state"]["batch"]["items"]:
        seal(g)
        view = status(g)
    return view


def parser():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", default=".")
    p.add_argument("--remote", default="origin")
    sub = p.add_subparsers(dest="cmd", required=True)
    a = sub.add_parser("request", help="create immutable inbox envelope; optional create-only push")
    a.add_argument("--actor", required=True, choices=sorted(ACTORS))
    a.add_argument("--kind", required=True, choices=sorted(KINDS))
    a.add_argument("--base", required=True); a.add_argument("--target", required=True)
    a.add_argument("--note", required=True); a.add_argument("--slot")
    a.add_argument("--supersedes"); a.add_argument("--push", action="store_true")
    a.add_argument("--scope-approval", help="exact published scope-approval ref")
    a.add_argument("--scope-envelope", help="exact approval envelope commit")
    a.add_argument("--scope-author", choices=sorted(ACTORS), action="append", default=[],
                   help="submitter declaration: repeat for every scope contributor, including submitter")
    a = sub.add_parser("approve-scope", help="independent reviewer submits exact governed-data review")
    a.add_argument("--reviewer", choices=sorted(ACTORS), required=True)
    a.add_argument("--author", choices=sorted(ACTORS), required=True)
    a.add_argument("--coauthor", choices=sorted(ACTORS), action="append", default=[],
                   help="confirm each additional contributor declared by the submitter")
    a.add_argument("--base", required=True); a.add_argument("--target", required=True)
    a.add_argument("--report", required=True); a.add_argument("--push", action="store_true")
    sub.add_parser("status")
    a = sub.add_parser("begin"); a.add_argument("--mode", required=True, choices=sorted(MODES)); a.add_argument("--intent")
    a = sub.add_parser("append"); a.add_argument("ref")
    a = sub.add_parser("collect"); a.add_argument("--max-items", type=int, default=16); a.add_argument("--seal", action="store_true")
    sub.add_parser("seal")
    a = sub.add_parser("pause"); a.add_argument("--reason", required=True)
    a = sub.add_parser("resume"); a.add_argument("--expected-main", required=True); a.add_argument("--review-note", required=True); a.add_argument("--manifest")
    a = sub.add_parser("check-maintenance"); a.add_argument("--manifest", required=True)
    a = sub.add_parser("abort"); a.add_argument("--reason", required=True)
    a = sub.add_parser("publish"); a.add_argument("--log", required=True); a.add_argument("--review-note", required=True)
    a = sub.add_parser("reconcile"); a.add_argument("--target", required=True); a.add_argument("--receipt", required=True)
    return p


def main():
    require(not sys.flags.optimize, "Python optimization forbidden")
    a = parser().parse_args()
    g = Git(a.repo, a.remote)
    if a.cmd == "request":
        require(bool(a.scope_approval) == bool(a.scope_envelope), "scope approval requires ref and exact envelope")
        approval = {"ref":a.scope_approval,"envelope":a.scope_envelope} if a.scope_approval else None
        result = make_request(g, a.actor, a.kind, a.base, a.target, a.note,
                              a.slot, a.supersedes, a.push, approval, sorted(a.scope_author))
    elif a.cmd == "approve-scope":
        result = approve_scope(g, a.reviewer, a.author, a.base, a.target,
                               Path(a.report).read_bytes(), a.coauthor, a.push)
    elif a.cmd == "status": result = status(g)
    elif a.cmd == "begin": result = begin(g, a.mode, a.intent)
    elif a.cmd == "append": result = append(g, a.ref)
    elif a.cmd == "collect": result = collect(g,a.max_items,a.seal)
    elif a.cmd == "seal": result = seal(g)
    elif a.cmd == "pause": result = pause(g, a.reason)
    elif a.cmd == "resume": result = resume(g, a.expected_main, a.review_note, a.manifest)
    elif a.cmd == "check-maintenance": result = check_maintenance(g, a.manifest)
    elif a.cmd == "abort": result = abort(g, a.reason)
    elif a.cmd == "publish": result = publish(g, a.log, a.review_note)
    elif a.cmd == "reconcile": result = reconcile_publication(g, a.target, a.receipt)
    else: raise QueueError("unknown command")
    print(json.dumps(result, indent=2, sort_keys=True, ensure_ascii=False))


if __name__ == "__main__":
    try: main()
    except (QueueError, OSError, ValueError, TypeError, KeyError) as e:
        print("CNNA_QUEUE_STOP: " + str(e), file=sys.stderr)
        sys.exit(1)
