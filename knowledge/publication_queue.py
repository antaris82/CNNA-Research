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
import sys
import tempfile
import uuid

MAIN = "refs/heads/main"
CONTROL = "refs/heads/publication/control"
INBOX = "refs/heads/publication/inbox/"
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

    def commit_files(self, parent, files, message):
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
            return self.text(*args, data=(message + "\n").encode())

    def remote_refs(self):
        raw = self.text("ls-remote", "--refs", self.remote, MAIN, CONTROL, INBOX + "*")
        out = {}
        for line in raw.splitlines():
            oid, ref = line.split("\t")
            require(SHA.fullmatch(oid) and (ref in {MAIN, CONTROL} or REF.fullmatch(ref)),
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
        p = self.run("push", "--atomic", f"--force-with-lease={MAIN}:{base}",
                     f"--force-with-lease={CONTROL}:{old_control}", self.remote,
                     f"{target}:{MAIN}", f"{new_control}:{CONTROL}", check=False)
        after = self.remote_refs()
        require(after[MAIN] == target and after.get(CONTROL) == new_control,
                f"atomic publication not confirmed (push exit {p.returncode}); "
                "inspect both refs, never retry a stale gate")
        return after


def valid_request(x, ref, envelope, g):
    keys = {"schema", "actor", "ticket", "kind", "created_utc", "base", "target",
            "slot", "supersedes", "note"}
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
    require((x["kind"] == "full") == (x["slot"] is not None),
            "full proposal requires exact granted slot; other requests cannot name a slot")
    g.exact(x["base"]); g.exact(x["target"])
    require(g.parents(envelope) == [x["target"]], "request envelope parent is not its target")
    require(g.changes(x["target"], envelope) == [(REQUEST, "000000", "100644", "A")],
            "request envelope must add exactly its metadata file")
    if x["kind"] == "full_intent":
        require(x["base"] == x["target"], "intent must not contain a proposal")
    else:
        require(x["base"] != x["target"] and g.ancestor(x["base"], x["target"]),
                "proposal must advance exact base")
        check_proposal(g, x)
    return x


def check_proposal(g, x):
    """Additional queue-side author/path and linear-chain checks, NOT a production gate."""
    base, target, actor = x["base"], x["target"], x["actor"]
    commits = g.text("rev-list", "--reverse", f"{base}..{target}").splitlines()
    parent = base
    for c in commits:
        require(g.parents(c) == [parent], "proposal must be a linear sequence of direct children")
        changes = g.changes(parent, c)
        require(changes, "empty proposal commit")
        for path, oldmode, newmode, status in changes:
            require(path != REQUEST and path != HOLD, "envelope/hold cannot enter normal train")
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
            if x["kind"] == "events":
                claim = CLAIM.fullmatch(path)
                require(m or claim, "non-reduced path in events request")
                if claim:
                    require(status in {"A", "M", "D"} and
                            (newmode == "100644" or status == "D" and oldmode == "100644"),
                            "invalid candidate mode or change")
                    # The actual active/immutable claim is additionally checked by production replay.
                    reservation = f"knowledge/events/{actor}/{claim[2]}.json"
                    require(g.has(parent, reservation), "candidate not reserved by request actor")
                    e = read_json(g.file(parent, reservation), reservation)
                    require(e.get("actor") == actor and e.get("state") == "in_progress" and
                            e.get("change_id") == claim[1] and e.get("id") == claim[2],
                            "candidate reservation does not match request actor/task")
        parent = c
    require(parent == target, "proposal target mismatch")


def make_request(g, actor, kind, base, target, note, slot=None, supersedes=None, push=False):
    g.exact(base); g.exact(target)
    require(not g.has(target, REQUEST), "reserved envelope filename already present")
    x = {"schema": 1,"actor": actor,"ticket": uuid.uuid4().hex,"kind": kind,
         "created_utc": utc(),"base": base,"target": target,"slot": slot,
         "supersedes": supersedes,"note": note}
    ref = INBOX + actor + "/" + x["ticket"]
    env = g.commit_files(target, {REQUEST: encode(x)}, "CNNA queue request " + x["ticket"])
    valid_request(x, ref, env, g)
    if push:
        g.cas(ref, None, env)
    return {"ref": ref, "envelope": env, "request": x, "published_to_inbox": push}


def get_request(g, refs, ref):
    require(REF.fullmatch(ref) and ref in refs, "request is not an immutable published inbox ref")
    env = refs[ref]
    x = read_json(g.file(env, REQUEST), ref)
    valid_request(x, ref, env, g)
    return x, env


def empty_state():
    return {"schema": 1, "generation": 0, "phase": "idle", "batch": None, "history": []}


def state_at(g, refs):
    if CONTROL not in refs:
        return empty_state()
    x = read_json(g.file(refs[CONTROL], STATE), CONTROL)
    require(isinstance(x, dict) and set(x) == set(empty_state()) and x["schema"] == 1 and
            type(x["generation"]) is int and x["generation"] > 0 and
            x["phase"] in {"idle", "collecting", "sealed"} and isinstance(x["history"], list),
            "invalid control state")
    require((x["phase"] == "idle") == (x["batch"] is None), "invalid active batch state")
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
            require(set(item) == {"ref", "envelope", "actor", "kind", "base", "target"} and
                    item["base"] == tip and item["actor"] in ACTORS, "broken train item")
            g.exact(item["envelope"]); g.exact(item["target"])
            tip = item["target"]
        require(tip == b["tip"], "train tip differs from items")
    return x


def activate_check(g, refs):
    require(g.has(refs[MAIN], POLICY), "publication queue has not been activated on canonical main")
    p = read_json(g.file(refs[MAIN], POLICY), POLICY)
    require(p == POLICY_ACTIVE and type(p["schema"]) is int,
            "publication queue is draft/inactive; no coordinator transition")
    require(not g.has(refs[MAIN], HOLD), "genuine publication hold; use separate hold/repair procedure")


def advance(g, refs, s, message, extra=None, push=True):
    s["generation"] += 1
    files = {STATE: encode(s), **(extra or {})}
    target = g.commit_files(refs.get(CONTROL), files, "CNNA queue: " + message)
    if push:
        g.cas(CONTROL, refs.get(CONTROL), target)
    return target


def used_refs(s):
    out = set()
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


def begin(g, mode, intent_ref=None):
    refs = g.snapshot()
    activate_check(g, refs)
    s = state_at(g, refs)
    require(s["phase"] == "idle" and mode in MODES, "publication window already active or bad mode")
    require((mode == "full") == bool(intent_ref), "full window requires one published full intent")
    intent = None
    if intent_ref:
        require(intent_ref not in used_refs(s), "full intent already consumed")
        x, env = get_request(g, refs, intent_ref)
        require(x["kind"] == "full_intent", "not a full intent")
        intent = {"ref": intent_ref, "envelope": env, "actor": x["actor"], "ticket": x["ticket"]}
    s["phase"] = "collecting"
    s["batch"] = {"id": uuid.uuid4().hex,"mode": mode,"base": refs[MAIN],"tip": refs[MAIN],
                  "intent": intent,"items": [],"created_utc": utc()}
    advance(g, refs, s, "open publication window")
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
                    x["slot"] == b["id"], "full item does not match frozen grant")
        check_published_claims(g, x, b["base"])
    if b["intent"]:
        i = b["intent"]
        x, env = get_request(g, refs, i["ref"])
        require(env == i["envelope"] and x["kind"] == "full_intent" and
                x["actor"] == i["actor"] and x["ticket"] == i["ticket"], "intent changed")
    return b


def append(g, ref):
    refs = g.snapshot()
    s = state_at(g, refs)
    b = validate_frozen(g, refs, s, "collecting")
    require(ref not in used_refs(s), "inbox request already staged or published")
    x, env = get_request(g, refs, ref)
    if b["mode"] == "full":
        require(not b["items"] and x["kind"] == "full" and
                x["actor"] == b["intent"]["actor"] and x["slot"] == b["id"],
                "full slot only accepts one exact proposal from its granted author")
    else:
        require(x["kind"] == "events", "event train only accepts reduced-tier requests")
    require(x["base"] == b["tip"],
            "NEEDS_REFRESH: original author must regenerate on the exact train tip; no automatic rebase")
    check_published_claims(g, x, b["base"])
    if x["supersedes"]:
        superseded = INBOX + x["actor"] + "/" + x["supersedes"]
        require(superseded in refs and superseded not in used_refs(s),
                "superseded request must be an unconsumed request of the same actor")
    b["items"].append({"ref": ref, "envelope": env,
                       **{k: x[k] for k in ("actor","kind","base","target")}})
    b["tip"] = x["target"]
    advance(g, refs, s, "append exact authored proposal")
    return s


def seal(g):
    refs = g.snapshot()
    s = state_at(g, refs)
    b = validate_frozen(g, refs, s, "collecting")
    require(b["items"] and b["tip"] != b["base"], "cannot seal an empty window")
    s["phase"] = "sealed"
    advance(g, refs, s, "seal exact train")
    return s


def abort(g, reason):
    require(isinstance(reason, str) and reason.strip(), "abort reason required")
    refs = g.snapshot()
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
               "review_note": review_note, "utc": utc()}
    s["history"].append(receipt)
    s["phase"], s["batch"] = "idle", None
    new_ctl = advance(g, refs, s, "publish validated window",
                      {f"gates/{b['id']}.log": log}, push=False)
    g.atomic_publish(refs[CONTROL], new_ctl, b["base"], b["tip"])
    return {"main": b["tip"], "control": new_ctl, "batch": b["id"], "gate": data,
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
            if x["kind"] == "full_intent":
                label = "awaiting_slot"
            elif x["kind"] == "full":
                b = s["batch"]
                label = ("eligible" if s["phase"] == "collecting" and b["mode"] == "full" and
                         b["intent"]["actor"] == x["actor"] and b["id"] == x["slot"]
                         and x["base"] == tip and not b["items"] else "needs_grant_or_refresh")
            else:
                label = "eligible" if x["base"] == tip and (
                    s["phase"] == "idle" or s["phase"] == "collecting" and s["batch"]["mode"] == "events"
                ) else "queued_or_needs_refresh"
            pending.append({"ref":ref,"envelope":env,"status":label,"request":x})
        except (QueueError, KeyError, TypeError, ValueError) as e:
            pending.append({"ref":ref,"envelope":env,"status":"invalid","reason":str(e)})
    superseded = {INBOX + i["request"]["actor"] + "/" + i["request"]["supersedes"]
                  for i in pending if i.get("request", {}).get("supersedes")}
    for i in pending:
        if i["ref"] in superseded and i["status"] != "invalid":
            i["status"] = "superseded_pending_audit"
    pending.sort(key=lambda i: (i.get("request", {}).get("created_utc", ""), i["ref"]))
    return {"main":refs[MAIN],"control":refs.get(CONTROL),"state":s,"pending":pending}



def collect(g, max_items=16, seal_when_ready=False):
    """One bounded coordinator pass, never publishes main or invents an author decision.

    Full grants precede preparation; alternate with available event batches after a
    successful full window. Within a class created_utc/ref order is advisory.
    """
    require(type(max_items) is int and 1 <= max_items <= 256, "max_items must be 1..256")
    view = status(g)
    s = view["state"]
    if s["phase"] == "sealed":
        return view
    if s["phase"] == "idle":
        intents = [x for x in view["pending"] if x["status"] == "awaiting_slot"]
        events = [x for x in view["pending"] if x["status"] == "eligible" and
                  x["request"]["kind"] == "events"]
        done = [x for x in s["history"] if x.get("outcome") == "published"]
        prefer_events = bool(done and done[-1]["batch"]["mode"] == "full" and events)
        if intents and not prefer_events:
            begin(g, "full", intents[0]["ref"])
            return status(g)  # grant first; the author must now prepare on the frozen base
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
    sub.add_parser("status")
    a = sub.add_parser("begin"); a.add_argument("--mode", required=True, choices=sorted(MODES)); a.add_argument("--intent")
    a = sub.add_parser("append"); a.add_argument("ref")
    a = sub.add_parser("collect"); a.add_argument("--max-items", type=int, default=16); a.add_argument("--seal", action="store_true")
    sub.add_parser("seal")
    a = sub.add_parser("abort"); a.add_argument("--reason", required=True)
    a = sub.add_parser("publish"); a.add_argument("--log", required=True); a.add_argument("--review-note", required=True)
    return p


def main():
    require(not sys.flags.optimize, "Python optimization forbidden")
    a = parser().parse_args()
    g = Git(a.repo, a.remote)
    if a.cmd == "request":
        result = make_request(g, a.actor, a.kind, a.base, a.target, a.note,
                              a.slot, a.supersedes, a.push)
    elif a.cmd == "status": result = status(g)
    elif a.cmd == "begin": result = begin(g, a.mode, a.intent)
    elif a.cmd == "append": result = append(g, a.ref)
    elif a.cmd == "collect": result = collect(g,a.max_items,a.seal)
    elif a.cmd == "seal": result = seal(g)
    elif a.cmd == "abort": result = abort(g, a.reason)
    elif a.cmd == "publish": result = publish(g, a.log, a.review_note)
    else: raise QueueError("unknown command")
    print(json.dumps(result, indent=2, sort_keys=True, ensure_ascii=False))


if __name__ == "__main__":
    try: main()
    except (QueueError, OSError, ValueError, TypeError, KeyError) as e:
        print("CNNA_QUEUE_STOP: " + str(e), file=sys.stderr)
        sys.exit(1)
