import base64
import hashlib
import json
import os
from pathlib import Path
import sqlite3
import subprocess
import sys
import tempfile

import publication_queue as queue

BASE = "011c2518a4305113774450db6ae433af583ba681"
TARGET = "c7ff587cbbf63efcff48ce913aba800285efe535"
TREE = "ed6240818ec0d4e8ca11c5a7dc1a6a51586d790f"
VALIDATOR = "90fa934aa500d924e0065263c6071ab54c28c1aa"
IDS = {"CL-301", "CL-302", "CL-303", "CL-304", "CL-305", "CL-306"}
ROOT = Path.cwd()

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()

require(git("rev-parse", "HEAD") == BASE, "wrong base")
require(git("rev-parse", TARGET + "^{commit}") == TARGET, "missing original target")
require(git("rev-parse", TARGET + "^{tree}") == TREE, "wrong tree")
require(git("rev-list", "--parents", "-n", "1", TARGET).split() == [TARGET, BASE], "wrong parent")
require(git("rev-parse", BASE + ":knowledge/validate_event_publication.py") == VALIDATOR, "wrong validator")
require(git("rev-parse", TARGET + ":knowledge/validate_event_publication.py") == VALIDATOR, "validator changed")
require(git("rev-parse", "--is-shallow-repository") == "false", "shallow")
subprocess.run(["git", "fsck", "--full", "--strict"], cwd=ROOT, check=True)
with sqlite3.connect(ROOT / "knowledge/RESEARCH.sqlite") as db:
    states = {i:s for i,s in db.execute("SELECT id,status FROM _review_changes") if i in IDS}
require(states == dict.fromkeys(IDS, "candidate_accepted"), "base candidate state mismatch")
with tempfile.TemporaryDirectory(prefix="cnna-exact-event-") as directory:
    worktree = Path(directory) / "target"
    subprocess.run(["git","worktree","add","--detach",str(worktree),TARGET], cwd=ROOT, check=True)
    try:
        p = subprocess.run([sys.executable,"-E","-s","-B","knowledge/validate_event_publication.py","check","--base",BASE,"--target",TARGET], cwd=worktree, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(p.stdout.decode("utf-8"), end="", flush=True)
        print("CNNA_AUTHOR_GATE_LOG_SHA256", hashlib.sha256(p.stdout).hexdigest(), flush=True)
        print("CNNA_AUTHOR_GATE_LOG_BASE64", base64.b64encode(p.stdout).decode("ascii"), flush=True)
        print("CNNA_AUTHOR_GATE_EXIT", p.returncode, "VALIDATOR", VALIDATOR, flush=True)
        require(p.returncode == 0, "exact author gate failed")
        markers = [json.loads(x.split("CNNA_EVENT_PUBLICATION ",1)[1]) for x in p.stdout.decode().splitlines() if x.startswith("CNNA_EVENT_PUBLICATION ")]
        require(len(markers) == 1, "missing gate marker")
        m=markers[0]
        require(m["base"] == BASE and m["target"] == TARGET and m["tree"] == TREE and m["status"] == "EVENT_ONLY_PASS" and m["events"] == 6 and m["hold"] is False, "gate binding mismatch")
        with sqlite3.connect(worktree / "knowledge/RESEARCH.sqlite") as db:
            states = {i:s for i,s in db.execute("SELECT id,status FROM _review_changes") if i in IDS}
        require(states == dict.fromkeys(IDS, "resolved_pending_review"), "target projection mismatch")
        print("CNNA_AUTHOR_TARGET_STATES",json.dumps(states,sort_keys=True),flush=True)
    finally:
        subprocess.run(["git","worktree","remove","--force",str(worktree)], cwd=ROOT, check=True)

# Read-only actual queue snapshot, no inbox write or coordinator operation.
g=queue.Git(ROOT)
view=queue.status(g)
print("CNNA_AUTHOR_QUEUE",json.dumps({"main":view["main"],"control":view["control"],"phase":view["state"]["phase"],"generation":view["state"]["generation"],"pending":[{"ref":i["ref"],"status":i["status"],"request":i.get("request")} for i in view["pending"]]},sort_keys=True),flush=True)
if view["main"] == BASE and view["state"]["phase"] == "idle":
    refs=g.snapshot()
    require(refs[queue.MAIN] == view["main"] and refs[queue.CONTROL] == view["control"],"unstable queue snapshot")
    incoming={"kind":"events","base":BASE,"target":TARGET}
    for i in view["pending"]:
        x=i.get("request")
        if not x or x["kind"] != "events" or (x["actor"] != "chatgpt" and i["status"] != "eligible"):
            continue
        for direction,request,tip in [("incoming_after_pending",incoming,x["target"]),("pending_after_incoming",x,TARGET)]:
            try:
                queue.composition_allowed(g,request,tip,refs)
                result="PASS"
            except queue.QueueError as e:
                result="BLOCKED: "+str(e)
            print("CNNA_AUTHOR_COMPOSITION",i["ref"],direction,result,flush=True)
else:
    print("CNNA_AUTHOR_COMPOSITION_BLOCKED live main advanced or phase not idle",flush=True)
print("CNNA_EXACT_GATE_VALIDATION_FINISHED; NO INBOX OR PUBLICATION",flush=True)
