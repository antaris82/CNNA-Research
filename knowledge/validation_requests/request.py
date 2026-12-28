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

BASE = "cd0e9bb816c0ec40b4c811cec1692c934b9601a6"
TARGET = "35e0d5f57b868451fb21e3639692d8c9a2a057d4"
TREE = "64f19fd1887d8aad3ae9732c21821f91aa9ab14c"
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
OLD_BASE = "011c2518a4305113774450db6ae433af583ba681"
OLD_TARGET = "c7ff587cbbf63efcff48ce913aba800285efe535"
g = queue.Git(ROOT)
old_changes = g.changes(OLD_BASE, OLD_TARGET)
new_changes = g.changes(BASE, TARGET)
require(old_changes == new_changes and len(new_changes) == 6, "original footprint changed")
require(all(g.file(OLD_TARGET, p) == g.file(TARGET, p) for p, _, _, _ in new_changes), "original event bytes changed")
for path, _, _, _ in new_changes:
    event = json.loads(g.file(TARGET, path))
    require(event["actor"] == "chatgpt" and event["state"] == "resolved_pending_review" and event["change_id"] in IDS, "incorrect event")
    receipt = g.file(BASE, event["integration_receipt"])
    require(hashlib.sha256(receipt).hexdigest() == event["resolution_revision"], "receipt digest changed")
    require(receipt == g.file(OLD_BASE, event["integration_receipt"]), "original receipt changed")
    acceptance = "knowledge/events/claude/" + event["previous"] + ".json"
    require(g.file(BASE, acceptance) == g.file(OLD_BASE, acceptance), "acceptance changed")
print("CNNA_REFRESH_ORIGINAL_BINDINGS", json.dumps({"files": 6, "base": BASE, "target": TARGET, "old_target": OLD_TARGET}), flush=True)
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
    queue.activate_check(g, refs)
    incoming={"kind":"events","base":BASE,"target":TARGET}
    compatible = True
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
                compatible = False
            print("CNNA_AUTHOR_COMPOSITION",i["ref"],direction,result,flush=True)
    if compatible and not any(i.get("request", {}).get("actor") == "chatgpt" and i["status"] != "superseded_pending_audit" or i["status"] == "ready_full" for i in view["pending"] if i.get("request")):
        subprocess.run(["git","config","--local","user.name","ChatGPT"],cwd=ROOT,check=True)
        subprocess.run(["git","config","--local","user.email","noreply@openai.com"],cwd=ROOT,check=True)
        req = json.loads(subprocess.check_output([sys.executable,"-E","-s","-B","knowledge/publication_queue.py","request","--actor","chatgpt","--kind","events","--base",BASE,"--target",TARGET,"--note","Six original migration 0029 integrator events CL-301–306, exact byte-preserving refresh from c7ff587c, no self-verification or closure."],cwd=ROOT,text=True))
        require(req["published_to_inbox"] is False,"unexpected remote write")
        queue.valid_request(req["request"],req["ref"],req["envelope"],g)
        metadata=g.file(req["envelope"],queue.REQUEST)
        print("CNNA_REFRESH_LOCAL_ENVELOPE",json.dumps(req,sort_keys=True),flush=True)
        print("CNNA_REFRESH_ENVELOPE_METADATA_BASE64",base64.b64encode(metadata).decode("ascii"),flush=True)
        print("CNNA_REFRESH_ENVELOPE_METADATA_SHA256",hashlib.sha256(metadata).hexdigest(),flush=True)
        print("CNNA_REFRESH_ENVELOPE_TREE",git("rev-parse",req["envelope"]+"^{tree}"),flush=True)
    else:
        print("CNNA_REFRESH_ENVELOPE_BLOCKED",flush=True)
else:
    print("CNNA_AUTHOR_COMPOSITION_BLOCKED live main advanced or phase not idle",flush=True)
print("CNNA_EXACT_GATE_VALIDATION_FINISHED; NO INBOX OR PUBLICATION",flush=True)
