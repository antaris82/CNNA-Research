import base64, hashlib, json, sqlite3, subprocess, sys, tempfile
from pathlib import Path
import publication_queue as queue

BASE = "9e24c8244659e2ff90f252981bcb2acbc7e7a934"
TARGET = "642ea00c7643ff083c7f0598c6051dc0a19ead56"
TREE = "f86e2e3c484010de368e64f3b47e8646616612bd"
VALIDATOR = "90fa934aa500d924e0065263c6071ab54c28c1aa"
OLD = "c900f340e3e2485b8b7bc308c14e0ee7"
OLD_ENV = "f328eae1eb1b1d18f36fcf5f4e78d6d05c13cf5f"
OLD_BASE = "5b802a7139f74ab4327a07d8a30349e1a81c14ee"
OLD_TARGET = "c353f6ee9eb05b7560ea18b7af39ccc164efc788"
TASK = "CR-chatgpt-0b25114c288743cb8e069f09fec94356"
CLAIM = "72959abf512d4fa8854b0b30c6661a2d"
DIR = "candidates/" + TASK + "/" + CLAIM
ROOT = Path.cwd()
def require(ok, message):
    if not ok:
        raise RuntimeError(message)
def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()
def raw(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)
require(git("rev-parse","HEAD")==BASE, "wrong base")
require(git("rev-parse",TARGET+"^{tree}")==TREE, "wrong tree")
require(git("rev-list","--parents","-n","1",TARGET).split()==[TARGET,BASE], "wrong parent")
require(git("rev-parse",BASE+":knowledge/validate_event_publication.py")==VALIDATOR, "wrong validator")
require(git("rev-parse",TARGET+":knowledge/validate_event_publication.py")==VALIDATOR, "validator changed")
require(git("rev-parse","--is-shallow-repository")=="false", "shallow checkout")
subprocess.run(["git","fsck","--full","--strict"],cwd=ROOT,check=True)
g=queue.Git(ROOT)
old_changes=g.changes(OLD_BASE,OLD_TARGET)
new_changes=g.changes(BASE,TARGET)
require(old_changes==new_changes and len(new_changes)==12,"changed original checkpoint footprint")
require(all(g.file(OLD_TARGET,p)==g.file(TARGET,p) for p,_,_,_ in new_changes),"checkpoint bytes changed")
with sqlite3.connect(ROOT/"knowledge/RESEARCH.sqlite") as db:
    row=db.execute("SELECT status,claim_id,assignee FROM _review_changes WHERE id=?",(TASK,)).fetchone()
require(row==("in_progress",CLAIM,"chatgpt"),"original claim is not active")
print("CNNA_REFRESH_ORIGINAL_BINDINGS",json.dumps({"files":12,"claim":CLAIM,"task":TASK,"old_target":OLD_TARGET,"base":BASE,"target":TARGET}),flush=True)
with tempfile.TemporaryDirectory(prefix="cnna-refresh-") as directory:
    worktree=Path(directory)/"target"
    subprocess.run(["git","worktree","add","--detach",str(worktree),TARGET],cwd=ROOT,check=True)
    try:
        p=subprocess.run([sys.executable,"-E","-s","-B","knowledge/validate_event_publication.py","check","--base",BASE,"--target",TARGET],cwd=worktree,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(p.stdout.decode("utf-8"),end="",flush=True)
        print("CNNA_AUTHOR_GATE_LOG_SHA256",hashlib.sha256(p.stdout).hexdigest(),flush=True)
        print("CNNA_AUTHOR_GATE_LOG_BASE64",base64.b64encode(p.stdout).decode("ascii"),flush=True)
        print("CNNA_AUTHOR_GATE_EXIT",p.returncode,"VALIDATOR",VALIDATOR,flush=True)
        require(p.returncode==0,"exact gate failed")
        markers=[json.loads(x.split("CNNA_EVENT_PUBLICATION ",1)[1]) for x in p.stdout.decode().splitlines() if x.startswith("CNNA_EVENT_PUBLICATION ")]
        require(len(markers)==1,"missing gate marker")
        m=markers[0]
        require(m["base"]==BASE and m["target"]==TARGET and m["tree"]==TREE and m["status"]=="EVENT_ONLY_PASS" and m["events"]==1 and m["candidates"]==[DIR] and m["hold"] is False,"wrong marker")
        with sqlite3.connect(worktree/"knowledge/RESEARCH.sqlite") as db:
            row=db.execute("SELECT status,claim_id,assignee FROM _review_changes WHERE id=?",(TASK,)).fetchone()
        require(row==("in_progress",CLAIM,"chatgpt"),"claim changed")
    finally:
        subprocess.run(["git","worktree","remove","--force",str(worktree)],cwd=ROOT,check=True)
view=queue.status(g)
print("CNNA_REFRESH_QUEUE",json.dumps({"main":view["main"],"control":view["control"],"generation":view["state"]["generation"],"phase":view["state"]["phase"],"pending":[{"ref":x["ref"],"status":x["status"],"request":x.get("request")} for x in view["pending"]]},sort_keys=True),flush=True)
if view["main"]==BASE and view["state"]["phase"]=="idle":
    refs=g.snapshot()
    require(refs[queue.MAIN]==BASE and refs[queue.CONTROL]==view["control"],"snapshot changed")
    queue.activate_check(g,refs)
    state=queue.state_at(g,refs)
    old_ref=queue.INBOX+"chatgpt/"+OLD
    require(refs.get(old_ref)==OLD_ENV and old_ref not in queue.used_refs(state),"old ticket consumed or changed")
    old_req,env=queue.get_request(g,refs,old_ref)
    require(old_req["base"]==OLD_BASE and old_req["target"]==OLD_TARGET and old_req["actor"]=="chatgpt" and old_req["kind"]=="events","wrong predecessor")
    other=[x for x in view["pending"] if x.get("request") and x["ref"]!=old_ref and x["status"] in {"eligible","ready_full","awaiting_slot"}]
    own=[x for x in view["pending"] if x.get("request") and x["ref"]!=old_ref and x["request"]["actor"]=="chatgpt" and x["status"]!="superseded_pending_audit"]
    if not other and not own:
        # Local envelope only; no remote write and no new reservation.
        subprocess.run(["git","config","--local","user.name","ChatGPT"],cwd=ROOT,check=True)
        subprocess.run(["git","config","--local","user.email","noreply@openai.com"],cwd=ROOT,check=True)
        out=raw("status","--porcelain")
        require(git("rev-parse","HEAD")==BASE,"checkout changed")
        req=json.loads(subprocess.check_output([sys.executable,"-E","-s","-B","knowledge/publication_queue.py","request","--actor","chatgpt","--kind","events","--base",BASE,"--target",TARGET,"--supersedes",OLD,"--note","Exact byte-preserving refresh of own open checkpoint c900f340; same published claim, no new reservation, proof decision or closure."],cwd=ROOT,text=True))
        require(req["published_to_inbox"] is False,"unexpected remote write")
        queue.valid_request(req["request"],req["ref"],req["envelope"],g)
        chain=queue.replacement_chain(g,{**refs,req["ref"]:req["envelope"]},state,req["ref"],req["request"])
        require(len(chain)==1 and chain[0]["ref"]==old_ref,"wrong replacement chain")
        metadata=g.file(req["envelope"],queue.REQUEST)
        print("CNNA_REFRESH_LOCAL_ENVELOPE",json.dumps(req,sort_keys=True),flush=True)
        print("CNNA_REFRESH_ENVELOPE_METADATA_BASE64",base64.b64encode(metadata).decode("ascii"),flush=True)
        print("CNNA_REFRESH_ENVELOPE_METADATA_SHA256",hashlib.sha256(metadata).hexdigest(),flush=True)
        print("CNNA_REFRESH_ENVELOPE_TREE",git("rev-parse",req["envelope"]+"^{tree}"),flush=True)
    else:
        print("CNNA_REFRESH_ENVELOPE_BLOCKED other runnable or own pending requests; no composition of open checkpoint",flush=True)
else:
    print("CNNA_REFRESH_ENVELOPE_BLOCKED live base or phase changed",flush=True)
print("CNNA_REFRESH_VALIDATION_FINISHED NO INBOX OR PUBLICATION",flush=True)
