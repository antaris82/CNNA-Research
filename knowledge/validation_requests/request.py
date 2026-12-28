import base64
import hashlib
import json
from pathlib import Path
import sqlite3
import subprocess
import sys
import tempfile
import publication_queue as queue

BASE = "8114cd16b412a8765976fc8ab899836e722eaa7e"
SOURCE = "efde23229c292a02480e2153d3afc4156df8569e"
TARGET = "a289477c3bd955d13f2642bae9fb41fff3df646c"
TREE = "0c0247f445e3712a1581efc96f6efcfc9852c8b1"
CONTROL = "86f4b6275d1767ecc28cc4a1962e6ee44dfa1a93"
VALIDATOR = "ddc260250a8e3de6dc8d275b2137efa5beaeb9b4"
IDS = {"CL-"+str(i) for i in range(334,363)}
ROOT = Path.cwd()

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()

def live():
    g = queue.Git(ROOT)
    view = queue.status(g)
    refs = g.snapshot()
    require(refs[queue.MAIN] == view["main"] and refs[queue.CONTROL] == view["control"], "unstable queue")
    queue.activate_check(g, refs)
    print("CNNA_AUTHOR_QUEUE", json.dumps({"main":view["main"],"control":view["control"],"generation":view["state"]["generation"],"phase":view["state"]["phase"],"pending":view["pending"],"inbox_refs":{k:v for k,v in refs.items() if k.startswith(queue.INBOX)}},sort_keys=True),flush=True)
    require(view["main"] == BASE and view["control"] == CONTROL and view["state"]["phase"] == "idle" and view["state"]["pause"] is None, "canonical basis or control changed")
    require(not any(i["status"] in {"ready_full","awaiting_slot"} or (i.get("request",{}).get("actor")=="chatgpt" and i["status"]!="superseded_pending_audit") for i in view["pending"]), "competing full or own pending request")
    return g

require(git("rev-parse","HEAD")==BASE,"wrong base")
require(git("rev-parse","--is-shallow-repository")=="false","shallow")
require(git("rev-parse",TARGET+"^{tree}")==TREE,"wrong target tree")
require(git("rev-list","--parents","-n","1",SOURCE).split()==[SOURCE,BASE],"wrong source parent")
require(git("rev-list","--parents","-n","1",TARGET).split()==[TARGET,SOURCE],"wrong receipt parent")
for ref in (BASE,TARGET):
    require(git("rev-parse",ref+":knowledge/validate_publication.py")==VALIDATOR,"validator changed")
g=live()
docs=g.changes(BASE,SOURCE)
receipts=g.changes(SOURCE,TARGET)
require(len(docs)==29 and all(p.startswith("knowledge/reports/") and status=="A" and new=="100644" for p,old,new,status in docs),"unexpected source changes")
require(len(receipts)==145 and all(p.startswith("knowledge/integrations/") and status=="A" and new=="100644" for p,old,new,status in receipts),"unexpected receipt changes")
with sqlite3.connect(ROOT/"knowledge/RESEARCH.sqlite") as db:
    states={i:s for i,s in db.execute("SELECT id,status FROM _review_changes") if i in IDS}
require(states==dict.fromkeys(IDS,"candidate_accepted"),"candidate state mismatch")
print("CNNA_GLOSSARY_FULL_START",BASE,TARGET,TREE,VALIDATOR,flush=True)
with tempfile.TemporaryDirectory(prefix="cnna-full-glossary-") as directory:
    worktree=Path(directory)/"target"
    log=Path(directory)/"gate.log"
    subprocess.run(["git","worktree","add","--detach",str(worktree),TARGET],cwd=ROOT,check=True)
    try:
        with log.open("wb") as out:
            p=subprocess.run([sys.executable,"-E","-s","-B","knowledge/validate_publication.py","--base",BASE,"--target",TARGET],cwd=worktree,stdout=out,stderr=subprocess.STDOUT)
        raw=log.read_bytes()
        print(raw.decode("utf-8"),end="",flush=True)
        print("CNNA_AUTHOR_GATE_LOG_SHA256",hashlib.sha256(raw).hexdigest(),flush=True)
        b64=base64.b64encode(raw).decode("ascii")
        parts=[b64[i:i+48000] for i in range(0,len(b64),48000)]
        for i,part in enumerate(parts):
            print("CNNA_AUTHOR_GATE_LOG_PART",i,len(parts),part,flush=True)
        print("CNNA_AUTHOR_GATE_EXIT",p.returncode,"VALIDATOR",VALIDATOR,flush=True)
        require(p.returncode==0,"exact full gate failed")
        markers=[json.loads(line.split("CNNA_LOCAL_PUBLICATION ",1)[1]) for line in raw.decode().splitlines() if line.startswith("CNNA_LOCAL_PUBLICATION ")]
        require(len(markers)==1,"missing gate marker")
        m=markers[0]
        require(m["base"]==BASE and m["target"]==TARGET and m["tree"]==TREE and m["status"]=="STATIC_PASS_ONLY","gate binding mismatch")
    finally:
        subprocess.run(["git","worktree","remove","--force",str(worktree)],cwd=ROOT,check=True)
g=live()
subprocess.run(["git","config","--local","user.name","ChatGPT"],cwd=ROOT,check=True)
subprocess.run(["git","config","--local","user.email","noreply@openai.com"],cwd=ROOT,check=True)
req=json.loads(subprocess.check_output([sys.executable,"-E","-s","-B","knowledge/publication_queue.py","request","--actor","chatgpt","--kind","full","--base",BASE,"--target",TARGET,"--note","Integrate 29 independently accepted glossary existing-result candidates CL-334–362; exact original texts and receipt evidence, no Lean or paper-scope change."],cwd=ROOT,text=True))
require(req["published_to_inbox"] is False,"unexpected remote write")
queue.valid_request(req["request"],req["ref"],req["envelope"],g)
metadata=g.file(req["envelope"],queue.REQUEST)
print("CNNA_FULL_LOCAL_ENVELOPE",json.dumps(req,sort_keys=True),flush=True)
print("CNNA_FULL_ENVELOPE_METADATA_BASE64",base64.b64encode(metadata).decode("ascii"),flush=True)
print("CNNA_FULL_ENVELOPE_METADATA_SHA256",hashlib.sha256(metadata).hexdigest(),flush=True)
print("CNNA_FULL_ENVELOPE_TREE",git("rev-parse",req["envelope"]+"^{tree}"),flush=True)
print("CNNA_EXACT_FULL_VALIDATION_FINISHED; NO INBOX OR PUBLICATION",flush=True)
