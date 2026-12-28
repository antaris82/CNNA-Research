import base64,csv,hashlib,json,os,pathlib,re,sqlite3,subprocess,sys,tempfile
import publication_queue as queue
ROOT=pathlib.Path.cwd()
BASE="f899c5bdee60c819160a303b5e3088b232f7778e"
TREE="3f1d175d5eda87144ec0ae1806078d530642da73"
OLD="32a653f0b03e4c86e3cc51fbbd5326c7922a2591"
EVID="8cab17ecc007c26ea032123d3cd076e782f836e0"
SOURCE="c1fcb3f95cda78c9866a111e145337a538fc10cd"
PREFIX="evidence/chatgpt/post-maintenance-backlog-32a653f0/"
IDS={f"CL-{i}" for i in range(334,363)}
def run(*a):
    return subprocess.check_output(["git",*a],cwd=ROOT)
def git(*a):
    return run(*a).decode().strip()
def sha(b):
    return hashlib.sha256(b).hexdigest()
def req(c,msg):
    if not c: raise RuntimeError(msg)
def get(n):
    return run("show",EVID+":"+PREFIX+n)
def emit(n,data):
    print("CNNA_GLOSSARY_EVIDENCE",n,len(data),sha(data),flush=True)
    s=base64.b64encode(data).decode()
    for i in range(0,len(s),12000):
        print("CNNA_GLOSSARY_EVIDENCE_CHUNK",n,i//12000,s[i:i+12000],flush=True)
req(git("rev-parse","HEAD")==BASE and git("rev-parse","HEAD^{tree}")==TREE,"wrong base/tree")
req(git("rev-parse","--is-shallow-repository")=="false","shallow")
subprocess.run(["git","fsck","--full","--strict"],cwd=ROOT,check=True)
subprocess.run(["git","merge-base","--is-ancestor",OLD,BASE],cwd=ROOT,check=True)
req(json.loads((ROOT/"knowledge/publication_queue_policy.json").read_text())=={"schema":1,"status":"active"},"policy")
req(not (ROOT/"knowledge/PUBLICATION_HOLD.json").exists(),"hold")
plan=json.loads(get("post-maintenance-glossary-preflight.json"))
context=json.loads(get("post-maintenance-glossary-context-plan.json"))
oldnative=json.loads(get("post-maintenance-glossary-native-pins.json"))
oldhist=json.loads(get("post-maintenance-glossary-historical-pins.json"))
req(plan["base"]==context["base"]==oldnative["base"]==oldhist["base"]==OLD,"old bindings")
req(set(plan["blocks"])==set(context["blocks"])==set(oldnative["blocks"])==set(oldhist["blocks"])==IDS,"block set")
req(not oldnative["mismatches"] and not oldhist["errors"],"prior mismatches")
db=sqlite3.connect("file:"+str(ROOT/"knowledge/RESEARCH.sqlite")+"?mode=ro",uri=True)
db.row_factory=sqlite3.Row
req(not db.execute("SELECT 1 FROM _review_conflicts").fetchone(),"conflicts")
req(not db.execute("SELECT 1 FROM _review_status WHERE source_matches=0").fetchone(),"stale source")
states={}
manifest_count=0
for cid,b in plan["blocks"].items():
    row=db.execute("SELECT * FROM _review_changes WHERE id=?",(cid,)).fetchone()
    req(row is not None and row["status"]=="candidate_accepted" and row["candidate_digest"]==b["manifest_sha256"] and row["candidate_build_status"]=="no_lean_change" and row["proof_authors"]=="dot" and row["candidate_verifier"]==row["candidate_acceptor"]=="claude",cid+" accepted state")
    req(row["claim_id"]==b["claim"],cid+" claim")
    d=ROOT/row["candidate_dir"]
    req(d==ROOT/"candidates"/cid/b["claim"],cid+" directory")
    mf=json.loads((d/"MANIFEST.json").read_text())
    req(sha((d/"MANIFEST.json").read_bytes())==b["manifest_sha256"],cid+" manifest")
    paths={str(p.relative_to(d)) for p in d.rglob("*") if p.is_file() and p.name!="MANIFEST.json"}
    req(paths==set(mf["files"]) and len(paths)==b["manifest_files"],cid+" manifest inventory")
    for p,h in mf["files"].items():req(sha((d/p).read_bytes())==h,cid+" "+p)
    manifest_count+=len(paths)
    acc=(ROOT/b["acceptance"]).read_bytes()
    a=json.loads(acc)
    req(sha(acc)==b["acceptance_sha256"] and a["id"]==row["latest"] and a["state"]=="candidate_accepted" and a["resolution_revision"]==row["candidate_digest"] and a["actor"]=="claude",cid+" acceptance")
    path="knowledge/reports/PAPER_GLOSSARY/"+cid+".md"
    req(not (ROOT/path).exists(),cid+" doc already integrated")
    req(not (ROOT/"knowledge/integrations"/row["claim_id"]).exists() and not (ROOT/"knowledge/integrations"/(row["claim_id"]+".json")).exists(),cid+" receipt exists")
    req(sha((d/(cid+".md")).read_bytes())==b["doc_sha256"] and run("show",SOURCE+":"+path)==(d/(cid+".md")).read_bytes(),cid+" exact source")
    records=[]; rows=[]
    for old in (x for p in sorted(d.glob("catalogue*.tsv")) for x in csv.DictReader(p.open(newline=""),delimiter="\t")):
        ident=old["ID"]; rev=old.get("revision/latest") or old.get("latest/revision")
        rec=db.execute("SELECT target_id,revision,catalogue_review_status,paper_status,release_status FROM _review_status WHERE target_kind='record' AND target_id=?",(ident,)).fetchone()
        ch=db.execute("SELECT id,status,latest FROM _review_changes WHERE id=?",(ident,)).fetchone()
        if rec and ch:
            scope=(old.get("paper/status") or old.get("paper/release status") or "").lower()
            if "obligation" in scope:rec=None
            elif rev==rec["revision"]:ch=None
            elif rev==ch["latest"]:rec=None
            else:raise ValueError(f"{cid}: ambiguous historical ID {ident}")
        if rec:records.append(ident);rows.append({"id":ident,"kind":"record","current":dict(rec)})
        elif ch:rows.append({"id":ident,"kind":"obligation","current":dict(ch)})
        else:raise ValueError(f"{cid}: unknown historical ID {ident}")
    req(set(records)==set(context["blocks"][cid]["context_records"]) and len(rows)==context["blocks"][cid]["catalogue_rows"],cid+" changed context mapping")
    states[cid]={"claim":row["claim_id"],"status":row["status"],"latest":row["latest"],"manifest_sha256":row["candidate_digest"],"context_records":sorted(set(records)),"catalogue_rows":len(rows)}
    print("CNNA_GLOSSARY_BLOCK_PREFLIGHT",cid,len(paths),len(rows),flush=True)
db.close()
print("CNNA_GLOSSARY_MANIFESTS",len(states),manifest_count,flush=True)
# Re-run the preserved native and historical scripts verbatim on the new base,
# supplying the original audited candidate pins with only the base rebound.
with tempfile.TemporaryDirectory(prefix="cnna-glossary-") as tmp:
    w=pathlib.Path(tmp)
    (w/"integration-post-maintenance-32a653f0").symlink_to(ROOT,target_is_directory=True)
    plan["base"]=BASE
    context["base"]=BASE
    context["projection"]="exact canonical preflight replay at "+BASE
    (w/"post-maintenance-glossary-preflight.json").write_text(json.dumps(plan,indent=2)+"\n")
    (w/"post-maintenance-glossary-context-plan.json").write_text(json.dumps(context,indent=2)+"\n")
    for n in ("post-maintenance-glossary-native.py","post-maintenance-glossary-historical.py"):
        data=get(n)
        print("CNNA_GLOSSARY_ORIGINAL_SCRIPT",n,sha(data),flush=True)
        (w/n).write_bytes(data)
        subprocess.run([sys.executable,"-B",str(w/n)],cwd=w,check=True)
    native=json.loads((w/"post-maintenance-glossary-native-pins.json").read_text())
    hist=json.loads((w/"post-maintenance-glossary-historical-pins.json").read_text())
    req(native["base"]==hist["base"]==BASE and not native["mismatches"] and not hist["errors"],"new pins")
    req(native["native_endpoint_pins_total"]==oldnative["native_endpoint_pins_total"] and hist["totals"]==oldhist["totals"],"pin inventory changed")
    req(all(not h["changed_paper_docs"] for h in hist["blocks"].values()),"bound paper changed")
    for n in ("post-maintenance-glossary-preflight.json","post-maintenance-glossary-context-plan.json","post-maintenance-glossary-native-pins.json","post-maintenance-glossary-historical-pins.json"):
        emit(n,(w/n).read_bytes())
    emit("current-accepted-context.json",(json.dumps({"base":BASE,"tree":TREE,"blocks":states},sort_keys=True,indent=2)+"\n").encode())
g=queue.Git(ROOT); view=queue.status(g)
print("CNNA_GLOSSARY_QUEUE",json.dumps({"main":view["main"],"control":view["control"],"phase":view["state"]["phase"],"generation":view["state"]["generation"],"pending":[{"ref":i["ref"],"status":i["status"],"request":i.get("request")} for i in view["pending"]]},sort_keys=True),flush=True)
print("CNNA_GLOSSARY_PREFLIGHT_PASS",BASE,TREE,len(states),manifest_count,"READ_ONLY; NO RECEIPTS OR PUBLICATION",flush=True)
