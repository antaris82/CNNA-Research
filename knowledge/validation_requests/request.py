import base64,hashlib,json,pathlib,sqlite3,subprocess,sys,tempfile
import publication_queue as queue
ROOT=pathlib.Path.cwd()
BASE="f899c5bdee60c819160a303b5e3088b232f7778e"
TREE="3f1d175d5eda87144ec0ae1806078d530642da73"
CONTROL="2117f9f5be9540c6f441491977c9bfccae630f1e"
SOURCE="9155d8a27a95046131544f2a5f7ac6e1305f62de"
SOURCE_TREE="02342637cd918623fe1325169e462f770dff7f69"
ORIGINAL="c1fcb3f95cda78c9866a111e145337a538fc10cd"
EVID="6b8b9a4ab1a478cf6785f84943e2137f7bb10d9e"
ASSEMBLER="8cab17ecc007c26ea032123d3cd076e782f836e0"
ASSEMBLER_PATH="evidence/chatgpt/post-maintenance-backlog-32a653f0/post-maintenance-glossary-assemble.py"
PREFIX="evidence/chatgpt/glossary-revalidated-29-f899c5bd/"
def run(*a,cwd=ROOT):
    return subprocess.check_output(["git",*a],cwd=cwd)
def git(*a,cwd=ROOT):
    return run(*a,cwd=cwd).decode().strip()
def sha(b):
    return hashlib.sha256(b).hexdigest()
def req(c,msg):
    if not c: raise RuntimeError(msg)
req(git("rev-parse","HEAD")==BASE and git("rev-parse","HEAD^{tree}")==TREE,"wrong base")
req(git("rev-parse",SOURCE+"^")==BASE and git("rev-parse",SOURCE+"^{tree}")==SOURCE_TREE,"source parent/tree")
req(git("rev-parse","--is-shallow-repository")=="false","shallow")
subprocess.run(["git","fsck","--full","--strict"],cwd=ROOT,check=True)
req(json.loads((ROOT/"knowledge/publication_queue_policy.json").read_text())=={"schema":1,"status":"active"} and not (ROOT/"knowledge/PUBLICATION_HOLD.json").exists(),"policy/hold")
view=queue.status(queue.Git(ROOT))
req(view["main"]==BASE and view["control"]==CONTROL and view["state"]["phase"]=="idle","queue moved")
req(not any(x.get("status") in {"ready_full","eligible_full"} for x in view["pending"]),"full request")
binding=json.loads(run("show",EVID+":"+PREFIX+"validation-binding.json"))
req(binding["base"]==BASE and binding["tree"]==TREE and binding["control"]==CONTROL and binding["job_conclusion"]=="success","evidence binding")
ids=[f"CL-{i}" for i in range(334,363)]
paths={"A\tknowledge/reports/PAPER_GLOSSARY/"+i+".md" for i in ids}
req(set(git("diff","--name-status",BASE,SOURCE).splitlines())==paths,"source scope")
for i in ids:
    path="knowledge/reports/PAPER_GLOSSARY/"+i+".md"
    req(run("show",SOURCE+":"+path)==run("show",ORIGINAL+":"+path),i+" original bytes")
    req(git("ls-tree",SOURCE,"--",path).startswith("100644 blob "),i+" file mode")
db=ROOT/"knowledge/RESEARCH.sqlite"
with sqlite3.connect("file:"+str(db)+"?mode=ro",uri=True) as conn:
    req(not conn.execute("SELECT 1 FROM _review_conflicts").fetchone(),"conflicts")
    req(not conn.execute("SELECT 1 FROM _review_status WHERE source_matches=0").fetchone(),"stale source")
with tempfile.TemporaryDirectory(prefix="cnna-glossary-receipts-") as directory:
    work=pathlib.Path(directory)
    for n,item in binding["files"].items():
        data=run("show",EVID+":"+PREFIX+n)
        req(len(data)==item["bytes"] and sha(data)==item["sha256"],n+" evidence hash")
        (work/n).write_bytes(data)
    asm=run("show",ASSEMBLER+":"+ASSEMBLER_PATH)
    req(git("rev-parse",ASSEMBLER+":"+ASSEMBLER_PATH)=="e875d1fa18ad8554d32c7cef166d81a33a8395cf","assembler blob")
    script=work/"post-maintenance-glossary-assemble.py"
    script.write_bytes(asm)
    checkout=work/"source"
    subprocess.run(["git","worktree","add","--detach",str(checkout),SOURCE],cwd=ROOT,check=True)
    try:
        # The original assembler performs the exact live origin test, clean source
        # test, fresh base DB binding and production receipt validation unchanged.
        subprocess.run([sys.executable,"-B",str(script),str(work),BASE,str(db)],cwd=checkout,check=True)
        pre=json.loads((work/"post-maintenance-glossary-preflight.json").read_text())
        expected=set()
        for i in ids:
            claim=pre["blocks"][i]["claim"]
            prefix="knowledge/integrations/"+claim
            expected.add(prefix+".json")
            expected.update(prefix+"/"+n for n in ("SOURCE.patch","INTEGRATION.json","CATALOGUE_SNAPSHOT.json","PIN_RESULTS.json"))
        actual=set(git("ls-files","--others","--exclude-standard",cwd=checkout).splitlines())
        req(actual==expected and len(actual)==145,"unexpected generated paths")
        req(not git("diff","--name-only",cwd=checkout),"tracked changes")
        req(git("rev-parse","HEAD",cwd=checkout)==SOURCE,"source moved")
        for path in sorted(expected):
            data=(checkout/path).read_bytes()
            print("CNNA_PUBLISH_FILE",path,len(data),sha(data),flush=True)
            b64=base64.b64encode(data).decode()
            for offset in range(0,len(b64),12000):
                print("CNNA_PUBLISH_FILE_CHUNK",path,offset//12000,b64[offset:offset+12000],flush=True)
        print("CNNA_GLOSSARY_RECEIPTS_DRAFT_PASS",BASE,SOURCE,SOURCE_TREE,29,145,"NO EVENTS OR PUBLICATION",flush=True)
    finally:
        subprocess.run(["git","worktree","remove","--force",str(checkout)],cwd=ROOT,check=True)
req(git("rev-parse","HEAD")==BASE and not git("status","--porcelain"),"canonical checkout changed")
