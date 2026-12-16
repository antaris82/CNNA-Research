"""Conservative scope reuse for a single non-releasing transition."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sqlite3

POLICY = "cnna-scoped-reopen-v1"
ROOT = Path(__file__).resolve().parents[1]
TASK = r"(?:CL-[0-9]+[a-z]?|CR-[a-z]+-[0-9a-f]{32})"
EVENT = r"knowledge/events/(dot|claude)/([0-9a-f]{32})\.json"
CANDIDATE = rf"candidates/({TASK})/([0-9a-f]{{32}})/(.+)"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def hexid(v, n):
    return isinstance(v, str) and re.fullmatch(r"[0-9a-f]{"+str(n)+r"}", v) is not None


def canonical(v):
    return json.dumps(v, ensure_ascii=False, sort_keys=True, separators=(",", ":"))


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()


def safe(path):
    return (isinstance(path, str) and bool(path) and not path.startswith("/")
            and all(p not in ("", ".", "..") for p in path.split("/"))
            and "\\" not in path and "\x00" not in path)


def manifest(m):
    require(set(m) == {"schema", "operation", "base_sha", "target", "latest",
                       "claim", "candidate_digest", "note", "evidence"}, "unknown request fields")
    require(type(m["schema"]) is int and m["schema"] == 2 and
            m["operation"] == "reopen_integration_blocked", "unsupported operation")
    require(hexid(m["base_sha"],40) and re.fullmatch(TASK,m["target"])
            and hexid(m["latest"],32) and hexid(m["claim"],32)
            and hexid(m["candidate_digest"],64), "unbound candidate or revision")
    require(isinstance(m["note"],str) and len(m["note"].strip()) >= 40, "specific reasons required")
    require(isinstance(m["evidence"],dict) and m["evidence"], "no bound evidence")
    for p,h in m["evidence"].items():
        require(safe(p) and hexid(h,64) and (p.startswith("knowledge/reports/")
                or p.startswith(f'candidates/{m["target"]}/{m["claim"]}/')), "unsafe evidence path")
    return m


def snapshot(c, head, tree, target):
    c.row_factory = sqlite3.Row
    row = c.execute("SELECT * FROM _review_changes WHERE id=?", (target,)).fetchone()
    require(row is not None, "unknown target")
    children = [dict(x) for x in c.execute(
        "SELECT * FROM _review_changes WHERE parent_id=? ORDER BY id", (target,))]
    related = {target} | {x["id"] for x in children}
    if row["parent_id"]:
        related.add(row["parent_id"])
    events = [x["id"] for x in c.execute("SELECT id,payload FROM _review_events ORDER BY id")
              if json.loads(x["payload"]).get("change_id") in related]
    obligation = c.execute("SELECT * FROM proof_obligations WHERE id=?", (target,)).fetchone()
    return {"policy": POLICY, "commit": head, "tree": tree,
            "scope": {"row":dict(row), "obligation":dict(obligation) if obligation else None,
                      "children":children, "related_targets":sorted(related), "related_events":events},
            "gate": {"conflicts":c.execute("SELECT count(*) FROM _review_conflicts").fetchone()[0],
                     "unbound":c.execute("SELECT count(*) FROM _review_status WHERE source_matches=0").fetchone()[0],
                     "worker_blocked":c.execute("SELECT dot_worker_blocked FROM _review_conflict_state").fetchone()[0]}}


def check_scope(m, s):
    require(s["policy"] == POLICY and hexid(s["commit"],40) and hexid(s["tree"],40),
            "invalid snapshot revision")
    require(s["gate"] == {"conflicts":0,"unbound":0,"worker_blocked":0}, "global gate not clear")
    r = s["scope"]["row"]
    require(r["id"] == m["target"] and r["status"] == "integration_blocked"
            and r["latest"] == m["latest"] and r["claim_id"] == m["claim"]
            and r["candidate_digest"] == r["resolution_revision"] == m["candidate_digest"]
            and r["baseline_matches"] == 1 and r["assignee"] is None, "target or candidate drift")
    require(m["latest"] in s["scope"]["related_events"] and
            m["target"] in s["scope"]["related_targets"], "incomplete scope")


def check_event(m, path, raw):
    e = json.loads(raw)
    expected = {"type":"change","actor":"chatgpt","change_id":m["target"],"state":"open",
                "note":m["note"],"previous":m["latest"],"resolution_revision":None,
                "claim_id":m["claim"],"schema":1}
    require(set(e) == set(expected)|{"id","created_utc"} and
            all(e[k] == v for k,v in expected.items()) and hexid(e["id"],32)
            and isinstance(e["created_utc"],str) and bool(e["created_utc"])
            and path == f'knowledge/events/chatgpt/{e["id"]}.json', "unexpected output event")
    return e


def run_typed(m, v):
    manifest(m)
    require(v.git("rev-parse","HEAD") == m["base_sha"], "base mismatch")
    v.preflight()
    with sqlite3.connect(ROOT/"knowledge/RESEARCH.sqlite") as c:
        before = snapshot(c,m["base_sha"],v.git("rev-parse","HEAD^{tree}"),m["target"])
    check_scope(m,before)
    for path,h in m["evidence"].items():
        p = ROOT/path
        require(p.is_file() and all(not (ROOT/Path(*Path(path).parts[:i])).is_symlink()
                for i in range(1,len(Path(path).parts)+1))
                and sha(p.read_bytes()) == h, "evidence mismatch: "+path)
        require(v.git("ls-files","--error-unmatch",path) == path, "untracked evidence")
    require(not v.git("status","--porcelain"), "dirty preflight")
    v.run_review(*v.change_args("chatgpt",m["target"],"open",note=m["note"]))
    v.finalize()
    require(not v.git("diff","--name-only","HEAD"), "unexpected tracked mutation")
    files = v.git("ls-files","--others","--exclude-standard").splitlines()
    require(len(files)==1, "expected exactly one generated event")
    path=files[0]
    raw=(ROOT/path).read_bytes().decode("utf-8")
    e=check_event(m,path,raw)
    with sqlite3.connect(ROOT/"knowledge/RESEARCH.sqlite") as c:
        actual=c.execute("SELECT status,latest FROM _review_changes WHERE id=?",(m["target"],)).fetchone()
    require(actual==("open",e["id"]), "reopen not replayed")
    print("CNNA_SCOPED_REOPEN_RECEIPT "+canonical({"policy":POLICY,"manifest":m,
        "before":before,"path":path,"content":raw,"sha256":sha(raw.encode())}),flush=True)


def leaves(tree, expected):
    require(tree.get("truncated") is False and tree.get("sha")==expected
            and isinstance(tree.get("tree"),list), "incomplete or wrong tree")
    result, seen = {}, set()
    for x in tree["tree"]:
        path=x["path"]
        require(safe(path) and path not in seen and hexid(x["sha"],40),"invalid tree entry")
        seen.add(path)
        if x["type"]!="tree":
            result[path]=(x["mode"],x["type"],x["sha"])
    return result


def verify(packet):
    """Pure check of evidence acquired from trusted Git/CI reads, not attestation."""
    r,now=packet["receipt"],packet["current"]
    require(r["policy"]==POLICY,"unknown policy")
    m=manifest(r["manifest"])
    oldscope=r["before"]
    check_scope(m,oldscope)
    check_scope(m,now)
    require(oldscope["commit"]==m["base_sha"] and oldscope["scope"]==now["scope"],
            "scope changed")
    require(sha(r["content"].encode())==r["sha256"],"payload changed")
    event=check_event(m,r["path"],r["content"])
    cmp=packet["comparison"]
    require(cmp["base_commit"]["sha"]==oldscope["commit"] and
            cmp["merge_base_commit"]["sha"]==oldscope["commit"] and
            cmp["status"] in ("ahead","identical") and packet["head_sha"]==now["commit"],
            "unverified ancestry")
    old=leaves(packet["base_tree"],oldscope["tree"])
    new=leaves(packet["current_tree"],now["tree"])
    require(all(new.get(p)==v for p,v in old.items()),"existing tracked file changed or removed")
    require(not any(p.startswith("knowledge/events/") and p.endswith("/"+event["id"]+".json")
                    for p in new),"event ID already present")
    added=set(new)-set(old)
    related=set(oldscope["scope"]["related_targets"])
    refs=set(oldscope["scope"]["related_events"])|{event["id"]}
    raw=packet["added_events"]
    events={p for p in added if re.fullmatch(EVENT,p)}
    require(set(raw)==events,"missing or extra event evidence")
    dirs=set()
    for p in sorted(events):
        mode,typ,h=new[p]
        require(mode=="100644" and typ=="blob" and isinstance(raw[p],str)
                and blob(raw[p].encode())==h,"event blob mismatch")
        e=json.loads(raw[p])
        actor,eid=re.fullmatch(EVENT,p).groups()
        require(e.get("schema")==1 and e.get("type")=="change" and e.get("actor")==actor
                and e.get("id")==eid and re.fullmatch(TASK,e.get("change_id",""))
                and e["change_id"] not in related,"not an unrelated change")
        require((actor,e.get("state")) in {("dot","in_progress"),("dot","candidate_ready"),
                ("claude","candidate_verified")},"unsupported intervening transition")
        deps={e.get(k) for k in ("previous","approval","submission","worker_previous","target_event","claim_id")}
        deps.update(e.get("blocking_dependencies",[]))
        require(not deps&refs,"protected event reference")
        require(not any(re.search(r"(?<![A-Za-z0-9-])"+re.escape(t)+r"(?![A-Za-z0-9-])",
                                  e.get("note","")) for t in related),"protected target mentioned")
        if e["state"]=="candidate_ready":
            claim=e.get("claim_id")
            require(hexid(claim,32),"unbound submission")
            d=f'candidates/{e["change_id"]}/{claim}/'
            require(e.get("candidate_dir")==d.rstrip("/") and not any(p.startswith(d) for p in old),
                    "candidate not a wholly new directory")
            dirs.add(d)
    for p in sorted(added-events):
        mode,typ,_=new[p]
        require(re.fullmatch(CANDIDATE,p) and mode=="100644" and typ=="blob"
                and any(p.startswith(d) for d in dirs),"unclassified intervening file: "+p)
    return {"policy":POLICY,"expected_main":now["commit"],"path":r["path"],
            "content":r["content"],"sha256":r["sha256"],"allowed_additions":len(added)}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("packet",type=Path)
    a=p.parse_args()
    print(canonical(verify(json.loads(a.packet.read_text(encoding="utf-8")))))
