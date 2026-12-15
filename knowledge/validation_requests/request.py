import sqlite3,json,gzip
from validate_review import git,require
require(git("rev-parse","HEAD")=="2b83f171285ff59649d9d00473e27d2eb6da33ab","base drift")
with sqlite3.connect("knowledge/RESEARCH.sqlite") as db:
    db.row_factory=sqlite3.Row
    print("CNNA_LEGACY_SCHEMA",json.dumps([dict(r) for r in db.execute("PRAGMA table_info(workflow_legacy_change_document)")]),flush=True)
    for r in db.execute("SELECT * FROM workflow_legacy_change_document"):
        print("CNNA_LEGACY_DOCUMENT "+json.dumps(dict(r),ensure_ascii=False),flush=True)
    for r in db.execute("SELECT * FROM workflow_legacy_changes ORDER BY id"):
        print("CNNA_LEGACY_ROW "+json.dumps(dict(r),ensure_ascii=False),flush=True)
    for r in db.execute("SELECT * FROM _review_changes WHERE id IN ('CL-01','CL-02','CL-04','CL-07','CL-08','CL-17')"):
        print("CNNA_TRIAGE_STATE "+json.dumps(dict(r),ensure_ascii=False),flush=True)
    for r in db.execute("SELECT id,topic,text,scope,locator FROM records WHERE topic LIKE '%R221%' OR text LIKE '%R221SignedSplitP55Plane%' OR topic LIKE '%0203%' OR topic LIKE '%registry%'"):
        print("CNNA_TRIAGE_RECORD "+json.dumps(dict(r),ensure_ascii=False),flush=True)
    for r in db.execute("SELECT * FROM module_queue WHERE module LIKE '%R221%' OR module LIKE '%0206%'"):
        print("CNNA_TRIAGE_MODULE "+json.dumps(dict(r),ensure_ascii=False),flush=True)
with gzip.open("knowledge/host0206/environment.tsv.gz","rt") as f:
    rows=[l.rstrip("\n") for l in f if "R221SignedSplitP55Plane" in l]
print("CNNA_R221_EXPORT "+json.dumps(rows,ensure_ascii=False),flush=True)
