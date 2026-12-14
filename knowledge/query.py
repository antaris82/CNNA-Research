#!/usr/bin/env python3
import argparse,sqlite3,json,pathlib
import archive_locators
import review_notes
root=pathlib.Path(__file__).resolve().parent
p=argparse.ArgumentParser();p.add_argument("mode",choices=["summary","search","anchor","record","reuse","obligations","thread","locators","notes"]);p.add_argument("term",nargs="?",default="");p.add_argument("--limit",type=int,default=30);a=p.parse_args()
c=sqlite3.connect(f"file:{root / 'RESEARCH.sqlite'}?mode=ro",uri=True);c.row_factory=sqlite3.Row;q="%"+a.term+"%"
if a.mode=="summary":
    out={t:c.execute(f"SELECT count(*) FROM {t}").fetchone()[0] for t in ("anchors","records","module_queue","proof_obligations","record_anchor_links")}
    out["native_theorems"]=c.execute("SELECT count(*) FROM anchors WHERE layer='native' AND kind='theorem'").fetchone()[0]
    out["problem_profiles"]=c.execute("SELECT count(*) FROM records WHERE kind='problem_profile'").fetchone()[0]
    out["modules_with_anchors"]=c.execute("SELECT count(*) FROM (SELECT DISTINCT layer,module FROM anchors)").fetchone()[0]
    out["review_status_counts"]={r[0]:r[1] for r in c.execute("SELECT release_status,count(*) FROM _review_status GROUP BY release_status")}
    out['paper_status_counts']={r[0]:r[1] for r in c.execute("SELECT s.paper_status,count(*) FROM _review_status s JOIN records r ON s.target_kind='record' AND s.target_id=r.id WHERE r.kind='problem_profile' GROUP BY s.paper_status")}
    print(json.dumps(out,indent=2));raise SystemExit
if a.mode=="notes":
    out=[n for n in review_notes.all_notes(c)
         if not a.term or any(a.term in (v or '') for v in
             [n['event_id'],n['corrected_by'],n['actor'],n['target_id'],*n['change_ids']])]
    print(json.dumps(out[:a.limit],ensure_ascii=False,indent=2));raise SystemExit
if a.mode=="locators":
    manifest=archive_locators.load()
    found=[]
    for row in c.execute("SELECT id,locator FROM records ORDER BY id"):
        refs=archive_locators.references(dict(row),manifest)
        if refs:found.append({"id":row["id"],"references":refs})
    print(json.dumps(found,ensure_ascii=False,indent=2));raise SystemExit
queries={"search":("SELECT id,kind,topic,substr(text,1,1000) AS excerpt,historical_status,current_release_status,catalogue_review_status,paper_status,record_role FROM _review_catalogue_records WHERE topic LIKE ? OR text LIKE ? LIMIT ?",(q,q,a.limit)),"anchor":("SELECT anchor_id,module,path,line,statement,kernel_status FROM anchors WHERE anchor_id LIKE ? LIMIT ?",(q,a.limit)),"record":("SELECT v.id,v.kind,v.topic,v.text,v.scope,v.literature,v.anchors,r.locator,r.historical_status,r.current_release_status,r.catalogue_review_status,r.paper_status,r.paper_scope_note,r.current_claude_status,r.current_countercheck,r.record_role,r.revision,r.source_matches FROM result_overview v JOIN _review_catalogue_records r ON r.id=v.id WHERE v.id=?",(a.term,)),"reuse":("SELECT l.anchor_id,l.record_id,r.topic,r.historical_status,r.current_release_status,r.catalogue_review_status,r.paper_status,r.record_role FROM record_anchor_links l JOIN _review_catalogue_records r ON r.id=l.record_id WHERE l.anchor_id LIKE ? LIMIT ?",(q,a.limit)),"obligations":("SELECT * FROM proof_obligations LIMIT ?",(a.limit,)),"thread":("SELECT * FROM thread_members WHERE thread=? LIMIT ?",(a.term,a.limit))}
sql,args=queries[a.mode];out=[dict(r) for r in c.execute(sql,args)]
if a.mode=="record":
    for row in out:
        row["archive_references"]=archive_locators.references(row)
        row["event_note_errata"]=review_notes.for_target(c,'record',row['id'])
print(json.dumps(out,ensure_ascii=False,indent=2))
