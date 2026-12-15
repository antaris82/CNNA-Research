import contextlib
import io
import json
import sqlite3
from pathlib import Path
import validate_review as v

v.require(v.git("rev-parse","HEAD") == "a1b691ae37622a48062b2d60890bcf95ffb141d4", "unexpected exact base")
v.require(not v.git("status","--porcelain"), "unexpected tracked changes")
before = v.git("ls-files", "knowledge/events", "knowledge/catalogue_events")
parsed = v.check_review_args(*v.review_args("chatgpt", "initial", "record", "P11", "b7fc8eb761c0c7c7b1699ddc6bec224e325307c4317f0fdf53560031f10a5b8f", "submitted", note="Parser-only smoke test; not a review event."))
v.require(parsed.note.startswith("Parser-only"), "named note mismatch")
rejected = False
with contextlib.redirect_stderr(io.StringIO()):
    try:
        v.check_review_args("change", "chatgpt", "CL-24", "candidate_accepted")
    except SystemExit as exc:
        rejected = exc.code == 2
v.require(rejected, "missing note not rejected")
v.run_review("conflicts", "--assert-clear")
v.run_review("status", "record", "P11")
with sqlite3.connect("knowledge/RESEARCH.sqlite") as db:
    db.row_factory = sqlite3.Row
    profiles = [dict(r) for r in db.execute("SELECT target_id,revision,source_matches,chatgpt_initial,claude_status,release_status FROM _review_status WHERE target_kind='record' AND target_id IN ('P11','P13','P14','P19') ORDER BY target_id")]
    v.require(len(profiles)==4 and all(r["source_matches"]==1 for r in profiles), "missing or unbound profiles")
    v.require(db.execute("SELECT count(*) FROM _review_conflicts").fetchone()[0]==0, "conflicts")
v.require(v.git("ls-files","knowledge/events","knowledge/catalogue_events")==before, "event index changed")
v.require(not v.git("status","--porcelain"), "smoke test changed checkout")
print("CNNA_E2E_SMOKE_PASS",json.dumps({"base":v.git("rev-parse","HEAD"),"missing_note_rejected":rejected,"read_only":True,"profiles":profiles},sort_keys=True),flush=True)
