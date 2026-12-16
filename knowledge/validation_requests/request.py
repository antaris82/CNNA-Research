from pathlib import Path
import json, sqlite3, hashlib
from validate_review import change_args, run_review, check_review_args, git, require
base = "5bd13659c8b61b1720cbe400a750d7dfb5603ead"
require(git("rev-parse","HEAD")==base,"base drift")
with sqlite3.connect("knowledge/RESEARCH.sqlite") as db:
    db.row_factory=sqlite3.Row
    r=dict(db.execute("SELECT * FROM _review_changes WHERE id=?",("CL-27",)).fetchone())
require(r["status"]=="integration_blocked" and r["latest"]=="dc48afec0f3342ff8f599fd9911a1cef" and r["claim_id"]=="0c2093a1c86b4e9ca9b371447ed5d1ee" and r["candidate_digest"]=="a33adaa037e32265265f551f48dc97624af8fec9562f72f3b63677705051e939","CL-27 drift")
p=Path("knowledge/reports/CL27_INTEGRATION_AXIOM_DUMP_20261216.tsv")
require(hashlib.sha256(p.read_bytes()).hexdigest()=="a589c80a2c5677c1c66d05554dd03ebfb6d1b29f810c6c815d8840b65758cb5f","axiom evidence drift")
rows=p.read_text().splitlines()
require(len(rows)==277 and sum("Classical.choice" in x for x in rows)==5,"axiom counts")
note="Owner prefers candidate revision, not gate relaxation (2026-12-16). Reopen for Dot to preserve mathematical statements and sealed prior attempt, remove custom tactic implementation from the native production import path, preferably use existing native polyCheck or explicit kernel-checked proof terms. External proof generation may be preserved outside production, but production must build without importing the external metaprogram. No exporter/audit exception. Verify exact statement equivalence, all constants including private and generated auxiliaries, permitted axioms only propext and Quot.sound, independent candidate replay and scoped export before integration. This is a technical gate failure, not a mathematical rejection. Claude report and exact axiom dump bound above. No new Lean run claimed."
cmd=change_args("chatgpt","CL-27","open",note=note)
check_review_args(*cmd)
run_review(*cmd)
run_review("conflicts","--assert-clear")
for line in git("ls-files","--others","--exclude-standard").splitlines():
    if line.startswith("knowledge/events/chatgpt/"):
        print("CNNA_PUBLISH_FILE "+json.dumps({"path":line,"content":Path(line).read_text()}),flush=True)
