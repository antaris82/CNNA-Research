from pathlib import Path
import json, hashlib, sqlite3
from validate_review import change_args, run_review, check_review_args, git, require
base = "a1b74d70676d6f66715cb76e17f348883d01ac77"
digest = "85a201441ff802429f47824341f69c8abf3424f9bb5a49ad654cd4b5c1f2b362"
require(git("rev-parse","HEAD") == base, "base drift")
with sqlite3.connect("knowledge/RESEARCH.sqlite") as db:
    db.row_factory = sqlite3.Row
    r = db.execute("SELECT * FROM _review_changes WHERE id='CL-104'").fetchone()
    require(r["status"]=="candidate_ready" and r["author"]=="claude" and r["candidate_digest"]==digest and r["baseline_matches"]==1 and r["latest"]=="830d9929bb4c4f00ab031b5f072e4fa7", "claim drift")
p=Path("candidates/CL-104/2eb3307c1aff44d09e56ac830512d75d")
sha=lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
require(sha(p/"MANIFEST.json")==digest,"manifest drift")
m=json.loads((p/"MANIFEST.json").read_text())
require(len(m["files"])==9 and all(sha(p/f)==v for f,v in m["files"].items()),"file drift")
commands=[
change_args("chatgpt","CL-104","candidate_verified",resolution_revision=digest,note="Independent targeted native kernel replay: PR 37, exact base 3ed5c56023c49e1063b9b8dbf8ae3d3c01a871a8, head ab3884900a67c9ea4dde74a7c23fd7e91e32ce18, Actions run 49611859023 job 152783050590. CNNA_KERNEL_PASS with all nine manifest files and 134 declarations, 8 axiom-free, 12 Quot.sound, 114 propext plus Quot.sound; independent dump matches author. Source and manifest unchanged on current base; no productive integration or comparison build claimed."),
change_args("chatgpt","CL-104","candidate_accepted",resolution_revision=digest,note="Independent mathematical countercheck of exact sealed candidate recorded in PR 37 (21132 exact rational coordinate checks and source inspection); targeted kernel replay PASS. Two-tick compression, projected-power versus final-read distinction, outlet inverse, no-return and energy ledger are accepted at their stated native conditional scope. Actual formation, cut-commutant obstruction limitations, continuum comparison and exclusive physical event selection are not inferred. Claude to integrate exact sealed sources with the normal receipt and host gates.")
]
for c in commands: check_review_args(*c)
for c in commands: run_review(*c)
run_review("conflicts","--assert-clear")
for line in git("ls-files","--others","--exclude-standard").splitlines():
    if line.startswith("knowledge/events/chatgpt/"):
        print("CNNA_PUBLISH_FILE "+json.dumps({"path":line,"content":Path(line).read_text()}),flush=True)
