from pathlib import Path
import json, hashlib, sqlite3, re, subprocess
from validate_review import change_args, run_review, check_review_args, git, require
base = "8a74f2df7fa3c261187779f82325cdf6bdf99350"
candidates = [["CL-109","fb38b75102774816984d44a31b4065e0","347fc87e43194041a805210ea4e1889bcebd7366d1513d3f9b1d0e9cc73a257b","dfcedc22027b4c61899018bb575d6c71","PR 40 job 152787284861: independent kernel PASS for 101 declarations, including 63 original author probes; 5 axiom-free, 25 Quot.sound, 71 propext and Quot.sound.","Actual protected feeder stores general chart x±y with energies (x±y)^2/2; rational trace excludes finite exact mirror hit from axis, both registers lit; doubled clock first crossing within P, crossing bound D<=16/P^2 and not both adjacent errors >4lambda(1-lambda). Independent exact rational tests (P=2..200) 4066 doubled steps, 15920 integer trace steps shared with arithmetic follow-up; no failures. Prescribed stopping/feeder, not autonomous event selection. Follow-up CR-1aef supplies separate integer binding; no classical limit or physical clock asserted."],["CR-claude-1aefefb3faf9470d98c9dcfe1e20cd46","259bfd05aa5749bda1d58a7354f2d944","3d487eff3560d67cd88e1b3f1338bfd25b7dda610eec6a72affd51b033dff325","ef059312277844d3a656f6e2ab740fdc","PR 40 job 152787284861: independent kernel PASS all 29 declarations, 9 axiom-free, 7 propext, 3 Quot.sound, 10 both.","Exact parity reduction: odd P denominator P^3, even P=2M denominator 2M^3 and numerator 2M(1-2M^2)-1; gcd=1 follows from explicit Bezout; denominator nonunit; R240 integer recurrence and no positive return. Checked 15920 exact integer steps across P=2..200 and actual trace identity; no failure. Accepted exact native remainder only, no physical clock or nonadjacent rotation."],["CL-31","b841d5ee6bae49b6bef4eb70835e0b81","73d20af1449fbdaa10a7ae0fbd169a370e46d0f0f7b47f946c65e5d1891ddba2","722190c79ac44a78afaf74ec1fe21df0","PR 28 job 152336984357: independent native kernel PASS for 12 declared probes within propext/Quot.sound.","Re-derived Gh-G=Gh(D-M)G and maximum x<=a(Dd+x) with a=r^2 Dd eps; a(2Dd+1)<1 implies 2x<1. Exact 10000 scalar worst-sign perturbation tests below threshold; integer recovery and two-model bound r^2 Dd^2 eta<1 follow. Supplied noisy left inverse is a premise, sufficient threshold only. No weighted tree or continuum claim."],["CL-34","7378af30301b4652b98cdcf4c6fb5ffa","f6f8b38720fbc07d26dbb550b0401d32ce0b99f24995f6f88dbb57b12e21a5d4","bdff088ff74b444f8049e58dfbae6b9c","PR 28 job 152336984357: independent native kernel PASS for 25 declared probes within propext/Quot.sound.","Reviewed corrected note erratum 23f38e3518f84e3f98ee101d5f11cc7f and actual G727 shell identity. S_N=N(q-1)^2/(q+1)+q(q-1)/(q+1)^2*(1-q^(-2N)); native bounded partial sums for nonnegative rational r iff r<1. 2349 exact raw-kernel shell checks q=2..30,N=0..80. Real exponent dictionary remains outside Lean; no jump process or time-displacement moment claimed."],["CL-74","93f84dc92ea24f49805d4023a2707fd2","cbcb92e7b9b67c50d9293667c8e002a2227b1a59b23f0c99e241f5015b337461","cb3b9ecb9b0843c4b193df5bc400c78e","PR 28 job 152336984357: independent native kernel PASS for 16 declared probes within propext/Quot.sound.","Actual Omega tripods arms (1,4,4) and (2,2,5); distance multisets (5,5,8) and (4,7,7), determinant of reduced Green 24 each. Independent conductance-star Schur complement and 18 exact eigenvector row equations give eigenvalues 0,1/4,1/2 for both. Distinct labelled matrices; accepted finite native certificate, not a general continuum spectral rigidity claim or separately formalized zeta theorem."]]
comps = [["CL-29","4d77472615674a8f8eaaf5318248e589","0799aef1834643cd870f391677e6d558"],["CL-32","1cf515f93d4547e887741c8083d8e4eb","7a6c869203854194be6ef920b8a472a0"],["CL-46","a7b0756568ea4f2ea4b98bd5d10ad2b8","bd4aae4d552d403396ed3688dbaaa7c1"],["CL-52","8af113b8b2224cc6a841d73d218ed17d","5d7ea0fb2a3b41879848cf245f86e148"],["CL-71","a656bbf9432f423fa0588105eb57c749","d57b5ee0d5314707b9d4ad91fa3fd5c7"],["CL-83","b9d053b4e6204676bd5bb6de0ad7c3ab","9d76a16712ed45e69086a83cb1679b80"],["CL-87","204402775e494565ad753adf46d0447f","15f93bf735d84351b1c1c4892c33285b"],["CL-94","704097456db549e29fbc608a2f9d1e0a","3ced11dfde624f2eb89d4bf29f097083"],["CR-dot-1ec095f6936849de88ffe0fa991a4a85","e1bae9600c2f4ca0866ba1129dc4bd3a","ef6d003e5af24eb7b8ec47a75565fb29"]]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
require(git("rev-parse","HEAD")==base,"base drift")
with sqlite3.connect("knowledge/RESEARCH.sqlite") as db:
    db.row_factory=sqlite3.Row
    states={r["id"]:dict(r) for r in db.execute("SELECT * FROM _review_changes")}
def check_manifest(cl,claim,digest):
    p=Path("candidates")/cl/claim
    require(sha(p/"MANIFEST.json")==digest,"candidate manifest drift "+cl)
    m=json.loads((p/"MANIFEST.json").read_text())
    require(m["claim_id"]==claim and m["change_id"]==cl and all(sha(p/f)==v for f,v in m["files"].items()),"candidate file mismatch "+cl)
    return p
commands=[]
for cl,claim,digest,latest,kernel,note in candidates:
    r=states[cl]
    require(r["status"]=="candidate_ready" and r["author"]=="claude" and r["claim_id"]==claim and r["candidate_digest"]==digest and r["baseline_matches"]==1 and r["latest"]==latest,"candidate drift "+cl)
    check_manifest(cl,claim,digest)
    commands.append(change_args("chatgpt",cl,"candidate_verified",resolution_revision=digest,note=kernel+" Exact sealed source unchanged from replay; current native baseline matches. No new integrated build."))
    commands.append(change_args("chatgpt",cl,"candidate_accepted",resolution_revision=digest,note=note+" Exact source statements and proof evidence inspected; no new literature/novelty claim. Claude to integrate with normal gates."))
    print("CNNA_NATIVE_REVIEW",cl,digest,flush=True)
d=Path("knowledge/integrations/comparison-batch-cl29-cl87")
raw=Path("knowledge/integrations/comparison-batch-cl29-cl87-instance-probe-raw")
m=json.loads((d/"INTEGRATION.json").read_text())
host=m["source_commit"]
require(host=="35bb12ab51a00090812cade13c71fc30998b6f7c","host drift")
require("HEAD="+host+" expected="+host in (d/"00_checkout.log").read_text() and "HEAD="+host+" expected="+host in (raw/"00_checkout.log").read_text(),"host checkout evidence")
for f,n in [("01_native_build.log",1203),("03_bridge_integration_build.log",4944)]:
    log=(d/f).read_text()
    require(f"Build completed successfully ({n} jobs)." in log and log.rstrip().endswith("exit=0"),"build evidence "+f)
require((raw/"01_instance_probe.log").read_bytes()==(d/"07_instance_probe_console_transcript.log").read_bytes(),"raw probe differs")
script=(d/"OWNER_INSTANCE_PROBE.sh.txt").read_text()
require((raw/"InstanceProbe.lean.txt").read_text()==script.split("cat > \"$P\" <<'LEAN'\n",1)[1].split("\nLEAN\n",1)[0]+"\n","raw probe source differs")
probe=(d/"IntegrationProbe.lean.txt").read_text()
log=(d/"04_endpoint_axioms.log").read_text()
names=set(re.findall(r"^#print axioms (.+)$",probe,re.M))
found=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
allowed={"propext","Quot.sound","Classical.choice"}
require(len(names)==216 and len(found)==213 and len(set(n for n,_ in found))==213 and all(set(x.strip() for x in a.split(",") if x.strip())<=allowed for _,a in found),"comparison endpoint evidence")
missing=names-{n for n,_ in found}
mapping={"CNNAComparison.InverseHaar.instFactLeENNRealOfNat_omegaRealOperator":("CNNAComparison.InverseHaar.instFactLeENNRealOfNat_bridge_1","Bridge.InverseHaar.OmegaRealOperator"),"CNNAComparison.InverseHaar.instFintypeChild_omegaRealEigenbasis":("CNNAComparison.InverseHaar.instFintypeChild_bridge","Bridge.InverseHaar.OmegaRealEigenbasis"),"CNNAComparison.InverseHaar.instFintypeChild_omegaRealLevelPort":("CNNAComparison.InverseHaar.instFintypeChild_bridge_1","Bridge.InverseHaar.OmegaRealLevelPort")}
require(missing==set(mapping) and {n for n,_ in found}<=names,"probe name coverage")
rawlog=(raw/"01_instance_probe.log").read_text()
require(rawlog.rstrip().endswith("exit=0"),"raw exit")
for new,mod in mapping.values():
    line=next(l for l in rawlog.splitlines() if l.startswith(new+"\t(some "+mod+")\t"))
    axs=line.split("\t")[-1].strip("[]")
    require(set(x.strip() for x in axs.split(",") if x.strip())<=allowed,"instance axiom set")
report=json.loads((d/"revision_identity_report.json").read_text())
require(len(report["new_targets"])==217 and not any(report[k] for k in ("release_status_changed","removed_targets","revision_changed")),"reported identity changes")
require(len(m["modules"])==20 and sum(x["anchors"] for x in m["modules"])==197,"module/anchor count")
modulemap={x["module"].split(".")[-1]:x["module"] for x in m["modules"]}
host_hashes={p:h for h,p in (line.split(None,1) for line in (d/"05_source_hashes.txt").read_text().splitlines() if line.strip())}
renames=0
for cl,claim,latest in comps:
    r=states[cl]
    require(r["status"]=="resolved_pending_review" and r["integrator"]=="claude" and r["claim_id"]==claim and r["latest"]==latest,"receipt state drift "+cl)
    receipt=Path("knowledge/integrations")/(claim+".json")
    rec=json.loads(receipt.read_text())
    digest=m["changes"][cl]
    require(rec["change_id"]==cl and rec["candidate_sha256"]==digest==r["candidate_digest"] and rec["source_commit"]==host and rec["build_status"]=="integrated_host_pass","receipt binding "+cl)
    require(sha(receipt)==r["resolution_revision"] and all(sha(Path(f))==v for f,v in rec["evidence"].items()),"receipt evidence hash "+cl)
    candidate=check_manifest(cl,claim,digest)
    modules=[x for x in m["modules"] if x["change"]==cl]
    require(modules,"missing modules")
    for x in modules:
        source=Path(x["path"])
        require(sha(source)==x["source_sha256"]==host_hashes[str(source)] and subprocess.check_output(["git","show",host+":"+str(source)])==source.read_bytes(),"host/source mismatch "+str(source))
        original=(candidate/source.name).read_text().splitlines(keepends=True)
        normalized=[]
        for line in original:
            a=re.fullmatch(r"import (\w+)\n",line)
            if a and a.group(1) in modulemap:
                line="import "+modulemap[a.group(1)]+"\n"
                renames+=1
            normalized.append(line)
        integrated=source.read_text().splitlines(keepends=True)
        k=0
        extra=[]
        for line in integrated:
            if k<len(normalized) and line==normalized[k]:
                k+=1
            else:
                extra.append(line)
        require(k==len(normalized) and len(extra)==2 and all(l.startswith("--") for l in extra),"nonverbatim comparison source "+str(source))
    print("CNNA_COMPARISON_CHECK",cl,len(modules),sha(receipt),flush=True)
    commands.append(change_args("chatgpt",cl,"verified",resolution_revision=sha(receipt),note=f"Independent comparison integration countercheck: {len(modules)} modules equal accepted candidate except two documented comment lines per file and necessary intra-candidate import renames. Exact host source hashes and immutable receipt evidence checked; owner host source 35bb12ab, targeted native 1203 and comparison 4944 jobs exit 0. 213 endpoint axiom outputs plus three renamed instance records via raw owner supplement (Lean.collectAxioms, module identity, exit 0); allowed comparison axioms only. No new independent comparison kernel replay/full export; static catalogue check and host evidence, comparison layer only, not native or paper release. Claude to close exact receipt."))
require(renames==11,"unexpected total import renames")
for c in commands: check_review_args(*c)
for c in commands: run_review(*c)
run_review("conflicts","--assert-clear")
for line in git("ls-files","--others","--exclude-standard").splitlines():
    if line.startswith("knowledge/events/chatgpt/"):
        print("CNNA_PUBLISH_FILE "+json.dumps({"path":line,"content":Path(line).read_text()}),flush=True)
