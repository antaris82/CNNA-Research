from pathlib import Path
import json, hashlib, sqlite3, re
from validate_review import review_args, run_review, check_review_args, git, require
base="2b83f171285ff59649d9d00473e27d2eb6da33ab"
targets=[["P53","05cc688e97746e2a4b8cec0daa5b9ea7d8ac314c9fb394eeac66ac7803441ff7","17ddd5af7d434446af5d5885be9315a0",11,"Independent block identity: write D=[[D11,D12],[D21,D22]] relative to P,Q. D²=D gives D21 D11+D22 D21=D21. For U=(2P-I)(2D-I), A=2D11-I, C=-2D21, B=I-2D22; hence CA=BC. Since A preserves ran P, induction gives CA^n=B^n C, n=0 supplies necessity and B0=0 sufficiency for every nonempty stack. If Cx=0 then (U-U^-1)x=2Cx=0 so U²x=x, all full/projected iterates remain in the cell. 6888 exact rational line-projection cases. Fixed P,D and Px=x, no arbitrary words or dimension claim. Halmos 1969 Two Subspaces, DOI 10.1090/S0002-9947-1969-0251519-5, and Kalman 1960 DOI 10.1016/S1474-6670(17)70094-8 bibliographic/context check: standard two-projection and observability background, no novelty inference."],["P55","8a471620ab384e83e5928120db7377b4ef3dcd6f1eb990d51be6f0556d5e17e0","e8630aeb0ffc475c9f4564529b48e4f4",21,"For the specified native P and W=I-2P, Wx=-x iff Px=x by cancellation of 2; Wx+x=2(I-P)x. Selfadjoint idempotent P gives <(I-P)x,Px-y>=0 for Py=y, so E(x-y)=E((I-P)x)+E(Px-y), nonnegative second term; factor four from homogeneity. Actual preparation letters and dark/protected endpoints retain their permitted operation hypotheses. 3375 exact integer coordinate checks of energy identity, each with seven nearest-point comparisons. Energy-preserving W not a reset or physical selection. Elementary projection/reflection literature context only."],["P57","f890ecb195ba413649b3b68cf0fd5d91fdb35fe6cd5d4305c3756e940748f5b8","428be044ae0e418282de1d8ef6e7f1ce",23,"Equal future views including n=0 define an equivalence stable under advance; any step-stable R refining present equality implies future equality by induction, so quotient is coarsest. Same view with next weights 4/9,1/9 forces one scalar r; interval intersection implies epsilon>=1/6 and r=5/18 attains it on that pair (exact Fraction check). Supplied right inverse of read gives unique reduced step iff all fibers have constant next read. Native 0118 alphabet conclusion uses pullback representative and extensionality, not unrestricted history. Pollock et al. PRL 120 040405 (2018), DOI 10.1103/PhysRevLett.120.040405, Definition and Theorem: causal-break and all-control condition is distinct from this fixed snapshot factorization; primary text rechecked, no identification with CP or Markovian dynamics."],["P86","431fbfecfe251ab5cb8a84140cf111042e223a7e7ca0a30216ca49961f40f08a","8407cb60529f443494d55bc98bf737b1",39,"Independent exact integer/Fraction recheck of source Boolean train lists: aperiodic lags [9,0,-3,0,1,0,-3,0,1] and [12,-1,-2,-1,0,1,0,-1,0,1,-2,1], equal pairwise, zero beyond support; slot squares all one. Exhausted sign/reversal/cyclic transformations: nine-pulse only negative rotation by 3, twelve-pulse none. Native ffDRPNext=-2a-3t/4, ffDRPEmit=-3a/4+7t/32 at g.arity=0,f=1; after three inputs t=-5/8; fourth emissions 157/256,-227/256; square gap 105/256. Five-step indexing from cl70_read_fourth, actual all-lag and slot-energy equality imply no predictor by substitution. Initial input differs at fourth pulse, not hidden-only delayed causation; no selection/Fourier theorem. Phasebook DOI 10.1007/s43670-025-00117-0 section 3.1 autocorrelation/intensity relation assumes no aliasing, not our native read; Beinert/Hasannasab DOI 10.1007/s10444-023-10059-7 abstract concerns phaseless dynamical-frame recovery and Prony with additional conditions, not same observation map. Literature context checked, no novelty claim."],["P91","780150b74cd259da8e862bb656eda8476a12fd1cacf52d0a8654214294f7f773","ce2412a7bf874f4d93926ed6737a5302",12,"For x(s)=c+s*l+s²*q even mean minus E(c) equals s²(E(l)+2<c,q>)+s⁴E(q); subtract t² times even expression at 1, giving -t²(1-t²)E(q). For affine comparator zero; discrepancy combination has nonnegative coefficients on d0,d±1 and negative on d±t for t²<=1, sum absolute weights 2, giving exact one-sided bound. t=0, ±1 degenerate; exact rigidity requires t!=0,t²!=1. t=1/2 gives 3E(q)<=32epsilon, t²=1/2 gives conditional E(q)<=8epsilon, not native probe synthesis. 21875 exact rational scalar cases including t=0 and 1 checked. Unit-control energy and inverse do not force cross-state pairing invariance: varying control changes pair by 1-(af+bg). Phasebook DOI 10.1007/s43670-025-00117-0 section 3 addresses phaseless reconstruction context only; not claimed solution."]]
sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
require(git("rev-parse","HEAD")==base,"base drift")
commands=[]
policy=json.loads(Path("knowledge/paper_scope.json").read_text())["profiles"]
with sqlite3.connect("knowledge/RESEARCH.sqlite") as db:
    db.row_factory=sqlite3.Row
    # Protected original legacy document: read only, do not infer dispositions from short labels.
    for row in db.execute("SELECT * FROM workflow_legacy_change_document"):
        print("CNNA_LEGACY_DOC_COLUMNS "+json.dumps(list(row.keys())),flush=True)
        for k in row.keys():
            v=row[k]
            if isinstance(v,bytes):
                v=v.decode("utf-8",errors="replace")
            if isinstance(v,str) and len(v)>1000:
                lines=v.splitlines()
                print("CNNA_LEGACY_DOC_LENGTH "+json.dumps({"field":k,"chars":len(v),"lines":len(lines)}),flush=True)
                # Full original if manageable, otherwise target neighborhoods.
                if len(v)<=80000:
                    for i,line in enumerate(lines,1):
                        print("CNNA_LEGACY_DOC_LINE "+json.dumps({"line":i,"text":line},ensure_ascii=False),flush=True)
                else:
                    indices=set()
                    for i,line in enumerate(lines):
                        if re.search(r"CL[- ]?(01|02|04|07|08|17)\b|R221|ten-name|3\.0203r|registry merge",line,re.I):
                            indices.update(range(max(0,i-3),min(len(lines),i+55)))
                    for i in sorted(indices):
                        print("CNNA_LEGACY_DOC_LINE "+json.dumps({"line":i+1,"text":lines[i]},ensure_ascii=False),flush=True)
            else:
                print("CNNA_LEGACY_DOC_FIELD "+json.dumps({"field":k,"value":v},ensure_ascii=False,default=str),flush=True)
    for id,rev,approval,n,note in targets:
        row=db.execute("SELECT * FROM _review_status WHERE target_kind='record' AND target_id=?",(id,)).fetchone()
        require(row is not None and row["revision"]==rev and row["claude_event"]==approval and row["claude_status"]=="approved" and row["release_status"]=="awaiting_countercheck" and row["source_matches"]==1,"profile drift "+id)
        ev=json.loads((Path("knowledge/events/claude")/(approval+".json")).read_text())
        require(ev["actor"]=="claude" and ev["phase"]=="review" and ev["target_id"]==id and ev["revision"]==rev and ev["state"]=="approved","approval mismatch "+id)
        require(policy[id]["revision"]==rev and policy[id]["classification"]=="native_complete","paper policy drift "+id)
        links=list(db.execute("SELECT p.change_id,p.link_role,ch.status FROM _review_paper_obligations p LEFT JOIN _review_changes ch ON ch.id=p.change_id WHERE p.record_id=?",(id,)))
        require(links and all(r["status"]=="closed" or r["link_role"]=="open_extension" for r in links),"unresolved proof "+id)
        anchors=list(db.execute("SELECT a.anchor_id,a.layer,a.path,a.source_sha256 FROM record_anchor_links l JOIN anchors a ON a.anchor_id=l.anchor_id WHERE l.record_id=?",(id,)))
        require(len(anchors)==n and all(a["layer"]=="native" and sha(Path(a["path"]))==a["source_sha256"] for a in anchors),"anchor mismatch "+id)
        print("CNNA_PROFILE_COUNTERCHECK",id,rev,approval,n,flush=True)
        commands.append(review_args("chatgpt","countercheck","record",id,rev,"confirmed",approval=approval,note=note+" Exact current approval and native source-bound anchors checked; required proof closed. No fresh kernel run or external peer review. Internal paper gate only."))
for c in commands: check_review_args(*c)
for c in commands: run_review(*c)
run_review("conflicts","--assert-clear")
for line in git("ls-files","--others","--exclude-standard").splitlines():
    if line.startswith("knowledge/events/chatgpt/"):
        print("CNNA_PUBLISH_FILE "+json.dumps({"path":line,"content":Path(line).read_text()}),flush=True)
