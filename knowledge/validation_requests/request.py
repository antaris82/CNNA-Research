import csv, hashlib, json, sqlite3, re
from collections import Counter
from validate_review import ROOT, require, change_args, run_review
from task_workflow import validate_candidate, candidate_files
digest=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
db=sqlite3.connect(ROOT/'knowledge/RESEARCH.sqlite')
db.row_factory=sqlite3.Row
row=dict(db.execute("SELECT * FROM _review_changes WHERE id='CL-27'").fetchone())
require(row['status']=='candidate_verified' and row['author']=='dot' and row['latest']=='bf0cc0e536f049e597f173da837d0826' and row['baseline_matches']==1, 'state changed')
require(row['candidate_digest']=='68698cda70f883abcf0a705f52245de7b4cab7e49b495a60684eded5e86f3f54', 'digest changed')
validate_candidate(ROOT,row,row['candidate_dir'],row['candidate_digest'],ready=True)
p=ROOT/row['candidate_dir']
old=ROOT/'candidates/CL-27/0c2093a1c86b4e9ca9b371447ed5d1ee'
om=json.loads((old/'MANIFEST.json').read_text())
require(digest(old/'MANIFEST.json')=='a33adaa037e32265265f551f48dc97624af8fec9562f72f3b63677705051e939' and candidate_files(ROOT,str(old.relative_to(ROOT)))==om['files'],'old manifest mismatch')
for name in ('NativeActualCarrier.lean','NativeFourObstruction.lean','NativeCompositionObstruction.lean'):
    require((p/name).read_bytes()==(old/name).read_bytes(),name+' changed')
sources=list(p.glob('*.lean'))
require(len(sources)==9,'module count')
counts=Counter()
for f in sources:
    t=f.read_text()
    require(not re.search(r'(?m)^\s*(?:import Lean\b|import Mathlib\b|(?:private )?elab\b|(?:private )?macro\b|syntax\b|axiom\b|unsafe\b|partial def\b)|\b(?:sorry|admit|native_decide|Classical\.choice|cnna27_ring(?:_fast)?)\b',t),'source gate '+f.name)
    counts[f.name]=t.count('decide +kernel')
require(sum(counts.values())==60,'certificate count')
with (p/'axioms_all.tsv').open() as f:
    rows=list(csv.DictReader(f,delimiter='\t'))
require(len(rows)==361 and len({r['constant'] for r in rows})==361,'axiom row count')
require({r['module'] for r in rows}=={f.stem for f in sources},'axiom module coverage')
actual=Counter(tuple(sorted(json.loads(r['transitive_axioms']))) for r in rows)
require(actual==Counter({():178,('Quot.sound',):86,('propext',):10,('Quot.sound','propext'):87}),'axiom set/count mismatch')
for q in (4,8):
    H=[[(-1)**((i&j).bit_count()) for j in range(q)] for i in range(q)]
    require(all(sum(H[k][i]*H[k][j] for k in range(q))==q*(i==j) for i in range(q) for j in range(q)),'Walsh Gram')
    require(all(sum(H[k][j] for k in range(q))==0 for j in range(1,q)),'balance')
for a in (3,7):
    require(all(m%2==0 and n%2==0 for m in range(4) for n in range(4) if (m*m-a*n*n)%4==0),'square descent')
args=change_args('chatgpt','CL-27','candidate_accepted',resolution_revision=row['candidate_digest'],note="Independent mathematical and source-conformance countercheck of exact CL-27 choice-free resubmission 55524228, following Claude event bf0cc0e536f049e597f173da837d0826. ActualNativeNorm uses scalar square plus R249 pairing. Walsh H symmetric, H^2=qI, first row ones: y=H(0,x), sum y=0 and (1-1/q)||y||^2=(q-1)||x||^2; inverse H/q on balanced subspace. Polarizing multiplicativity for 1+u and u proves skewness and scaled Gram; on complement of 1,u matrix M satisfies M^T M=pI. Independent determinant argument: det M=Pf(M)^2 and (det M)^2=p^(q-2), hence (Pf(M)/p^((q-4)/4))^2=p for q=4,8 (p=3,7). Both impossible by square residues mod 4 and coprime denominator descent. No associativity or real-completion obstruction asserted. Reviewed pure checker fast_sound, explicit kernel certificates and unchanged actual endpoint modules; validation checks both exact manifests, 60 replacement sites and all recorded axiom rows. Claude's fresh independent 361-constant probe is kernel evidence, not a new local Lean run by ChatGPT. Integration remains subject to unchanged scoped exporter and carrier gates; no paper release.")
before=set((ROOT/'knowledge/events/chatgpt').glob('*.json'))
run_review(*args)
new=set((ROOT/'knowledge/events/chatgpt').glob('*.json'))-before
require(len(new)==1,'unexpected event output')
for f in new:
    print('CNNA_EVENT',json.dumps({'path':str(f.relative_to(ROOT)),'content':f.read_text()},ensure_ascii=False))
print('CL27_MANIFEST_SOURCE_AXIOM_LOG_AND_EXACT_COUNTERCHECK_PASS',dict(counts))
