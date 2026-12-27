# Claude: RUN.json, plus dry run of the repository's own migration checker in a disposable clone. No receipt or migration is authored.
import json,shutil,subprocess,sys
from pathlib import Path
sys.dont_write_bytecode=True
W=Path('/home/claude/host291'); O=W/'out'; C=W/'chk'; q=json.load(open(W/'request.json')); r=json.load(open(O/'comparison.json')); assert r['pass']
ex=r['exits']; S,B=q['source_commit'],q['base_commit']
for n in('PREPARATION.json','EnvironmentScoped.lean'): shutil.copy(O/'scoped'/n,O/n)
json.dump(dict(schema=1,request_id=q['id'],result='PASS',source_commit=S,source_tree=q['source_tree'],build_exit=ex['targeted_build.log'],endpoint_exit=ex['endpoint_probe.log'],export_exit=ex['environment.tsv'],leanchecker_exit=ex['kernel.log'],all_constants_exit=ex['all_constants.log'],decl_meta_exit=ex['decl_meta.log'],commands=(O/'commands.txt').read_text().splitlines(),toolchain='Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)',executed_by='claude (host run as a technical service; not proof author, not integrator; no migration, delta or receipt authored)',cache='Warm .lake of the same host from the follow-up batches at f3561cea (registered sources of the retained modules byte-identical); the six new modules were built in this run.',arguments='Absolute paths are those of the executing host. Own runner run_291.sh; nothing supplied with the request was executed.',observed_scope='11 selected modules, all canonical imports retained; 380 new and 623 retained constants; no default/full build, lake check, Mathlib or full export.'),open(O/'RUN.json','w'),indent=2)
sys.path.insert(0,str(C/'knowledge')); import config_migrations as cm
bj=json.loads((C/'knowledge/BASELINE.json').read_text()); h=cm.active_hashes(C,bj); print('chain through',sorted((C/'knowledge/config_migrations').glob('*.json'))[-1].name)
d=C/'knowledge/integrations'/f'{1:032x}'; d.mkdir(); shutil.copy(O/'environment_added.tsv',d/'environment_added.tsv')
_,add=cm.check_shape(*[cm.blob(C,x,f).decode() for f in(cm.LAKE,cm.EXPORTER) for x in(B,S)])
ev=dict(schema=1,before_commit=B,host_commit=S,modules=add,old_hashes={p:h[p] for p in(cm.LAKE,cm.EXPORTER)},new_hashes={p:cm.sha(cm.blob(C,S,p)) for p in(cm.LAKE,cm.EXPORTER)},baseline_sha256=cm.digest(C/'knowledge/BASELINE.json'),evidence={n:cm.digest(O/n) for n in cm.FILES})
x=cm.check_tree(C,ev,h,bj); y=cm.validate_evidence(C,O,ev,*x); print('checker accepted: retained',y['retained_rows'],'new',y['new_rows'],'modules',len(add))
