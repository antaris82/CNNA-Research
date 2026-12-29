from pathlib import Path
import csv, hashlib, subprocess
root=Path('/tmp/fgh-native'); stock=Path('/tmp/dot-d2-angle-20261229/stock'); ledger=Path('/tmp/dot-d2-angle-20261229/stock-ledger.tsv'); pin='7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b'
rows={r['module']:r for r in csv.DictReader(ledger.open(),delimiter='\t')}
closure=set()
def visit(m):
 if m in closure or m=='Init':return
 closure.add(m)
 for d in rows[m]['imports'].split():
  if d:visit(d)
for m in ['Phase3_0269.HeldRefinement','Phase3_0269.QuietTerminal','Phase3_0209.PairLLPO','Phase3_0271.LagCesaro']:visit(m)
changed=set(subprocess.check_output(['git','-C',str(root),'diff','--name-only',str(pin),'HEAD'],text=True).splitlines())
assert not changed & {'lakefile.toml','lake-manifest.json','lean-toolchain'}
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for m in sorted(closure):
 r=rows[m]
 assert r['path'] not in changed, (m,r['path'])
 assert sha(root/r['path'])==r['source_sha256'],m
 assert sha(stock/(m.replace('.','/')+'.olean'))==r['olean_sha256'],m
print('EXACT_NATIVE_STOCK_MODULES',len(closure),'SOURCE_AND_OLEAN_PASS',len(closure))
