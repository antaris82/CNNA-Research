import pathlib,subprocess,time,os,sys,re
w=pathlib.Path(sys.argv[1]);c=pathlib.Path(sys.argv[2])
proofs=['import NativeRingMacro','open CSR CRing LocalStar','set_option maxHeartbeats 2000000','set_option maxRecDepth 8192']
with (c/'negative-controls.log').open('w') as log:
 for f in sorted((c/'tests').glob('*.lean.txt')):
  if f.name.startswith(('AxiomAudit','ExplicitFalse')):continue
  p=w/f.name.removesuffix('.txt');p.write_bytes(f.read_bytes())
  t=time.monotonic();r=subprocess.run(['lean','-j1','-DwarningAsError=true',str(p)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=os.environ,timeout=90)
  out=r.stdout.decode()
  print(f'{f.name}\t{time.monotonic()-t:.3f}s\texit={r.returncode}\n{out}',file=log,flush=True)
  assert r.returncode==1 and 'Tactic `rfl` failed' in out and 'case ok' in out and 'true' in out and 'heartbeat' not in out and 'unknown' not in out,(f,out)
  expr=out.split('⊢ ')[-1].strip()
  assert re.search(r'=\s*true\s*$',expr),expr
  expr=re.sub(r'=\s*true\s*$','= false',expr)
  proofs.append('example : '+expr+' := by decide +kernel')
  print('Kernel certificate rejection recorded.',file=log)
 print('PASS 4 incorrect equations rejected at certificate reduction, not resource limits or parser errors.',file=log)
p=w/'ExplicitFalse.lean';p.write_text('\n\n'.join(proofs)+'\n')
(c/'tests/ExplicitFalse.lean.txt').write_bytes(p.read_bytes())
r=subprocess.run(['lean','-j1','-DwarningAsError=true',str(p)],capture_output=True,text=True,env=os.environ)
(c/'explicit-false.log').write_text(r.stdout+r.stderr+f'EXIT {r.returncode}\n')
assert r.returncode==0,(r.stdout,r.stderr)
