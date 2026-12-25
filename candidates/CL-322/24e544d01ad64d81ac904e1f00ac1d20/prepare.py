import sys, pathlib as P, subprocess as S, hashlib, collections, re, tomllib
C=P.Path(sys.argv[1]).resolve();W=P.Path(sys.argv[2]).resolve()
R='e43c4db46ade7de13253370d911426d110a5684b'
B='a99521bdc2a29e6600c582cac4147a317f37398a'
H='f904a67a4f30476a6aecf5560bdcd3f1c4cdafd4'
def git(*args):return S.check_output(['git',*args])
def get(r,f):return git('show',r+':'+f)
def sha(b):return hashlib.sha256(b).hexdigest()
def exists(r,f):return S.run(['git','cat-file','-e',r+':'+f],stderr=S.DEVNULL).returncode==0
assert git('cat-file','commit',R).strip()
files=git('ls-tree','-r','--name-only',R).decode().splitlines()
idx=collections.defaultdict(list)
for f in files:
 if f.endswith('.lean') and f.startswith('knowledge/reports/'):idx[P.Path(f).stem].append(f)
for f in files:
 if f.startswith("candidates/CL-291/") and f.endswith(".lean"):idx[P.Path(f).stem].append(f)
known={'NativeDecimal','DriverArguments','DecimalSpec','Demo','Gain'}
seen=set();order=[];stock=set()
def visit(m):
 if m in seen:return
 seen.add(m)
 if '.' in m and m not in idx:stock.add(m);return
 paths=idx[m]
 assert len(paths)==1,(m,paths)
 f=paths[0];body=get(R,f)
 for line in re.findall(r'^import\s+([^\n]+)',body.decode(),re.M):
  for dep in line.split():visit(dep)
 canonical='not-on-main'
 if exists(H,f):
  assert get(B,f)==get(H,f)==body,(m,f,'canonical source changed')
  canonical='same-at-claim-and-replay'
 else: assert not exists(B,f),(m,f,'removed from main')
 if m in known:
  assert (C/'src'/f'{m}.lean').read_bytes()==body,(m,'candidate differs')
 if m=='JointStep':
  alias='PHASE_III/Phase3_0261/CL288JointStep.lean'
  assert get(R,alias)==get(B,alias)==get(H,alias)==body
  stock.add('Phase3_0261.CL288JointStep')
  (W/'flat'/f'{m}.lean').write_text('import Phase3_0261.CL288JointStep\n')
 else:(W/'flat'/f'{m}.lean').write_bytes(body)
 order.append((m,f,sha(body),canonical,'target' if m in known else 'support'))
for m in ('DecimalSpec','Demo','Gain'):visit(m)
(W/'flat').mkdir(exist_ok=True)
(C/'build-order.tsv').write_text(''.join(f'{m}\t{f}\t{k}\n' for m,f,h,s,k in order))
(C/'source-pins.tsv').write_text(''.join(f'{m}\t{h}\t{R}\t{f}\t{s}\t{k}\n' for m,f,h,s,k in order))
(C/'stock-modules.txt').write_text('\n'.join(sorted(stock))+'\n')
print(len(order),'study/target modules;',len(stock),'direct production modules')
