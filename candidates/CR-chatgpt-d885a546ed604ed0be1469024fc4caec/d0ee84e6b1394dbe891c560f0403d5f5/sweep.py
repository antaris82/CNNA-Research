from pathlib import Path
import subprocess as sp,re,sqlite3,sys,hashlib,collections,tomllib
out=Path(sys.argv[1])
reg={str(Path(lib.get("srcDir","."),*mod.split(".")).with_suffix('.lean')):mod for lib in tomllib.loads(Path('lakefile.toml').read_text())['lean_lib'] for mod in lib.get('globs',[])}
pat={
 'spin':'spin(?!e)|clifford|pauli|quatern|hamilton|bivector|half.?turn|central.?sign|central.?element|liftedunit',
 'matter':r'electron|positron|fermion|anticommut|dirac|weyl|charge|gauge|current|continuity|creation|annihilation|fock|\bCAR\b|grassmann',
 'light':'photon|helic|handed|polariz|polarisa|circular|maxwell|longitudin|transvers|sourceless|divergence|curl|radiat|wave.?equation|light.?cone|screen',
 'quantum':'hbar|planck|ℏ|frequency|frequenz|energy.?gap|gap.?energy|quantum|occupation|spectral|oscillat|ladder|quasi.?energy|phase.?rate|generator|commutator|mass.?shell|massless|rest.?mass',
 'time':'clock|tick|two.?time|proper.?time|time.?pair|time.?scale|history.?time|phase.?time|two.?rate|lag|rapidity|lorentz|boost|doppler|einstein|pythagor|sqrt|square.?root',
 'omega':'omega|haar|response|parent|child|reminimiz|completion|hilbert|treeR|rootless|r249|localstar|wold|dtn|holonomy',
 'signal':'flux|deposit|sibling|inlet|bank|debit|record|donor|res17|lag|delay|transport|cutoff|packet|energy|time.?density|contact'
}
pats={k:re.compile(v,re.I) for k,v in pat.items()}
files=sp.check_output(['git','ls-files','*.lean']).decode().splitlines()
counts=collections.Counter()
with (out/'inventory.tsv').open('w') as f:
 print('path','sha256','registered_module','topics',sep='\t',file=f)
 for p in files:
  data=Path(p).read_bytes()
  s=p+'\n'+data.decode()
  hits=[k for k,r in pats.items() if r.search(s)]
  counts.update(hits)
  print(p,hashlib.sha256(data).hexdigest(),reg.get(p,'-'),','.join(hits),sep='\t',file=f)
print('commit',sp.check_output(['git','rev-parse','HEAD']).decode().strip(),'Lean',len(files),'exact Lake glob paths',len(set(files)&reg.keys()),'topic counts',counts)
if not Path("knowledge/RESEARCH.sqlite").exists(): sys.exit(0)
db=sqlite3.connect('file:knowledge/RESEARCH.sqlite?mode=ro',uri=True)
for t in ['records','proof_obligations','_review_changes','anchors','threads']:
 n=0
 with (out/(t+'.tsv')).open('w') as f:
  for row in db.execute('select * from '+t):
   s=' '.join(map(str,row))
   hits=[k for k,r in pats.items() if r.search(s)]
   print(str(row[0]),','.join(hits),s[:520].replace('\n',' '),sep='\t',file=f)
   n+=1
 print(t,n)
