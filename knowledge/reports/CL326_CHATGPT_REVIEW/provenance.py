import hashlib,json,pathlib,subprocess,sys
from collections import Counter
root=pathlib.Path.cwd(); C=root/'candidates/CL-326/19992b8dac1d454eb3aedd570052d17a'; sha=lambda b:hashlib.sha256(b).hexdigest()
base='c4d2d951e80adddb3e4a5bbb3e435ec13bb1043e'; replay='3c2bc9ec32a36b62164d07fce1dc75ee4bca0c9b'; head=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
def manifest(p,expected):
    assert sha(p.read_bytes())==expected,(p,'manifest')
    obj=json.loads(p.read_bytes())
    for name,h in obj['files'].items():assert sha((p.parent/name).read_bytes())==h,(p,name)
    return len(obj['files'])
n=manifest(C/'MANIFEST.json','79024df79421279a22beb93c2331800262db1114b0e7da801e910adde71bfcc3');print('candidate manifest files:',n,flush=True)
support=json.loads((C/'support-manifest.json').read_bytes());print('support files:',{k:manifest(root/v['path'],v['digest']) for k,v in support.items()},flush=True)
pins={}; trans=[]
for f in sorted(C.glob('transitive-pins-*.tsv')):
    for line in f.read_text().splitlines():
        h,m,p=line.split('\t');assert p not in pins or pins[p]==h; pins[p]=h; trans.append(m)
for name in ['stock-audit-pins.tsv','support.tsv']:
    for line in (C/name).read_text().splitlines():
        h,p=line.split('\t');assert p not in pins or pins[p]==h; pins[p]=h
for p,h in pins.items():assert sha((root/p).read_bytes())==h,(p,'worktree')
print('distinct exact source pins:',len(pins),'transitive production:',len(trans),flush=True)
for commit in [base,replay,head]:
    proc=subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    try:
        for p,h in pins.items():
            proc.stdin.write((commit+':'+p+'\n').encode());proc.stdin.flush()
            row=proc.stdout.readline().split();assert len(row)==3 and row[1]==b'blob',(commit,p,row)
            b=proc.stdout.read(int(row[2]));assert proc.stdout.read(1)==b'\n';assert sha(b)==h,(commit,p)
    finally:proc.stdin.close();proc.wait()
    assert proc.returncode==0
    print('all pins match',commit,flush=True)
for line in (C/'stock-log-sha256.txt').read_text().splitlines():
    h,name=line.split();p=pathlib.Path(name); shards=sorted(C.glob(p.stem+'-*.log'));assert sha(b''.join(x.read_bytes() for x in shards))==h,(name,'concat');print('sealed log digest matches',name,flush=True)
print('PROVENANCE_PASS',flush=True)
