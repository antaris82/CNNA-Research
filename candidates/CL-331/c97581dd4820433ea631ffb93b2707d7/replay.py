# Replay from clean Git checkout at 7627d73d9cad5b101892fc3852e9a79f43879569.
# Usage: python3 replay.py /abs/candidate /abs/empty-scratch
import pathlib,hashlib,subprocess,sys,zipfile,io,os,re
C=pathlib.Path(sys.argv[1]).resolve()
W=pathlib.Path(sys.argv[2]).resolve()
W.mkdir(parents=True,exist_ok=True)
R=pathlib.Path.cwd()
B='028d19852b4b4320a85adb1cf2ea48ca9d2a0656'
T='7627d73d9cad5b101892fc3852e9a79f43879569'
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=R).decode().strip()==T
sha=lambda b:hashlib.sha256(b).hexdigest()
get=lambda rev,p:subprocess.check_output(['git','show',rev+':'+p],cwd=R)
production=[]
for f in sorted(C.glob('production-pins-*.tsv')):
    for l in f.read_text().splitlines():
        h,m,p=l.split('\t'); v=(R/p).read_bytes()
        assert sha(v)==h and get(B,p)==v==get(T,p),(m,p)
        production.append(m)
subprocess.run(['lake','build',*('+'+m for m in production)],cwd=R,check=True)
for group in ('funded','h17'):
    F=W/group/'flat'; O=W/group/'olean'; F.mkdir(parents=True);O.mkdir()
    src={}; archives={}
    for f in sorted(C.glob(group+'-support-*.tsv')):
        for l in f.read_text().splitlines():
            m,h,kind,rev,p,*extra=l.split('\t')
            if kind=='git': body=get(rev,p)
            else:
                if (rev,p) not in archives:archives[rev,p]=zipfile.ZipFile(io.BytesIO(get(rev,p)))
                body=archives[rev,p].read(extra[0])
            assert sha(body)==h,(m,p)
            src[m]=body
    new=(C/(group+'-new-order.txt')).read_text().splitlines()
    for m in new:src[m]=(C/'src'/(m+'.lean')).read_bytes()
    seen=set(); order=[]
    def visit(m):
        if m in seen or m not in src:return
        seen.add(m)
        for imp in re.findall(rb'^import\s+([^\n]+)',src[m],re.M):
            for dep in imp.decode().split():visit(dep)
        order.append(m)
    visit(new[-1]);assert seen==set(src)
    for m in order:(F/(m+'.lean')).write_bytes(src[m])
    env=dict(os.environ,LEAN_PATH=str(O)+':'+str(R/'.lake/build/lib/lean'))
    for m in order:subprocess.run(['lean','-j1','-DwarningAsError=true','-o',str(O/(m+'.olean')),m+'.lean'],cwd=F,env=env,check=True)
    for i in range(0,len(new),2):
        subprocess.run(['leanchecker','--verbose',*new[i:i+2]],cwd=F,env=env,check=True)
    for label in ('AxiomAudit','DependencyAudit','Endpoints'):
        p=W/group/(label+'.lean');p.write_bytes((C/(group+'-'+label+'.lean.txt')).read_bytes())
        with (W/group/(label+'.log')).open('w') as out:
            subprocess.run(['lean','-j1','-DwarningAsError=true',p.name],cwd=W/group,env=env,stdout=out,check=True)
subprocess.run([sys.executable,str(C/'controls.py')],check=True)
print('PASS')
