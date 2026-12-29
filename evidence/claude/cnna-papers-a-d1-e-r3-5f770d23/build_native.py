import csv,os,re,subprocess,hashlib,sys,concurrent.futures as cf,time
R='d78726ea42cc091791aaee126b2063b10414bc37';H='/home/claude/cl242-host/';O='/home/claude/paperR3/ext/out/';S='/home/claude/paperR3/ext/src/'
L='/home/claude/lean/lean-4.35.0-linux/'
os.makedirs(O,exist_ok=True)
files=subprocess.run(['git','-C','/home/claude/cc-notes','ls-tree','-r','--name-only',R,'PHASE_III'],capture_output=True,text=True).stdout.split('\n')
mod={f[10:-5].replace('/','.'):f for f in files if f.endswith('.lean')}
tg=[x['module'] for x in csv.DictReader(open('/home/claude/paperR3/checks/E/modules.tsv'),delimiter='\t')]
def host(m): return os.path.exists(H+'.lake/build/lib/lean/'+m.replace('.','/')+'.olean')
dep={};src={}
st=[m for m in tg if not host(m)]
while st:
    m=st.pop()
    if m in dep: continue
    if m not in mod: print('no source',m); continue
    t=subprocess.run(['git','-C','/home/claude/cc-notes','show',f'{R}:{mod[m]}'],capture_output=True).stdout; src[m]=t
    d=[x for x in re.findall(r'^(?:public )?import (?:all )?([\w.]+)',t.decode(),re.M)]
    dep[m]=[x for x in d if not host(x) and x in mod]; st+=dep[m]
    p=S+m.replace('.','/')+'.lean'; os.makedirs(os.path.dirname(p),exist_ok=True); open(p,'wb').write(t)
print('to build',len(dep),flush=True)
env=dict(os.environ,LEAN_PATH=O+':'+open('/tmp/lpd1').read().strip())
def b(m):
    o=O+m.replace('.','/')+'.olean'
    if os.path.exists(o) and not os.path.islink(o): return m,0,'',0
    os.makedirs(os.path.dirname(o),exist_ok=True);t=time.time()
    r=subprocess.run([L+'bin/lean','-DwarningAsError=true','-o',o,S+m.replace('.','/')+'.lean'],capture_output=True,text=True,env=env,timeout=1500)
    return m,r.returncode,(r.stdout+r.stderr)[-300:],time.time()-t
done=set();run={};bad=[]
with cf.ThreadPoolExecutor(int(sys.argv[1])) as ex:
    while len(done)+len(bad)<len(dep):
        for m in dep:
            if m not in done and m not in run and m not in bad and all(d in done for d in dep[m]): run[m]=ex.submit(b,m)
        if not run: print('stuck',len(dep)-len(done)-len(bad)); break
        for f in cf.wait(run.values(),return_when=cf.FIRST_COMPLETED).done:
            m,rc,msg,t=f.result(); del run[m]
            if rc: bad.append(m); print('FAIL',m,msg,flush=True)
            else: done.add(m); 
            if t>40: print(m,round(t),flush=True)
print('done',len(done),'bad',bad); open('/home/claude/paperR3/built.txt','w').write(' '.join(sorted(done)))
