import pathlib,subprocess,os,json,concurrent.futures,time
w=pathlib.Path('/tmp/dot-cl324-work');order=json.loads((w/'order.json').read_text()); jobs={}
def build(m):
 for d in order[m]:jobs[d].result()
 t=time.monotonic();p=subprocess.run(['lean','-j1','-DwarningAsError=true','-o',str(w/'olean'/(m+'.olean')),m+'.lean'],cwd=w/'flat',stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=dict(os.environ,LEAN_NUM_THREADS='1'))
 if p.returncode or p.stdout:raise RuntimeError(m+'\n'+p.stdout.decode())
 return time.monotonic()-t
with concurrent.futures.ThreadPoolExecutor(2) as pool:
 for m in order: jobs[m]=pool.submit(build,m)
 for m in order:print(m,round(jobs[m].result(),3),'OK',flush=True)
print('EXIT 0')
