import sys, pathlib,subprocess,time,os
work=pathlib.Path(sys.argv[1]); out=pathlib.Path(sys.argv[2]); modules=sys.argv[3:]
for m in modules:
 start=time.monotonic()
 proc=subprocess.run(['lean','-j1','-DwarningAsError=true','-o',str(out/(m+'.olean')),m+'.lean'],cwd=work,env=os.environ,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 print(f'{m}\t{time.monotonic()-start:.3f}s\texit={proc.returncode}',flush=True)
 if proc.stdout:print(proc.stdout.decode(),end='',flush=True)
 if proc.returncode or proc.stdout:sys.exit(1)
