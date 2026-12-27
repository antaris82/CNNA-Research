import os,subprocess,pathlib,time,hashlib,psutil,json
W=pathlib.Path(__file__).parent
env=dict(os.environ,PATH='/workspace/scratch/ff73af9252b4/toolchains/lean-4.35.0-linux/bin:'+os.environ['PATH'],LEAN_NUM_THREADS='1')
env['LEAN_PATH']=str(W/'oleans-final')+':'+subprocess.check_output(['lake','env','printenv','LEAN_PATH'],env=env,text=True).strip()
(W/'oleans-final').mkdir(exist_ok=True)
def oom():
 for s in pathlib.Path('/proc/vmstat').read_text().splitlines():
  if s.startswith('oom_kill '):return int(s.split()[1])
def run(label,cmd):
 log=W/(label+'.log');start=time.monotonic();before=oom();peak=0;avail=psutil.virtual_memory().available
 with log.open('wb') as f:
  p=subprocess.Popen(cmd,stdout=f,stderr=subprocess.STDOUT,env=env)
  proc=psutil.Process(p.pid)
  while p.poll() is None:
   try:qs=[proc]+proc.children(recursive=True)
   except (psutil.NoSuchProcess,psutil.AccessDenied):qs=[]
   rss=0
   for q in qs:
    try:rss+=q.memory_info().rss
    except (psutil.NoSuchProcess,psutil.AccessDenied):pass
   peak=max(peak,rss);avail=min(avail,psutil.virtual_memory().available);time.sleep(.25)
  rc=p.wait()
 data={'label':label,'cmd':cmd,'exit':rc,'seconds':round(time.monotonic()-start,3),'peak_sampled_rss':peak,'min_host_available':avail,'oom_before':before,'oom_after':oom(),'sha256':hashlib.sha256(log.read_bytes()).hexdigest(),'bytes':log.stat().st_size,'cgroup_readable':pathlib.Path('/sys/fs/cgroup/memory.events').is_file()}
 with (W/'final-monitor.tsv').open('a') as f:f.write(json.dumps(data)+'\n')
 print(label,rc,data['seconds'],data['peak_sampled_rss'],data['oom_before'],data['oom_after'],flush=True)
 if rc:
  print(log.read_text(errors='replace')[-10000:],flush=True)
  if rc in (137,-9) or '137' in log.read_text(errors='replace'):
   try:
    x=subprocess.run(['dmesg','--level=err,warn'],capture_output=True,text=True,timeout=10)
    (W/'oom-diagnostics.txt').write_text(str(x.returncode)+'\n'+'\n'.join(y for y in x.stdout.splitlines() if any(k in y.lower() for k in ('out of memory','oom-kill','killed process')))+'\n'+x.stderr)
   except Exception as e:(W/'oom-diagnostics.txt').write_text(str(e))
  raise SystemExit(1)
mods=['SharedCost','SharedArchive','SharedRegressions','CalibratedBudget']
run('final-stock-check',['lake','--wfail','--no-cache','--no-build','--no-ansi','build','Phase3_0265.PreludeFunding','Phase3_0198.GenesisDRPRecordLogic'])
for m in mods:run('final-build-'+m,['lean','-j1','-DwarningAsError=true','-R',str(W/'src'),'-o',str(W/'oleans-final'/f'{m}.olean'),str(W/'src'/f'{m}.lean')])
for m in mods:run('final-kernel-'+m,['leanchecker',m])
run('final-endpoints',['lean','-j1','-DwarningAsError=true',str(W/'Endpoints.lean')])
