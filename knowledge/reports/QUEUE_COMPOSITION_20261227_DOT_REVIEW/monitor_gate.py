import subprocess,time,os,pathlib,json,sys,resource
w=pathlib.Path(sys.argv[1]); cmd=['python3','-E','-s','-B','knowledge/validate_event_publication.py','check','--base','db8e1a05ad9233d49fe85fdf6833f9d380678f33','--target','d1af740351351bc11f01505ed02118a27f7ca6ac'];
def contents(p):
 try:return pathlib.Path(p).read_text()
 except OSError as e:return str(e)
def snapshot():return {x:contents(x) for x in ['/proc/meminfo','/proc/vmstat','/proc/self/cgroup','/sys/fs/cgroup/memory.max','/sys/fs/cgroup/memory.events','/sys/fs/cgroup/memory.current']}
(w/'memory-before.json').write_text(json.dumps(snapshot(),indent=2));start=time.monotonic(); peak=0; minavail=2**63
with (w/'dot-real-gate.log').open('wb') as log,(w/'memory-samples.tsv').open('w',buffering=1) as samp:
 p=subprocess.Popen(cmd,stdout=log,stderr=subprocess.STDOUT); samp.write('elapsed_s\tprocess_tree_rss_bytes\tavailable_bytes\tglobal_oom_kill\n')
 while p.poll() is None:
  rows={}
  for f in pathlib.Path('/proc').glob('[0-9]*/status'):
   try:
    s=f.read_text(); v=dict(l.split(':',1) for l in s.splitlines() if ':' in l); rows[int(f.parent.name)]=(int(v['PPid']),int(v.get('VmRSS','0 kB').split()[0])*1024)
   except (OSError,ValueError,KeyError):pass
  ids={p.pid}
  while True:
   new=ids|{n for n,(pp,_) in rows.items() if pp in ids}
   if new==ids:break
   ids=new
  rss=sum(rows[n][1] for n in ids if n in rows); mem=dict(l.split(':',1) for l in contents('/proc/meminfo').splitlines() if ':' in l); avail=int(mem['MemAvailable'].split()[0])*1024; vm=dict(l.split() for l in contents('/proc/vmstat').splitlines() if len(l.split())==2);peak=max(peak,rss);minavail=min(minavail,avail);samp.write(f'{time.monotonic()-start:.3f}\t{rss}\t{avail}\t{vm.get("oom_kill","unknown")}\n');time.sleep(1)
 rc=p.wait(); dur=time.monotonic()-start
(w/'memory-after.json').write_text(json.dumps(snapshot(),indent=2)); out={'command':cmd,'exit':rc,'elapsed_seconds':dur,'peak_sampled_process_tree_rss_bytes':peak,'min_host_available_bytes':minavail,'child_maxrss_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss};(w/'dot-real-gate-driver.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out));sys.exit(rc if rc>=0 else 128-rc)
