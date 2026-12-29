from pathlib import Path
import os,subprocess,concurrent.futures as cf,time,sys
root=Path(__file__).resolve().parent
os.chdir(root)
targets=Path('audit/modules.txt').read_text().splitlines()
lib=Path(os.environ['CNNA_LIB'])
logs=Path('audit/replays')
logs.mkdir(exist_ok=True)
def check(m):
    assert (lib/(m.replace('.','/')+'.olean')).exists()
    r=subprocess.run(['leanchecker','--verbose',m],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,env={**os.environ,'LEAN_NUM_THREADS':'1'})
    s=f'{m}: exit {r.returncode}\n'+r.stdout
    print(s.strip(),flush=True)
    if r.returncode or ('replaying '+m) not in r.stdout: raise RuntimeError(m)
    (logs/m).write_text(s)
waiting=set(targets)
with cf.ThreadPoolExecutor(int(os.environ.get('N_CHECKERS','2'))) as pool:
    jobs=[]
    while waiting:
        ready=[m for m in sorted(waiting) if (lib/(m.replace('.','/')+'.olean')).exists()]
        if not ready:
            if '--wait' not in sys.argv: raise ValueError(sorted(waiting))
            time.sleep(4)
            continue
        for m in ready:
            waiting.remove(m)
            jobs.append(pool.submit(check,m))
    for job in jobs:job.result()
log=''.join((logs/m).read_text() for m in targets)+f'PASS {len(targets)} native modules\n'
Path('audit/kernel.log').write_text(log)
print(log.splitlines()[-1])
