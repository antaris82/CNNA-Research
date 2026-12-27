"""Independent review harness for ec9e08f6 (Claude). Local objects only, never pushes."""
import sys, json, time, copy, tempfile, os
from pathlib import Path
sys.path.insert(0,'/home/claude/qrev/wt-test/knowledge')
import publication_queue as q
g=q.Git('/home/claude/qrev/repo')
def nopush(*a,**k): raise SystemExit('push attempted')
g.cas=nopush; g.atomic_publish=nopush
OUT=[]
def rec(name,want,fn):
    t=time.time()
    try: fn(); got,msg='ACCEPT',''
    except q.QueueError as e: got,msg='REFUSE',str(e)
    except Exception as e: got,msg='CRASH',type(e).__name__+': '+str(e)
    ok= got==want
    print(('ok  ' if ok else 'DEV ')+f'{name:52s} want={want} got={got} {time.time()-t:5.1f}s {msg[:150]}',flush=True); OUT.append((name,want,got,msg))
CTL=g.text('rev-parse','refs/remotes/origin/publication/control'); MAINR=g.text('rev-parse','refs/remotes/origin/main')
LIVE={q.MAIN:MAINR,q.CONTROL:CTL}
S=q.state_at(g,LIVE)
def pub_commit(bid): return g.text('log','--first-parent','--diff-filter=A','--format=%H',CTL,'--',f'gates/{bid}.log')
def env_of(ref): return g.text('rev-parse','refs/remotes/origin/'+ref.removeprefix('refs/heads/'))
def req(actor,t):
    ref=q.INBOX+actor+'/'+t; return q.read_json(g.file(env_of(ref),q.REQUEST),ref)
