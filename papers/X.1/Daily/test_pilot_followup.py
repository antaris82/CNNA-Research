"""Synthetic next report using the real frozen pilot. Never writes to the source repository."""
from pathlib import Path
import tempfile, os, subprocess, sys, json
import observe as o

root=Path(sys.argv[1]).resolve()
with tempfile.TemporaryDirectory() as tmp:
    repo=Path(tmp)/'copy'
    subprocess.run(['git','clone','-q','--local','--shared','--no-checkout',str(root),str(repo)],check=True)
    env=dict(os.environ,GIT_AUTHOR_NAME='Fixture',GIT_COMMITTER_NAME='Fixture',
             GIT_AUTHOR_EMAIL='test@example.invalid',GIT_COMMITTER_EMAIL='test@example.invalid')
    def git(*args):
        return subprocess.check_output(['git',*args],text=True,cwd=repo,env=env).strip()
    def commit():
        git('add','papers')
        tree=git('write-tree')
        return git('commit-tree',tree,'-p',o.PILOT,'-m','synthetic continuation')
    def reject(s):
        try: o.snapshot(repo,s,day)
        except ValueError: return
        raise AssertionError('malformed report accepted')
    path=repo/o.PREFIX
    for f in o.PILOT_FILES:
        (path/f).parent.mkdir(exist_ok=True,parents=True)
        (path/f).write_bytes(o.git(root,'show',o.PILOT+':'+o.PREFIX+f))
    previous='2026-12-30.tsv'
    old=path/'refs'/previous
    day='2026-12-31'
    end='2026-12-31T04:00:00Z'
    t=o.timestamp(end)
    r=path/'refs'/(day+'.tsv')
    r.write_bytes(old.read_bytes().replace(b'2026-12-30T05:38:25Z',end.encode()))
    when,now=o.refs(r.read_bytes())
    o.check(when==t,'incorrect time')
    c=path/'commits'/(day+'.tsv')
    c.parent.mkdir()
    main=set(git('rev-list',now[o.MAIN]).splitlines())
    lines=[o.HEADER]
    for h,at in sorted(o.history(root,now.values()).items()):
        if t-o.DAY < at <= t:
            lines.append('\t'.join([h,o.z(at),o.URL+h,str(int(h in main)),'1','known']))
    c.write_text('\n'.join(lines)+'\n')
    marker=dict(status='complete',previous=previous,paper_ref=o.SERIES,
                refs_sha256=o.digest(r.read_bytes()),commits_sha256=o.digest(c.read_bytes()),
                previous_refs_sha256=o.digest(old.read_bytes()))
    (path/(day+'.md')).write_text('\n'.join([now[o.MAIN],now[o.CONTROL],now[o.SERIES],
            '[R](refs/'+day+'.tsv) [C](commits/'+day+'.tsv)','<!-- X1-v1 '+json.dumps(marker)+' -->','']))
    one=commit()
    d=o.snapshot(repo,one,day)
    o.check(d['comparison']['overlap_seconds']==5905 and d['new_in_window']==0,'synthetic overlap')
    o.check(d['commits_in_window']==len(lines)-1,'synthetic window')
    pilot=path/'2026-12-30.md'
    original=pilot.read_bytes()
    pilot.write_bytes(original+b'\n<!-- X1-v1 {"status":"partial"} -->\n')
    reject(commit())
    pilot.write_bytes(original)
    c.write_bytes(c.read_bytes()+b'\n')
    reject(commit())
    o.check(o.snapshot(repo,one,day)==d,'pin drift')
    print('PASS synthetic successor of the real pilot. Overlap 5905 s, stable refs, altered pilot and altered table rejected.')

