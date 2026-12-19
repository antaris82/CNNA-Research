"""Run from a native Lean environment with the CL-101 and CL-109 imports built."""
import os
from pathlib import Path
from shutil import copyfile
from subprocess import run
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
env = dict(os.environ)
roots = [str(Path(p).resolve()) for p in env.get('LEAN_PATH', '').split(os.pathsep) if p]
with TemporaryDirectory() as work:
    env['LEAN_PATH'] = os.pathsep.join([work, *roots])
    def check(*args):
        job = run(['lean', '-j2', *args], cwd=work, env=env, stdout=-1, stderr=-2, text=True)
        if job.returncode:
            raise SystemExit(job.stdout)
        return job.stdout
    for name in ['CL176SharedClockDraft', 'CL177LimitSupportDraft']:
        copyfile(here.parent / (name+'.lean'), Path(work) / (name+'.lean'))
        log = check('-o', name+'.olean', name+'.lean')
        if log:
            raise SystemExit(log)
    copyfile(here/'Audit.lean.txt', Path(work)/'Audit.lean')
    log = check('Audit.lean')
    if log != (here/'axioms.log').read_text():
        raise SystemExit('Axiom log differs from the checked snapshot.\n'+log)
    print('Two drafts built. All 30 public declarations match the recorded axiom log.')
