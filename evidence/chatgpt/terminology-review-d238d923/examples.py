"""Replay the preserved study with the current Y.1 PDF in an isolated historical code checkout."""
import os, sys, json, subprocess, re
from pathlib import Path
assert __debug__
folder=Path(__file__).resolve().parent
papers=folder.parents[2]/'papers'
study=papers/'X.1'/'Study'
code=Path(sys.argv[1]).resolve()
env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1')
def compare(cmd,data,inp=None):
    out=subprocess.check_output([sys.executable,'-B',*map(str,cmd)],cwd=study,env=env,input=inp)
    assert out==(study/data).read_bytes(),data
    print(data,'identical')
compare(['reproduce.py'],'results.json')
compare(['check_catalogue.py',code],'catalogue.json')
s=(study/'check_examples.py').read_text()
assert s.count('CNNA_Y1R6_EN.pdf')==1
s=s.replace('CNNA_Y1R6_EN.pdf','CNNA_Y1R7_EN.pdf')
compare(['-',code],'examples.json',s.encode())
