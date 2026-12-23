"""Reproduce the finite controls in reviews 8, 8.1 and 9 from the checked tree."""
from pathlib import Path
import subprocess as sp
import sys
root = Path(__file__).resolve().parent
def run(file):
    return sp.check_output([sys.executable, "-B", str(root/file)],cwd=root)
if __name__ == "__main__":
    print(run("check_review8.py").decode(),end="")
    for name in ("pause_recheck","arrival_check","net_independent","experiment_check"):
        data = run("numerics/"+name+".py")
        if data != (root/"evidence"/(name+"_9.log")).read_bytes():
            raise SystemExit("output mismatch in "+name)
        print(name,"OK")
    if run("numerics/timing_table.py") != (root/"evidence/completions_9.csv").read_bytes():
        raise SystemExit("completion table differs")
    print("6000-block table OK")
    print("Finite controls only. Use replay.py separately for the Lean checks.")
