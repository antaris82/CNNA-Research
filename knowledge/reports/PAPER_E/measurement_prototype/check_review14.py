"""Finite controls for the live source, time tags, backdating and earlier tests."""
from check_review10 import root, require, run
import sys
import subprocess as sp
from hashlib import sha256
if __name__ == "__main__":
    log = run("live14/check_live.py", capture=True)
    require(log == (root/"evidence/review14/control.log").read_bytes(), "one causal run")
    data = sp.check_output([sys.executable,"-B",str(root/"live14/check_live.py"),"--trace"])
    require(data == (root/"evidence/review14/trace.csv").read_bytes(), "trace samples")
    require(sha256(data).hexdigest().encode() in log,"trace checksum")
    print(log.decode(),end="",flush=True)
    run("live14/check_returns.py")
    run("check_review13.py")
