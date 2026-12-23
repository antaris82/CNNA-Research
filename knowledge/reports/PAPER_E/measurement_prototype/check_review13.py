"""Finite controls for the linked source, time tags, backdating and earlier tests."""
from check_review10 import root, require, run
import sys
import subprocess as sp
from hashlib import sha256
if __name__ == "__main__":
    log = run("link13/check_link.py", capture=True)
    require(log == (root/"evidence/review13/control.log").read_bytes(), "linked clocks")
    data = sp.check_output([sys.executable,"-B",str(root/"link13/check_link.py"),"--trace"])
    require(data == (root/"evidence/review13/trace.csv").read_bytes(), "trace samples")
    require(sha256(data).hexdigest().encode() in log,"trace checksum")
    print(log.decode(),end="",flush=True)
    run("check_review12.py")
