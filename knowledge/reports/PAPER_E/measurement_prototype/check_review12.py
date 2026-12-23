"""Run finite controls only. Use replay.py separately for the Lean checks."""
from check_review10 import root, require, run

if __name__ == "__main__":
    for name in ("source", "pilot", "clocks"):
        result = run("source12/check_"+name+".py",capture=True)
        require(result == (root/"evidence"/"review12"/(name+".log")).read_bytes(),name)
        print(result.decode(),end="",flush=True)
    run("check_review11.py")
