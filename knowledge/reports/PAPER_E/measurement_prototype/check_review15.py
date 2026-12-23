"""Review 15 mode tests and the prior controls."""
from check_review10 import root, require, run
if __name__ == "__main__":
    log = run("unit15/check_units.py", capture=True)
    require(log == (root/"evidence/review15/control.log").read_bytes(), "unitary contact tests")
    print(log.decode(),end="",flush=True)
    run("check_review14.py")

