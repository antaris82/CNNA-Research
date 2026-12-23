"""Review 16 controls and all linked earlier checks."""
from check_review10 import root, require, run
if __name__ == "__main__":
    log = run("unit16/check_backaction.py", capture=True)
    require(log == (root/"evidence/review16/control.log").read_bytes(), "contact and marker checks")
    print(log.decode(),end="",flush=True)
    run("check_review15.py")
