"""Read pinned Git objects without modifying the checkout."""
from pathlib import Path
import hashlib
import io
import subprocess

if not __debug__:
    raise SystemExit("Run Python without optimization.")
folder = Path(__file__).resolve().parent
repo = folder.parents[2]
snapshot = "1f91a2127cb34fcc04724cb8ab4554310972d50e"
new_pin = "0e2e717c45d7fe7471ee9a5ae7654a837e85e4d1"
new_dir = "candidates/staging/chatgpt/cl397-fta-a6374033/lean/"


def git(*args, data=None):
    return subprocess.check_output(["git", "-C", str(repo), *args], input=data)

def read(pin, path):
    return git("show", pin + ":" + path)

def digest(b):
    return hashlib.sha256(b).hexdigest()

def batch(queries):
    raw = git("cat-file", "--batch", data=("".join(q + "\n" for q in queries)).encode())
    f = io.BytesIO(raw)
    for q in queries:
        header = f.readline().decode().strip().split()
        assert len(header) == 3 and header[1] == "blob", (q, header)
        sha, _, size = header
        b = f.read(int(size))
        assert hashlib.sha1(("blob " + size + "\0").encode() + b).hexdigest() == sha
        assert f.read(1) == b"\n"
        yield sha, b
    assert not f.read()
