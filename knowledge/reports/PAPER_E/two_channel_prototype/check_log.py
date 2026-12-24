"""Reproduce the e43c4db4 Python controls offline with stock Python 3.10+.

Usage: python3 -B check_log.py [path/to/Review-e43c4db4.zip]

The historical inventory counts 498 modules. The archive adds three parser
modules. First reproduce the original failure. Then run the unmodified
Reviews 16 through 9 with only the Review 8 expected count and its checksum
updated in a disposable copy. No numerical target or Lean source changes.
These are finite controls, not a Lean replay or an analysis of raw lab data.
"""
import argparse
import hashlib
import io
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import zipfile


HERE = Path(__file__).resolve().parent
REVISION = "e43c4db46ade7de13253370d911426d110a5684b"
ZIP_HASH = "eaab13c0a61f13888201f3b088aed5cab1a9c1db72258dd77b74f8317476a54b"
MANIFESTS = {
    "measurement_prototype": (788, "0e0f69a94b2eed7a8622c46487ad49c2d11a1751c90707e0deb6982dddab5ea0"),
    "parser_reference": (4, "90f3f8c69988966fc8da71c9ca51caf4063a2d584b167020281778d2e53698cd"),
}
EXTRA = {"execproof/" + name + ".lean" for name in
         ("NativeDecimal", "DriverArguments", "DecimalSpec")}
CHECK = "check_review8.py"
BEFORE = b"require(len(modules)==len(set(x.stem for x in modules))==498,'module inventory')"
AFTER = BEFORE.replace(b"498", b"501")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(test, message):
    if not test:
        raise RuntimeError(message)


def verify(folder, count, checksum):
    raw = (folder / "SHA256SUMS").read_bytes()
    require(digest(raw) == checksum, "changed manifest in " + folder.name)
    fields = [line.split("  ", 1) for line in raw.decode("utf-8").splitlines()]
    names = {path for _, path in fields}
    require(len(names) == len(fields) == count, "wrong or duplicate entry count")
    entries = {p.relative_to(folder).as_posix() for p in folder.rglob("*") if p.is_file()}
    require(entries == names | {"SHA256SUMS"}, "unexpected files in " + folder.name)
    for expected, path in fields:
        require(digest((folder / path).read_bytes()) == expected, "mismatch in " + path)


def controls(archive):
    original = archive.read_bytes()
    require(digest(original) == ZIP_HASH, "expected the bundled e43c4db4 Git archive")
    with tempfile.TemporaryDirectory(prefix="paper-e-controls-") as work:
        with zipfile.ZipFile(io.BytesIO(original)) as z:
            require(z.comment == REVISION.encode("ascii"), "unexpected export revision")
            require(len(z.namelist()) == len(set(z.namelist())), "duplicate archive paths")
            z.extractall(work)
        paper = Path(work) / "knowledge/reports/PAPER_E"
        for name, (count, checksum) in MANIFESTS.items():
            verify(paper / name, count, checksum)
            print("Original manifest verified", name, count, flush=True)

        root = paper / "measurement_prototype"
        modules = [p for p in root.glob("*/*.lean") if p.parent.name != "evidence"]
        paths = {p.relative_to(root).as_posix() for p in modules}
        require(len(modules) == len({p.stem for p in modules}) == 501,
                "unexpected study inventory")
        require(EXTRA <= paths and len(paths - EXTRA) == 498, "unexpected parser inventory")
        env = {k: v for k, v in os.environ.items() if not k.startswith("PYTHON")}
        env["PYTHONNOUSERSITE"] = "1"
        probe = subprocess.run([sys.executable, "-B", CHECK], cwd=root, env=env,
                               capture_output=True, text=True)
        require(probe.returncode == 1 and
                probe.stderr.rstrip().endswith("RuntimeError: module inventory") and
                "mirror source pins verified" in probe.stdout, "unexpected original result")
        print("Reproduced original inventory failure with 498 + 3 modules", flush=True)

        source, manifest = root / CHECK, root / "SHA256SUMS"
        old, old_list = source.read_bytes(), manifest.read_bytes()
        require(old.count(BEFORE) == 1 and AFTER not in old, "inventory check changed")
        new = old.replace(BEFORE, AFTER)
        binding = (digest(old) + "  " + CHECK + "\n").encode("ascii")
        rebound = (digest(new) + "  " + CHECK + "\n").encode("ascii")
        require(old_list.count(binding) == 1, "unexpected source binding")
        new_list = old_list.replace(binding, rebound)
        source.write_bytes(new)
        manifest.write_bytes(new_list)
        verify(root, 788, digest(new_list))
        print("Temporary count changed to 501 with matching local checksum", flush=True)
        subprocess.run([sys.executable, "-B", "check_review16.py"], cwd=root,
                       env=env, check=True)
        verify(root, 788, digest(new_list))
        source.write_bytes(old)
        manifest.write_bytes(old_list)
        for name, spec in MANIFESTS.items():
            verify(paper / name, *spec)
    require(archive.read_bytes() == original, "archive changed during run")
    print("PASS finite checks for Reviews 8 through 16 with the disclosed inventory correction")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("archive", nargs="?", type=Path,
                     default=HERE / "archive" / "Review-e43c4db4.zip")
    controls(cli.parse_args().archive)
