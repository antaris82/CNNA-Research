"""Read the two submitted Lean records. This is a static consistency check, not a build."""
from collections import Counter
import csv
import io
import json
import re
import zipfile
from check_links import digest, read

first = "17dbb7f4d08fef28a6c0d467fe7c52b58c2f2c2c"
second = "4ce8e38a9bec3a34c797a82a12cbd3ae9ecfedd6"
d1 = "omega-wold-quadratic-1f91a212/"
d2 = "omega-polar-followup-1f91a212/"
evidence = "evidence/chatgpt/"
staging = "candidates/staging/chatgpt/"
archive = zipfile.ZipFile(io.BytesIO(read(second, evidence + d2 + "replay-29.zip")))

def audit(later, counts):
    def log(path):
        return archive.read("logs/" + path) if later else read(first, evidence + d1 + "logs/" + path)
    if later:
        for path in ["summary.json", "surface.tsv"]:
            assert log(path) == read(second, evidence + d2 + path)
    report = json.loads(log("summary.json"))
    assert report["lean"].startswith("Lean (version 4.35.0,")
    modules = report["module_names"]
    assert len(modules) == len(set(modules)) == report["kernel_replays"] == report["proof_modules"]
    assert set(report["source_hashes"]) == set(modules)
    code = {}
    for module in modules:
        assert log(module + ".kernel.log").decode().strip() == "replaying " + module
        pin, folder = (second, d2) if later and module not in original else (first, d1)
        data = read(pin, staging + folder + "lean/" + module + ".lean")
        assert digest(data) == report["source_hashes"][module]
        if later:
            assert data == archive.read("lean/" + module + ".lean")
        code[module] = data.decode().splitlines()
        assert not re.search(rb'\b(sorry|admit|native_decide|axiom|Classical|Mathlib)\b', data)
    surface = list(csv.DictReader(log("surface.tsv").decode().splitlines(), delimiter="\t"))
    printed = {}
    for line in log("print-axioms.log").decode().splitlines():
        m = re.fullmatch(r"'(\S+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])", line)
        assert m and m[1] not in printed
        printed[m[1]] = set((m[2] or "").split(", ")) - {""}
    declared, imports = {}, set()
    for line in log("audit.log").decode().splitlines():
        a = line.split("\t")
        if a[0] == "MOD":
            imports.add(a[1])
            continue
        assert len(a) == 4 and a[0] == "DECL" and a[1] in modules
        assert a[2] not in declared and a[3].startswith("#[") and a[3].endswith("]")
        declared[a[2]] = (a[1], set(a[3][2:-1].split(", ")) - {""})
    assert set(report["axioms"]) == set.union(*(x[1] for x in declared.values())) == {"Quot.sound", "propext"}
    assert len(printed) == len(surface) == report["surface"]
    assert len(declared) == report["declarations_with_generated"]
    assert len(imports) == report["earlier_sources_verified"]
    assert len({r["name"] for r in surface}) == len(surface)
    names = {}
    mismatches = []
    for r in surface:
        name, module = r["name"], r["module"]
        expected = set(r["axioms"].split(",")) - {""}
        assert printed[name] == expected and declared[name] == (module, expected)
        line = int(r["line"])
        source = code[module][line-1]
        if not re.search(r"(?<![\w'])" + re.escape(name.split(".")[-1]) + r"(?![\w'])", source):
            mismatches.append((module, line, name))
            assert source.startswith("theorem adj' ") and code["Wold"][18].strip().startswith("adj :")
            assert declared[name + "'"] == ("Wold", expected)
            print("Earlier name mismatch at Wold line 40. Field queried, primed theorem in full audit.")
        names[(module, line)] = (name, expected)
    assert mismatches == ([] if later else [("Wold", 40, "CNNA.WordPolar.Shift.adj")])
    assert len(names) == len(surface)
    theorems = sum(r["kind"] == "theorem" for r in surface)
    assert theorems == report["theorems"]
    result = len(modules), len(imports), len(surface), theorems, len(declared)
    assert result == counts
    print("Modules, imports, listed names, theorems, all declarations", result)
    print("Listed axiom profiles", Counter(r["axioms"] or "none" for r in surface))
    return report["source_hashes"], names

original, previous = audit(False, (10, 1021, 165, 113, 368))
cumulative, updated = audit(True, (29, 1133, 435, 314, 1303))
assert original.items() <= cumulative.items()
for key, (name, axioms) in previous.items():
    expected = name + "'" if key == ("Wold", 40) else name
    assert updated[key] == (expected, axioms)
print("Same ten modules. Primed theorem correctly queried in the cumulative list.")
