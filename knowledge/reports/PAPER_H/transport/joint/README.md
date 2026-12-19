# Native replay and independent finite checks

[Source order](sources.tsv) · [Joint result](result.json) · [Review map](../README.md)

The six new Lean 4.35.0 drafts contain 51 public theorem statements (lines beginning with `theorem `). The previous 54 drafts contribute 820. The joint census counts private and generated declarations as well.

| Modules | Declarations | No axioms | Only `propext` | Only `Quot.sound` | Both |
|---|---:|---:|---:|---:|---:|
| 6 new | 256 | 187 | 1 | 8 | 60 |
| 60 total | 3,490 | 2,243 | 9 | 213 | 1,025 |

The first run compiled the native import closure of the previous [joint chain](../../frustration/joint/README.md) from source in an isolated output directory. Its 1,204 project prerequisites and the 54 indexed earlier drafts were compared by digest to the synchronized source tree. No cached project objects from an earlier session were required. The six new modules were compiled against these prerequisites, all 60 drafts replayed individually by `leanchecker` and their declarations inspected with the E/F driver. The independent recompile command below checks the same joint signature. This is targeted verification, without a full host build, integration or paper release. No draft imports Mathlib or the Lean inspection module.

From the project root with native prerequisites already built, run

```bash
set -eu
d=knowledge/reports/PAPER_H/transport
tmp=$(mktemp -d)
cp knowledge/reports/EF_WORKFLOW_2026-12-19/joint/{verify.py,check.lean.txt} "$tmp/"
cp "$d"/joint/{sources.tsv,result.json} "$tmp/"
lake env python3 -B "$tmp/verify.py"
```

For the optional individual replay use the same setup and run

```bash
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
while IFS=$'\t' read -r path digest
do
    test "$path" != source || continue
    printf '%s  %s\n' "$digest" "$path" | sha256sum -c -
    name=$(basename "$path" .lean)
    lean -j1 -R "$(dirname "$path")" -o "$tmp/$name.olean" "$path"
    (cd "$tmp" && leanchecker -v "$name")
done < "$d/joint/sources.tsv"
```

## Reproducible controls

Use Python 3.12 without external packages. The first four comparisons use rational arithmetic. The last is a floating-point illustration of the readout filters.

```bash
for script in checks clock joint_clock mix_check window
do
    python3 -B "$d/$script.py"
done
```

- [checks.py](../checks.py) compares 441 rows to an independently projected finite Gram representation.
- [clock.py](../clock.py) tests 253 ordered pairs.
- [joint_clock.py](../joint_clock.py) tests 364 triples in the four-dimensional representation and predicts subsequent signed returns.
- [mix_check.py](../mix_check.py) checks 257 fresh-edge formulas and 514 rotation cases. This does not simulate the entire growing word.
- [window.py](../window.py) checks the cancellation and the window bound for 72 inputs. No asymptotic claim follows from the numerical sample alone.
