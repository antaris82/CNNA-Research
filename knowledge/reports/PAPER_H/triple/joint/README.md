# Validation of three-site programs

[Sources in dependency order](sources.tsv) · [Expected result](result.json) · [Claims and limits](../README.md)

We checked the prerequisite source digests and used native Lean 4.35.0 objects from the [coupled replay](../../coupling/joint/README.md). We compiled the five additional drafts, replayed all 77 indexed modules individually with `leanchecker` and reran the indexed compilation and joint census in a fresh output directory with the native prerequisites available. No full host build, workflow acceptance or manuscript release is implied.

| Modules | Explicit public theorem lines | Declarations | None | Only `propext` | Only `Quot.sound` | Both |
|---|---:|---:|---:|---:|---:|---:|
| Five new | 57 | 310 | 232 | 6 | 7 | 65 |
| All 77 | 1,098 | 4,575 | 3,001 | 21 | 245 | 1,308 |

The axiom census includes private and generated declarations. From the repository root with native prerequisites already built, run

```bash
set -eu
d=knowledge/reports/PAPER_H/triple
tmp=$(mktemp -d)
cp knowledge/reports/EF_WORKFLOW_2026-12-19/joint/{verify.py,check.lean.txt} "$tmp/"
cp "$d"/joint/{sources.tsv,result.json} "$tmp/"
lake env python3 -B "$tmp/verify.py"
```

For optional per-module replay follow [the transport instructions](../../transport/joint/README.md) with `d=knowledge/reports/PAPER_H/triple` and this manifest. For separate finite controls use Python 3.12 with assertions enabled in the intact repository.

```bash
set -eu
for script in "$d"/*.py
do
    python3 -B "$script"
done
```

* [third](../third.py) and [reserve](../reserve.py) check fresh-branch histories and the lifted Gram construction with exact rational arithmetic.
* [echo](../echo.py), [memory_echo](../memory_echo.py) and [minimal](../minimal.py) check direct contrast actions, intermediate insertions, rational Grams and two finite polynomial searches of 49,149 words each.
* [strict_chain](../strict_chain.py) and [short](../short.py) check the nested bracket and short-program probes. [angles](../angles.py) uses decimal approximations for the signed angular word.
* [calibrate](../calibrate.py) checks ten exact integer first hits and uses floating point for sums of the count times the generator scale. The sums are not a simulation of the full changing-width product.
* [global_check](../global_check.py) checks weight squares and the low-energy endpoint counts exactly. It also checks the visible weighted vector and two overlapping plane rotations in floating point. These are finite checks of components, not a simulation of the infinite group.

The five new Lean modules concern the third write, protected component, finite reversible rule, symbolic energy reserve and nested-sector increment. The generator estimates, calibration limit, spectral results and complex locality obstruction are analytical.
