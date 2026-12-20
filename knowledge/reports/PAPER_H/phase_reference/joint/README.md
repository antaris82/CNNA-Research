# Validation of relative-phase and record tests

[Sources in dependency order](sources.tsv) · [Expected result](result.json) · [Claims and limits](../README.md)

We checked the prerequisite source digests and used native Lean 4.35.0 objects from the [three-site replay](../../triple/joint/README.md). We compiled the five additional drafts, replayed all 82 indexed modules individually with `leanchecker` and reran the indexed compilation and joint census in a fresh output directory with the native prerequisites available. No full host build, workflow acceptance or manuscript release is implied.

| Modules | Explicit public theorem lines | Declarations | None | Only `propext` | Only `Quot.sound` | Both |
|---|---:|---:|---:|---:|---:|---:|
| Five new | 77 | 320 | 206 | 0 | 7 | 107 |
| All 82 | 1,175 | 4,895 | 3,207 | 21 | 252 | 1,415 |

The axiom census includes private and generated declarations. From the repository root with native prerequisites already built, run

```bash
set -eu
d=knowledge/reports/PAPER_H/phase_reference
tmp=$(mktemp -d)
cp knowledge/reports/EF_WORKFLOW_2026-12-19/joint/{verify.py,check.lean.txt} "$tmp/"
cp "$d"/joint/{sources.tsv,result.json} "$tmp/"
lake env python3 -B "$tmp/verify.py"
```

For optional per-module replay follow [the transport instructions](../../transport/joint/README.md) with `d=knowledge/reports/PAPER_H/phase_reference` and this manifest. For separate finite controls use Python 3.12 with assertions enabled in the intact repository.

```bash
set -eu
for script in "$d"/*.py
do
    python3 -B "$script"
done
```

* [event_check](../event_check.py) checks 392 distinct visited endpoints in the earlier finite Gram model, with the established third-write action on the four prepared vectors. It checks 38,416 aligned endpoint pairs by exact rational arithmetic. The lowest observed absolute overlap is one quarter in the unnormalized model. The universal word obstruction, which is not an exhaustive finite search, is proved separately in Lean.
* [competition](../competition.py) checks 845 rational plane cases, 125 mixed-resolution normalizations, and floating-point sine polar comparisons on three finite even paths. The latter are finite comparison models of the unilateral shift.
* [shift_phase_check](../shift_phase_check.py) checks the initial and late relative phase on three actual eventually-axis-zero ancestry patterns. Integrals use numerical quadrature and mesh doubling at nine positive times. No uniform error in all widths and times is certified by these tests.

The five new kernel modules cover exact relative-coordinate algebra and conditional parity reads, the passive sibling record, the universal fixed reference obstruction, and exact reference/energy constraints for the earlier four preparations. Infinite spectra, asymptotics, the completed complex basis structure and stochastic or variational tests are analytical. These results remain unsealed drafts.
