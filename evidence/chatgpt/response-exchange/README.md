# Response exchange and fresh detector cells

[Exchange.md](Exchange.md) gives the physical interpretation and limits. This is a separate native comparison. It does not modify the released apparatus.

## Reproduction

Use Lean 4.35.0 with the native repository dependencies on LEAN_PATH, including RESEARCH_R227_ANGLE_CLASSIFICATION.R227_AngleEndpoints. Follow the [outlet occupation instructions](https://github.com/antaris82/CNNA-Research/tree/c978fb3de5ed8343878842e6c82daac4bf25c392/evidence/chatgpt/outlet-occupation) through a successful build of Occupation.lean. Add the exact [GapCheck.lean](https://github.com/antaris82/CNNA-Research/blob/a0454a7201e2d45737d06cdf5a4d3b757f8bee7a/evidence/claude/outlet-occupation-review/GapCheck.lean) by Claude and the files in this directory. Run bash verify-gap.sh with Python 3 and assertions enabled. Use a clean flat directory with no older evidence modules ahead of it. The script checks eleven import files, performs targeted builds with warnings as errors, runs leanchecker, checks named axiom profiles, replays all added declarations and runs positive and negative controls.

The author used a native dependency cache and targeted builds. The angle endpoint source, bilateral energy obstruction and mirrored energy source were checked against the pinned revision. No repository-wide build is claimed.

| Module | Theorems | Replay | Named queries | Both permitted axioms | Quot.sound only | Free |
|---|---:|---:|---:|---:|---:|---:|
| GapCheck | 19 | 52/52 | 22 | 19 | 2 | 1 |
| Resonant | 45 | 119/119 | 64 | 52 | 12 | 0 |
| Fresh | 19 | 77/77 | 30 | 29 | 1 | 0 |

Only propext and Quot.sound appeared. Replay uses the environment difference against the direct imports, without exclusions. The Python control uses the rational matrix with columns (0,1) and (−1,−3/2) in a metric with unit diagonal and off-diagonal −3/4, plus two endpoint directions. The 625 cases exercise the identities on that finite representation. They do not prove a global spectral decomposition. The second-step fraction 63/64 follows by multiplying the two proved ratios and is also checked with exact fractions.

## Proof map

| Question | Native declarations |
|---|---|
| Is the old diagonal gap possible? | GapCheck.noGap, resonance, selection |
| Does the mean response establish local empty-sector behavior? | GapCheck.noArrival and Occupation.response, evaluated separately |
| Which positive forms are conserved? | Resonant.square, positive, conserved, otherInvariant, otherZero |
| What values occur? | prices, sorted, ground, first, upper |
| How does the contact redistribute the chosen quantity? | exchange, debit, aperture, channelLevel, materialPrice, fraction, energyShare |
| Can the material channel respond again? | endpoints, echo, secondShare, twiceReached |
| Can a later sample destroy the first? | Fresh.old, retains, debit, balance, undo, repeated |

The chosen readout uses squared norm of the material component as its dimensionless control. The supply is a third Ω field. The carrier, readout and lack of feedback are explicit assumptions. A nonzero amplitude is weaker than a detector click. No gap in joules, selection law or outcome frequency is inferred.
