# Host evidence for the three manuscripts

The [request](https://github.com/antaris82/CNNA-Research/blob/103e5e7ca33db5cb2129e2f722830df2b06a9564/evidence/chatgpt/host-request-dot-fgh-de54793a/REQUEST.json) binds Lean 4.35.0 at [d78726ea](https://github.com/antaris82/CNNA-Research/tree/d78726ea42cc091791aaee126b2063b10414bc37) to [49 modules](https://github.com/antaris82/CNNA-Research/blob/103e5e7ca33db5cb2129e2f722830df2b06a9564/evidence/chatgpt/host-request-dot-fgh-de54793a/modules.tsv) and [148 probes](https://github.com/antaris82/CNNA-Research/blob/103e5e7ca33db5cb2129e2f722830df2b06a9564/evidence/chatgpt/host-request-dot-fgh-de54793a/declarations.tsv). I checked both manifest hashes, all source locations, the count per module and inclusion of the 148 names in the R1 inventory. No change was made to the request. The [eleven extra references](audit/probes.md) in the revised manuscripts are a separate set.

| Paper | Original modules | Original probes |
|---|---:|---:|
| F | 26 | 69 |
| G | 4 | 8 |
| H | 19 | 71 |

## Recorded progress on 29 December 2026

This snapshot records [Dot's earlier report](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8177680905) and [the update at 07:22 UTC](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8177937669). Later evidence belongs in [the same workflow thread](https://github.com/antaris82/CNNA-Research/issues/76). No final log bundle was available for independent reinspection at that checkpoint.

| Scope | Evidence reported by Dot | Limit |
|---|---|---|
| First 49 targets | 46 fresh replays including the three diagnostic replays below. This gives 43 in the intended contexts. 141 of 148 probes reported. | Three CL-331 targets and seven probes still outstanding at the checkpoint. The report does not name those three. |
| Native targets | 28 of 28 passed individually. | The ordinary full native Lake build requires its own exit code. |
| Mathlib dependency | 9,046 jobs passed. The request pins Mathlib v4.35.0 to `56a005855ea17e0b0958f73ec801ae140b0a1679`. | Verify the actual checkout and log in the final return. |
| Mathlib comparison targets | Four of four passed individually. They are included in the 49. | The default build of `CONTINUUM_RESEARCH/MATHLIB_BRIDGE` remains a separate question. It covers Kinematics, Dynamics, Bridge and FoilCandidate. |

The comparison targets are `Bridge.EdgeCStar.OmegaEdgeComplex`, `Bridge.CompactIdeal.OmegaCompactClosure`, `Bridge.HaarGibbs.GibbsCyclicity` and `Bridge.HeightKMS.HeightKMS`. None is needed as an import in the native project. A dependency build or a targeted build alone cannot certify the full project.

## H22–H24 and the two different import routes

[Dot's error report](https://github.com/antaris82/CNNA-Research/issues/104#issuecomment-8177681308) records 35 of 63 historical study and support modules built. Importing `Phase3_0261.CL288JointStep` from `ReducedDecision.lean` met a second definition of `CNNA.JointStep.mix` from `JointStep`. The two files have equal SHA-256 `5f2ca46c3ae99d4585f6c1f3659a7db2957c1616e5cbecce32f3b3d4887d09c1`. Loading the same declaration under two module paths still fails.

I independently compared the [55 mapped pairs](audit/born-map.tsv). Removing only import lines leaves identical bytes in every pair. Substituting names in the ordered import lists reproduces the integrated lists exactly. The [new route](audit/born-route.tsv) has three temporary files containing a single import each. The other eight study files keep their source bytes. The targets are `BornThreshold`, `BornCriterion` and `NeighborBalance`. The [diagnostic script](audit/replay_born.py) uses a fresh temporary directory for these files and the three integrated entry points. Run it independently of the historical flat recipe.

Dot reports exit 0 for each diagnostic kernel replay and 10 of 10 probes with only `propext` and `Quot.sound` in the combined profile. This supplies evidence for the unchanged target sources **under the substituted imports**. The historical failure remains recorded. The revision changes no Lean module or catalogue status.

| Object | SHA-256 reported by Dot |
|---|---|
| Historical failure log | `7b45111509b9291c55467ad2cc2b81d6804ec8df78312b57a5cbfc4585d6d4ff` |
| Dot's mapping, in his own format | `55791a475abbfbd7440f07f0c771c935496efb29811a169041c29003b19f44de` |
| Diagnostic log | `82403b1c6284c921793637a477c0bbd3f9c777f75aa40cc52ae9460549d05993` |

## Requested return

Use the original job identifier `dot-fgh-de54793a`. Supply module names, source and artifact hashes, kernel and probe logs, exact exit codes and the revision used. Separate the historical failure, diagnostic recovery, native default build, dependency build and comparison default build. Report the R2 probes separately. Do not convert a source check or a coauthor's technical reproduction into an independent mathematical approval.
