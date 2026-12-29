# Second review and amendments · 29 December 2026

The referees evaluated the [R2 text](https://github.com/antaris82/CNNA-Research/tree/a5f9732f06d71de07c5cc2b79b9cd3726c12cb77/evidence/chatgpt/cnna-papers-fgh-r2-de54793a) against [the original Lean snapshot](https://github.com/antaris82/CNNA-Research/tree/d78726ea42cc091791aaee126b2063b10414bc37). The reports below apply to those exact bytes. This edition records the subsequent changes. No referee is credited with accepting a later version.

| Paper | Claude | Dot | Changes in R2.1 |
|---|---|---|---|
| F | [Pass conditional on the same correction](https://github.com/antaris82/CNNA-Research/issues/102#issuecomment-8179721502) | [One required correction](https://github.com/antaris82/CNNA-Research/issues/102#issuecomment-8179383914) | §4 now defines the order of application at the level of both lists and operators. F11 links the evaluator directly. The binary endpoint is qualified. |
| G | [Pass](https://github.com/antaris82/CNNA-Research/issues/103#issuecomment-8179196759) | [Pass](https://github.com/antaris82/CNNA-Research/issues/103#issuecomment-8179376357) | All mathematical statements are retained. The final source and verification notes now share a page. |
| H | [Pass](https://github.com/antaris82/CNNA-Research/issues/104#issuecomment-8179197038) | [Pass with suggestions](https://github.com/antaris82/CNNA-Research/issues/104#issuecomment-8179376778) | The abstract fixes the receiver and full state and requires increasing depth in the sense of tending to infinity. The proof of Theorem 3 now extracts a convergent subsequence of gains. |

[Claude's detailed report](https://github.com/antaris82/CNNA-Research/blob/6a390168c6f5c64e20007eb76079b62e3b3e939b/evidence/claude/cnna-papers-fgh-r2-a5f9732f/PRUEFUNG_FGH_R2.md) · [Dot's three independent assessments and supporting files](https://github.com/antaris82/CNNA-Research/tree/45308a9c21b38f63953338c34b4a3760faa1dd48/evidence/dot/fgh-r2-a5f9732f) · [First-round decisions](../cnna-papers-fgh-r2-de54793a/REVIEW_R2.md)

## F · Which side acts first?

Claude [initially accepted the text](https://github.com/antaris82/CNNA-Research/issues/102#issuecomment-8179196409) and [amended the verdict](https://github.com/antaris82/CNNA-Research/issues/102#issuecomment-8179721502) after checking the evaluator. The previous sentence “The rightmost letter acts first” assigned the operator rule directly to a list. [Dot's objection](https://github.com/antaris82/CNNA-Research/issues/102#issuecomment-8179364478) is correct. The evaluator [p3psWord](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0152/PrimitiveWordEval.lean#L10) folds left, applying the current reflection to the accumulated state. The [pair word](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativePhaseDurationDraft.lean#L22) lists the two siblings and appends the base. Both [the fixed-phase orbit](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/FixedPhaseReadDraft.lean#L157) and [the integrated word computation](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CL107Actual.lean#L93) use that order. In operator notation this gives

```math
U x=R_0(R_j(R_i x)).
```

Even commuting sibling reflections do not generally commute with the base. In the [integer control](audit/check_revision.mjs) the first two reflections fix the first and second coordinate axes respectively, and the third exchanges the first and third coordinates while negating the second. On the first basis vector the forward and reversed evaluations give the negative and positive third basis vectors respectively. This illustrates the ordering issue in ordinary linear algebra. The CNNA statement follows directly from the definition.

The recurrence, the half-angle computation and the limiting shares are unchanged. At width two the collective root is zero and the multiplier is one. No independent second plane is inferred. The two brief checks F28 and F30 are retained as separate tests of identifiability. The former concerns unknown delays, the latter an unknown common rotation. Neither provides an absolute time calibration.

## G · Which multiplicity is counted?

The trace and the native contrast sum count `(q−1)qⁿ` modes. The separate comparison assigns one coordinate to each of the `qⁿ` words. The new D1 link still points to a text with the same mode count, inverse-square remainder and binary feeder in §§6 and 9.4. No Gibbs state is inferred from the equality of normalized tails. The four Mathlib target checks are recorded in [the host table](HOST.md).

## H · What if the depth ratio oscillates?

For a positive initial bank and a fixed full input, failure of subquadratic growth supplies a subsequence on which the ratio is bounded below by some positive ε. Compactness of the unit interval supplies a further subsequence on which the gain converges. Monotonicity and comparison at depth ⌊εP²/2⌋ then give

```math
g\ge 1-\exp(-8\epsilon)>0.
```

The defect formula (7.2) applies on that further subsequence. It excludes strong convergence to the weak limit. The sequential proof invokes ordinary compactness. The separate [constructive threshold proof](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/born_reduction/BornThreshold.lean) works with eventual bounds. The abstract and theorem now have the same scope. The zero-bank case remains separate.

## Shared references

All three manuscripts use the following English companion editions, each with a verified PDF checksum. These choices concern the cross-references of F, G and H. The other papers have their own review histories.

| Companion | Passage used | PDF SHA-256 |
|---|---|---|
| [A, merged English text](https://github.com/antaris82/CNNA-Research/blob/8b043507a002faa25fad26d32ff1ecc9f0985a18/evidence/chatgpt/cnna-paper-a-omega-merged/CNNA_Paper_A_EN.pdf) | §§4–8, energy, sectors and rotations | `de6f46cb55eed5820029d9424475ba1442b6a5b52f01fed880dc1326eaaa630a` |
| [D1, fourth manuscript](https://github.com/antaris82/CNNA-Research/blob/2f9a29e5a8b808f4a0990abc1799fa0f4101ef0f/evidence/chatgpt/paper-d1-hs-5f770d23/CNNA_Paper_D1_EN.pdf) | §§6 and 9.4, multiplicity, trace and feeder | `c5d84137af598deb1e879a4fe9bf590443fc06faf0df0b8963ee7c2999521c10` |
| [E, R3.1](https://github.com/antaris82/CNNA-Research/blob/3c5a909fe846647f633da67c19603b675112b9cc/evidence/chatgpt/paper-e-r3-1-5f770d23/CNNA_Paper_E_R3_1_Lean.pdf) | §§2, 5.3, 6.4 and Appendices A, D and F | `7e236cd73880395e891817d861411c2f910f4d489450e94c73386c3f0f5c3d11` |

No calculation here establishes physical uniqueness or priority. For a proof to which a reviewer contributed, a successful technical reproduction remains distinct from an independent decision on that proof.
