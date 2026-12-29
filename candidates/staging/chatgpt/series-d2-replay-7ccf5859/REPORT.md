# D.2 · Isolated native replay

## Statement and scope

Review assembly for [paper issue 109](https://github.com/antaris82/CNNA-Research/issues/109), based on 7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b, Lean 4.35.0. No claim has been made or sealed by this assembly. The project import graph is unchanged. The new scalar results concern the observation window of Theorem 8, the bank costs of Corollary 11 and the directed minimum of Theorem 12. The dynamics is a prescribed preparation on the six-arm site. No physical clock or autonomous law is inferred.

## Reuse and dependencies

The exact files, imports, original blobs and compiler order are in [sources.tsv](sources.tsv). NativeEuler supplies the dyadic Euler limit, its modulus and the finite error bound. HeldTurns, HeldBudget and HeldRefinement already give the preparation, bank endpoint and cost split. The new argument supplies the optimization over competing directed lists, comparison of the normalized factors and the time-scale limit. QuietTerminal normalizes the test vector for the logical boundary. PairLLPO supplies the native binary-stream formulation. LagCesaro supplies parity for the half-angle induction. The comparison modules using a decidable linear order are excluded from this directory.

## Derivation and countercheck

ChatGPT wrote the window, scale, bank, relative-cost and tangent modules. Dot wrote the six Angle modules from AnglePair to AngleLimit. Claude wrote D2Normal and AngleCheck. The polygon calculation uses ChatGPT’s proof with host corrections identified by the original source entries. Build assistance and review authorship are recorded separately. An aggregator is not a new independent review of its inputs.

For each positive count and supplied orientation the directed power converges from approximants made with quotient and remainder. The global comparison uses a nonnegative quadratic form on deviations with two fixed endpoints. The identity target, the antipode and a nonminimal cube root of the identity test three different hypotheses. At zero initial energy the absolute costs cannot be divided back to recover a relative ordering. Without a supplied branch, existence of a uniform least-cost pair at every endpoint would yield the pair version of LLPO. The equivalence is proved without adopting that principle.

## Primary sources

Use the original theorem declarations, precise locations, source SHA-256 values and host references in [native profiles](../../../../papers/review/native-profiles.tsv). The mathematical derivation is in [D.2](../../../../papers/D.2/). Its signed angle chart is a comparison over familiar real numbers. These finite unit-pair and inlet statements are internal mathematical results, with no external data, empirical inference or priority claim.

## Implementation and build evidence

Copy the sources into a fresh isolated Lean search root with the project imports available at the exact base. Use the module order in the manifest, excluding the header. For each module M run `lean -j1 -DwarningAsError=true -o M.olean M.lean` and `leanchecker --verbose M` in the same pinned environment. Use [D2All.lean](D2All.lean) for the consolidated signature and axiom checks. It imports 18 isolated roots and asks 337 questions, including seven stock queries. Compare every profile with the references. Only propext and Quot.sound, or subsets, are admitted. Check compiler and checker exits separately. Require all declarations to appear. The reference column records the scope of each earlier successful targeted run. A single clean replay of this assembly requires a new log.

## Result and remaining obligations

The approximately exponential readout and the cost comparison are separate. The Euler limit is native. Identification with the real exponential is analytical. The finite directed comparison and attainment use no cosine chart. The square of the polygonal length represents the cost coefficient. Its identification with the square of a radian measure is the analytical comparison in the manuscript. The [subsequent native proof](../../../../papers/D.2/RADIANS.md) identifies this square with the squared product of the half-circle length and the existing normalized angle. The six later files have their own replay scope. Claude's subsequent AngleDivide imports AngleRadianCost. It has a [separate probe](../../../../papers/D.2/DivideProbe.lean) for the angle at each positive count.

## Integration and paper placement

This directory preserves source identity for the paper and the future catalogue handoff. No reservation number, catalogue event, independent acceptance, graph integration or release decision follows from a host run. Before integration check duplicates in the latest catalogue, preserve author provenance, select a single normalized-cost implementation, and keep the independent constants as needed. Handoffs for the window and bank, the six directed angle sources, the logical boundary and the arc limit must retain their individual dependency and review histories.
