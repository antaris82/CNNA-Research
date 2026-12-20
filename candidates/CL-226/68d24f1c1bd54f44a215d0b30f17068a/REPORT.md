## Statement and scope

CL-226, Paper H, reservation `2741a1f65366c4281a86b67043743ee96947b76d` (parent `d6ae74a0fd943839a3813427babef0f4fd76bb10`), Lean 4.35.0. On one actual named real Ω energy completion at any fixed pin, let P_k be the native projection at the outward anchor `p3dotOut k`. Late words are finite products (empty word allowed) of actual rebased star turns with lower index at least the stage and upper index no smaller than the lower one. We verify eventual exact invariance of each fixed anchor, strong return of arbitrary finite late words on fixed states, and the necessary and sufficient energy/record test for a proposed limit of a chronological history X. New: the stabilized records R_k=P_k X_{k+1} have increasing energy, exact squared-distance differences, and a scalar residual e_k=Energy(X_0)−Energy(R_k) controlling all late pairwise differences. A stated precision-to-cut schedule for e_k and supplied named representatives suffice for a strong limit to exist; existence of an actual strong limit in turn forces this residual to vanish in the quantified threshold sense.

## Reuse and dependencies

`support.tsv` pins the transitive unsealed draft chain. `LocalStar.Rootless.OutwardStar.eventual_region` is the exact fixed-anchor assertion. `LocalStar.Rootless.LateWords.all_late`, `.strong`, `.budget`, `.record` and `.limit_iff` treat the two distinct protocols (one late word on a fixed state; many words along one history). `LateHistoryEnergy` uses the actual `p3dot_out_monotone`, `omegaHaarCompletion_reminimize_nested_down`, `omegaHaarCompletion_reminimize_pythagoras`, `p3cl_sqDist_triangle`, `r73_haarCauchy_iff_sqDist` and `omegaHaarCompletion_complete_of_named`. `r77_projection_energy_monotone` is a general compatible-family result, CL-215's scalar tracking is conditional on a supplied projective regional rule, and HISTORY.md gives the test for an already proposed limit. Neither substitutes for the explicit residual threshold and constructed convergence of the chronological X itself. No fresh axiom, arbitrary-class completeness, or choice of representatives is assumed.

## Derivation and countercheck

For k≤l, project R_l down to k. Nested projection reduces this to P_k X_{l+1}, exactly R_k by record stability. Pythagoras now gives Energy(R_l) = Energy(R_k)+D(R_l,R_k), with D squared energy distance. For n≥k+1, the exact same Pythagorean split at the stabilized reading and conservation of Energy(X_n) give D(X_n,R_k)=e_k. Thus for n,m≥k+1 the squared triangle bound gives D(X_n,X_m)≤4e_k. If one cut K(a) already gives e_K(a) at most the tolerance two binary steps finer, the entire late history is Cauchy with explicit modulus K(a)+1. The native named completeness theorem constructs a limit given representatives of the actual X_n. Conversely, if X has strong limit Y then it has the same energy as X_0 and P_k Y=R_k. The actual outward energy modulus of Y applied to D(Y,R_k)=e_k proves eventual smallness for each precision. The necessity step does not package its existential thresholds into a choice function.

The independent rational control is a finite-dimensional tail-swap model, not an Ω realization. It tests 87,480 exact compatibility, energy and distance identities/inequalities. A negative fixture moving a unit coordinate one step outward at each stage leaves every stabilized prefix zero while keeping total energy one and pairwise squared distance two. This tests that stable reads alone are not a sufficient general convergence argument; it does not assert such an escaping history for these actual Ω words.

## Primary sources

I. Amemiya and T. Ando, *Convergence of random products of contractions in Hilbert space*, Acta Sci. Math. (Szeged) 26 (1965), 239–244, [original article](https://acta.bibl.u-szeged.hu/14079/1/math_026_fasc_003_004_239-244.pdf). Checked the introduction and Section 2's norm-defect argument (pp. 239–240). Their problem concerns repeated contractions/projections and weak convergence; the present strong-return result uses moving tails of pairing-preserving words that fix each old projection exactly. Their norm-defect argument is a useful comparison, not a proof of the Ω energy identities or strong convergence of transported histories.

## Implementation and build evidence

Source `LateHistoryEnergy.lean`; exact file digests and load order in `support.tsv`. Run `bash /path/to/candidate/replay.txt` from the exact reservation worktree with pinned Lean tools on PATH. The script builds the registered dependencies, compiles the pinned draft chain and the new module in a disposable directory, replays the kernel with `leanchecker -v`, and enumerates all target-module constants using `Lean.collectAxioms` in a temporary unregistered probe. `control.py` is a separate exact rational countercheck. `claim-gate.log` is the gate receipt for the distinct reservation, not the proof build.


The isolated build, kernel replay and exact controls exited 0 with zero warnings. Audited 804 constants across the fifteen modules, including 34 in the new module. Every axiom list is a subset of [propext, Quot.sound]. The raw rows are in axioms.log.

## Result and remaining obligations

Candidate-ready for the exact CL-226 scope. The native existence result has explicit data requirements and does not infer a modulus or named representatives merely from a family of stable projections. Arbitrary-class completeness remains the separate R67C/R78 distinction, and autonomous word scheduling and physical time are outside this statement. No new required child obligation was found. Independent verification and integration are outstanding.

## Integration and paper placement

Place with Paper H's outward histories (OUTWARD.md and HISTORY.md), immediately after the fixed-history proposed-limit test. The exact squared-distance identity and scalar tail test quantify what can remain outside the observed region without asserting whether actual histories realize escape. Use the pinned import order, checking any previous registrations for exact declaration identity. No active source or catalogue row was changed by this candidate.
