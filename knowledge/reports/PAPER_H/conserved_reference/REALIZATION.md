# Realization boundary of the conservative reference law

Proposed CL-291 (provisional). Extend the existing strong synthesis [MIX](../transport/MIX.md) rather than pretending a chosen B is executed by the responses. Work on the actual countable real edge Hilbert carrier. Write V(t)=exp(t K B) from MULTIPLICITY; K B is bounded real skew-adjoint, and the group is complex-linear for the derived complex structure. It preserves H and H² by commutation. This is a comparison law, not an intrinsically selected update.

## 1. The strong closure contains conservative nontrivial operations

For a fixed t and finitely many input edge vectors, approximate their V(t) images in a finite connected span of real edge coordinates; use finite-dimensional orthonormal frame approximation (Gram matrix tends to identity, orthonormalize there). Extend the map between the finite oriented frames to a special orthogonal matrix by adding one unused coordinate if needed. Real finite special orthogonal matrices admit plane rotations; any two edge directions are connected by a finite path, so adjacent rotations with routed signed permutations suffice by MIX §5. For each finite product choose actual native positive words in increasing lower-width regimes giving the desired strong approximation on the finitely many input vectors; isometric telescoping applies. Exhaust the original countable edge basis, target tolerance tending to zero. A diagonal sequence of actual finite positive words then converges strongly to V(t) on the full carrier. No operator-norm or uniformly timed single execution follows, no new explicit word is extracted or run. This suffices to show that finite-word rigidity of CONSERVATION does not extend to all strong limits. Also [H,W_n] -> 0 strongly by bounded H and strong convergence, but not necessarily in operator norm. A Haar orthogonal frame argument is ordinary classical Hilbert comparison, not a native constructive proof.

For t!=0 the limit is nonidentity: on any one u_- Wold ladder it acts by exp(-i(8/7)Et) on continuous E in (0,2). Every nonidentity approximating finite word violates exact H conservation on some input by CONSERVATION. The precise rate of that violation for the actual program is open.

## 2. Uniform native implementation is obstructed

For ANY finite native word, choose an omitted descendant cone as in CONSERVATION, containing a vertex a and the entire row and descendants at a. The word is identity on the whole cone. The u_{a,-} Wold ladder lies entirely in it, reduces both H and B, and has the full (0,2) spectrum. Hence for real-operator norm (the same as complex norm on this reducing subspace)

    ||W-V(t)|| >= sup_{E in (0,2)} |1-exp(-i(8/7)Et)|
                = 2 sin(min((8/7)|t|,pi/2)).

The positive bound for every t!=0 is independent of the word. At t=0 it vanishes. Thus the conservative comparison can be strongly but never operator-norm approximated by finite native words at nonzero t. The obstruction uses the actual unbounded branching support and the unmarked global law, not just finite-dimensional recurrence.

## 3. Conditional reuse of the actual old group instead of an independent oscillator

There is a more precise operational reduction of the selected sum law. Let P_R=I-P_+-P_-. For each j in {0,1,R} define the existing-group conditional action

    V_j(t) = (I-P_j)+U(t)P_j = exp(-it H P_j), U(t)=exp(-itH).

These are well-defined orthogonal/unitary groups, with the old group applied to the corresponding Wold response component and identity on its orthogonal complement. Each H P_j is positive bounded and commutes with H. P0 and P1 do not commute with each other, so their two conditional actions generally fail to commute. If each conditional action advances by the same increment t/n, then the bounded Lie product formula gives

    [V_R(t/n) V_1(t/n) V_0(t/n)]^n -> exp(-itH(P0+P1+P_R)) = V(t)

in operator norm for these comparison groups (not for actual finite native implementations). Order within a finite sweep can be reversed with the same limit. On each active row the commutator [H P0,H P1]=H²[P0,P1] has norm 4|c|s=16 sqrt(3)/49 on the full spectral band, nonzero. Expansion of the two orderings gives a difference -tau²[H P1,H P0]+O(|tau|³) for tau->0 when subtracting V0(tau)V1(tau) from V1(tau)V0(tau); the sign follows from the cross products. P_R commutes with both. This exhibits a conditional realization using only the already supplied U and canonically lifted projections, without an extra oscillator or independently adjustable frequency. The assumed same-increment execution and conditional action are exactly the missing operational premises: the original finite harmonic turns are not these V_j. Strong synthesis above supplies reachability of each chosen V_j but not a native conditional clock, a sweep chosen without external time control, a uniformly accurate finite-word implementation or a stable autonomous detector. The global first-two-label projections can also be approximated strongly via finite sums of edge-coordinate projections; edge marks in MIX §2 synthesize the coordinate reflections. This does not implement infinite Wold saturation as a finite local operation.

## 4. Competing laws and missing operational derivation

H and H B are both positive, conserve H, have the same complex structure, and respect the first-two-label exchange at all rows. H (B=I) does not regenerate the directed same-energy relative read from a g0-only packet; H B does. Therefore positive energy, conservation, existing Wold geometry and that exchange symmetry alone do not force the coupling. A proof of autonomously selected native dynamics must identify a genuine response-derived generator/limit and check which law it actually yields (including growth of support, error terms, common parameter calibration and no externally chosen alternating word). The original GLOBAL_TIME weight law and sweep were themselves conditional choices. Wold saturation is a well-defined global construction, not a finite regional read or an event clock. We have not proved that a response can stably transfer a previously evolving phase to its local apparatus. Use the ancestor criterion and the conserved-record lower bound in RECORD to guide, not prejudge, this next attempt. CL-282 remains open. Do not mark any of CL-288–291 adopted, verified or released on the strength of the analytic comparison or finite controls.
