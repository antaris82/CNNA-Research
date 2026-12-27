# Geometric feedback from a single completed world

Research evidence for Papers A, D1, D2, E, G and H. 27 December 2026. ChatGPT. Source snapshot [32a653f0](https://github.com/antaris82/CNNA-Research/tree/32a653f0b03e4c86e3cc51fbbd5326c7922a2591). Companion to [CARRIERS.md](https://github.com/antaris82/CNNA-Research/blob/830a9cc9b0009ad34452e7d4f3942e62eca60f43/knowledge/reports/PAPER_H/response_carriers_20261227/CARRIERS.md), [UNMARKED.md](https://github.com/antaris82/CNNA-Research/blob/830a9cc9b0009ad34452e7d4f3942e62eca60f43/knowledge/reports/PAPER_H/response_carriers_20261227/UNMARKED.md) and [EDGE_ECHO.md](https://github.com/antaris82/CNNA-Research/blob/830a9cc9b0009ad34452e7d4f3942e62eca60f43/knowledge/reports/PAPER_H/response_carriers_20261227/EDGE_ECHO.md). The statements below identify which parts are integrated Lean, analytical consequences or conditional tests. This is a research note, with no change to the catalogue or a sealed attempt.

## What should be held fixed?

Fix the completed state X, the actual response evolution, the observable and its clock. A regional projection P gives x = PX and w = (I−P)X. The physical complement of this region can continue to feed it. Refining a representation of X is different from enlarging the observed region. Every cut of a given inlet must be applied to this same X. Rechoosing w after each refinement can manufacture a late signal. Resetting the world to its projection after each action can erase a real return.

A decision inferred from a region requires constancy on the fibers of the observed history, restricted to the admissible worlds. Necessity follows by substitution. For a set-theoretic converse define the answer on every realized history by its unique value. This does not construct an effective finite test. At one finite stage, if the error of each competing score is at most ε, a strict margin greater than 2ε certifies the winning score on the full world. One still needs the scores to be read from the actual interaction and a law realizing the choice. Deriving an evolution, identifying its action from signed measurements, and controlling the error of a finite observer are separate problems.

## GF1 through GF5 in production

The mapping in knowledge/reports/PAPER_INTERFACES.md, lines 105–111, is essential. The original comparison is in knowledge/reports/GEOMETRIC_FEEDBACK_CANDIDATES/2026-12-14/REPORT.md, especially lines 18–22. The five closed items are narrower than the initial programme. The paths below are relative to PHASE_III.

| Item | Native source and result | Constraint on an intrinsic interpretation |
|---|---|---|
| GF1 / CL-110 / P150 | Phase3_0212/CL110Flux, Dipole, Variance. gf110_pairing_flux, gf110_weighted_drop, gf110_cross_signed and gf110_register_dipole_energy. The actual rational Green pairing is a cut-flux product on an adequate hull. A dipole has path cost m²d, hence 2m² at the given register vertices. | The strength m and source profiles must be specified. A zero total cross term need not imply zero local pairings. Orientation enters the drop through gf110Orientation. |
| GF2 / CL-111 / P151 | Phase3_0214/CL111Pulled and CL111Comparison. c111_actual_pulled uses actual calibrated record pullbacks. With x = l+r and orthogonal components of energies A,B, the contrast turn is d(A−B)(Bl−Ar). The two pairings are opposite, with first value d(A−B)AB. c111_equal_fixed and c111_no_fixed_homogeneous_update control the tie and homogeneity. | The coefficient d is supplied. Tangency at x does not implement a time step. c111_external_bias is the algebraic identity −[wL+(1−w)R] = −R+w(R−L). It does not construct the required source. |
| GF3 / CL-112 / P152 | Phase3_0212/CL112Hull and CL112Channel. gf112_hull_product gives the factor c to the power d, gf112_diagonal_fixed preserves entries, gf112_cut_channel_instrument and gf112_cut_channel_signs compare two decompositions. | The same attenuation can have different records. Its entry labels cannot silently stand for the nonorthogonal root modes. |
| GF4 / CL-113 / P153 | Phase3_0215/CL113Update through CL113Matrix. gf113_rank_one, gf113_distance_update, gf113_fixed_green_superposition and the weighted inverse and four-point results. | Changing a source at fixed geometry changes its response. A changed edge resistance is extra input. Memory after eliminating a region does not establish a change of the primitive tree metric. |
| GF5 / CL-114 / P154 | Phase3_0212/CL114Ritz and CL114Filter. c114_wave_ritz_binding links a projected direction to the negative wave-generator square on the specified carrier. c114_rate_drop gives the decrease c²a²b²(1−r²) for the normalized change (a,b) to (ca,crb). | An independently normalized filter and strict conditions are needed for a strict decrease. A generator rate alone does not choose this filter or identify a particle mass. |

There is a factor of two to track in GF2. In the conditional eliminated-field comparison let Dg be the GF1 cost of the source difference. Then V(w) = Δw + (Dg/2)w(1−w) up to a constant. The Lean scalar c111Slope(D,Δ,w) is Δ + D(1−2w), and c111Weight is −2w(1−w) times this slope. For the slope to equal V′ use D = Dg/2. For the weight rate to equal the report's full unit-sphere gradient rate −4w(1−w)V′ use parameters (Dg,2Δ) in c111Weight. These are two conventions. For example Dg=2 and Δ=1/2 give the same physical interior threshold 3/4 with either consistent choice. Direct substitution of (Dg,Δ) gives 5/8. No absolute tick follows. The Green-Hamiltonian sign and the gradient law in that comparison remain hypotheses.

## New isolated native checks on the reserved baseline

The three Lean files in this directory are open drafts. The results below are local kernel checks. They use the integrated declarations on the reservation base. The conditional field energy, the infinite series criterion and the nine-label matrix tests later in this note are separate analytical work.

### An exact exterior test for a fixed cut

[FixedExterior.lean](FixedExterior.lean) works on the named Ω energy completion. Fix any actual reminimization sector P, its orthogonal residual Q=I−P, a protected site, port and age n, and a single state X. At round 4+n let L and R denote the projected left and right outputs of the protected rounds. Put

$$
 C_n(X)=\|LX\|^2-\|RX\|^2,\quad
 K_n x=L^*Lx-R^*Rx,\quad x=PX,\quad s=QK_n x .
$$

Here the adjoint notation abbreviates the existing native ffDRPPulledRecord on the two lanes. The proof uses ff_drp_pulled_record_pair and orthogonal projection identities directly. It needs no choice of an external Hilbert-space representation. In this section C denotes a scalar balance. In the next section the symbol C is used for the stored vector in a different experiment.

* full_balance gives the actual decomposition $C_n(X)=C_n(x)+C_n(QX)+2\langle s,QX\rangle$. sensitivity gives the sharper local bound $|2\langle s,QX\rangle|^2\le 4\|s\|^2\|QX\|^2$. Both factors are fixed by the cut, the state and the actual read. The pure residual balance can survive even if the mixed term vanishes.
* sign_gap gives $C_n(x+QY)-C_n(x-QY)=4\langle s,QY\rangle$ for every control Y. mirror_control chooses the matching residual s and proves $P(x+s)=P(x-s)=x$, equal total energies, and a contrast gap of exactly $4\|s\|^2$. This gives a witness without division or an arbitrary source profile.
* sign_invariant_iff proves that all such sign reversals are invisible to the balance exactly when s=0. blind_iff gives the equivalent condition on the signed pairing with every transported exterior vector. A single observed zero can instead be an orthogonality accident. The control s uses a specified probe and horizon. It does not assert that QX equals s or that the system prepares the control.

The construction replaces a free additive bias by an observable sensitivity of a fixed state under a given dynamics. It is not a derivation of the comparison Hamiltonian or of the GF1 mass parameter. The protected-round identity must not be used as if the nonlinear LoadedContact were additive.

### What the actual parent and child competition requires

[SignedResponseRead.lean](SignedResponseRead.lean) uses the specific pair U=W0 and V=W1 at the joined stars. The latter is rebased to the child. In CL-222 and CL-223 the shared observations are T=U³ and S=V³, with keep M=(T+S)/2. CL-228 stores the signed vector C X=(TX−SX)/2. It proves M²=M, MC=CM=0, C²=I−M and the split energy identity. Thus the complement is exactly C(CX). The memory C X has the same energy as the residual but is generally a different vector.

Let u=MX and v=CX. parent_read and child_read prove

$$
 MU(u+v)=MU X,\qquad MV(u-v)=MV X .
$$

Indeed u+v=TX and u−v=SX. Each step commutes with its own cube, and MT=MS=M. The two next visible readings can therefore be compared using the same stored pair. For the actual CL-237 cost $J(X)=\|CX\|^2$, same_budget and score_eq give

$$
 \sigma(u,v)=\|MU(u+v)\|^2-\|MV(u-v)\|^2=J(VX)-J(UX).
$$

prefer_parent and prefer_child characterize the two strict signs. equal_visible_opposite and no_budget_score use the existing CL-237 counterexample to rule out any scalar decoder from $(MX,E(X),J(X))$ alone. The comparison is fixed once u and v are given. It preserves a tie, and does not impose a preference for a lower J. CL-237 positive_tie and monotone_iff_word_invariant already obstruct the two simplest shortcuts. A scalar nonincreasing under both moves on every input is invariant under every finite word in these moves.

**Further analytical margin.** For the same fixed operators write the difference of the two squared reads as a quadratic form with symmetric polarization b. Each read is at most the initial energy, so $|b(z,z)|\le\|z\|^2$. Polarizing at two unit vectors and using the parallelogram identity gives $|b(v,w)|\le\|v\|\|w\|$. Hence the score error for replacing X by Y is at most $\|X-Y\|\|X+Y\|$. The same estimate holds after a common history of paired isometries. For an adaptive history it certifies a finite string by induction if every comparison has a strictly larger margin than its error. This gives no guarantee across an unresolved tie.

### The measured GF2 direction

[GeometricFeed.lean](GeometricFeed.lean) reuses the actual PaperEHidden.joined input. Its orthogonal component is a calibrated source with amplitudes (t,−t). Its base has amplitudes (1,1). This is an explicit hidden-channel control, with no identification of that source with every possible sector residual. For any two record ages n,m the two pulled energies agree with the corresponding measured energies at rounds 4+n and 4+m,

$$
 A=G(1+t)^2,\quad B=G(1-t)^2,\quad A-B=4Gt.
$$

Here G is the actual positive site gain. measured and observed_turn bind this difference to c111Contrast on the same input. The two tangent pairings are $d(4Gt)AB$ and its negative, and the total pairing is zero. balanced_fixed proves a zero turn at t=0. active proves the positive first pairing for $d>0$ and $0<t<1$. opposite_sign and same_energy prove the sign reversal at fixed total energy for every t. At t=±1 one projected energy vanishes, so both tangent pairings are zero even with maximal imbalance. The independent ages are storage indices on calibrated records. This does not synchronize a separate preparation phase or derive d. No statement equates this calibrated source, the joined-star state and the resting-meter preparation.

## Where the exterior already enters

G592 r163EdgeUnit_pair reads the actual parent-minus-child drop of the pinned potential in the named real completion. Write e_i for those edge units and b_i(X) = ⟨e_i,X⟩ at siblings. Thus b_i−b_j is the potential at child j minus that at child i. For a rational Green source h with these potentials, the comparison −B_G(m(δ_i−δ_j),h) equals m(b_i−b_j). This sign uses the ground convention in GF1. The right side also exists on general completed states. Calling every such state the particular finite rational source h would require a representation proof.

At the root chart of [EDGE_ECHO.md](https://github.com/antaris82/CNNA-Research/blob/830a9cc9b0009ad34452e7d4f3942e62eca60f43/knowledge/reports/PAPER_H/response_carriers_20261227/EDGE_ECHO.md), set P to r249Base reminimization, E to edge synthesis, S to root synthesis, H to the coordinate zero-mean projector and a = (q−1)/q. CL-218 gives PE = −aS. The Gram identity gives E*PE = aH. Consequently the following signed functional needs no newly chosen exterior source.

$$
b_i(X)-b_j(X)=-a\langle g_i-g_j,X\rangle
    + \langle e_i-e_j,(I-P)X\rangle .
$$

The second term can be nonzero on the kernel of P. For X = (I−P)(e_i−e_j) it equals 2/q. Adding that vector to a fixed visible preparation leaves P unchanged. This is an indistinguishability witness across two preparations. It does not say that the exterior of a particular unknown X has this value. Conversely an observable already in the image of P sees no instantaneous orthogonal residual. For a selected transition, the relevant test is the actual transported observable. CL-218 cross_old and cross_fresh already give opposite parent/child overlaps 1/6 and −1/12 at arities 3 and 9 with a zero weighted total. CL-221 closed_is_static gives a restriction for the specified StarStride and a factorization valid for every input. An autonomous sampled law depending only on the parent there acts as the identity on the visible image.

Several later native results make different predictions because their evolutions and readouts differ.

* Phase3_0264/TailLedger.delayed_contact and back_action give shifts −qt and +at of bank and output at the indicated delayed contact, with the old record unchanged there. The square changes include the signed mixed terms −2uqt and +2vat. ClockCharge.no_exterior_switch, on the other hand, makes the specified release invariant under an addition killed by that sector projection.
* Phase3_0267/HiddenFeed.cross_formula and residual_enclosure concern the additive protected rounds W. Write C for the difference of the two register energies, Sx for the difference of the two projected vectors after W, and E for squared norm in this paragraph. Then C(x+y)−C(x) = C(y)+m with m = 2⟨Sx,Wy⟩. Under the binary-site hypothesis, E(y) ≤ ε implies |C(y)| ≤ ε and m² ≤ 4E(x)ε. These bounds hold at every horizon. The calibrated base and hidden example has zero individual balances and combined balance 4Gt after 4+n rounds, attaining the mixed bound. The hidden input is orthogonal to the base. This alone does not identify it as an arbitrary prescribed tail. named_tail and deep_layer_limit supply actual tail statements with their stated cuts.
* Phase3_0267/TraceCriterion distinguishes equality of energies (a²=b²) from equality of both signed histories (b=−a) for the specified calibration and nonzero gain. common_rule_iff excludes exclusive assignment by any common predicate in the latter case.
* Phase3_0252/CRbb48f6c0FeedbackLaw.unique, autonomous and detect establish continuation after a first order and a stronger/weaker rule have been specified under the clean, empty-slot, positive-stock assumptions. The two-step signed area detects a switch. no_first_choice excludes initiation by that strict comparison on the blank bank. CRbb48f6c0IntrinsicOrder.no_delayed_choice and no_first_contact preserve the exchange obstruction for the specified globally exchange-fixed input and equivariant rule. Equal regional energies do not imply this global symmetry.
* Phase3_0266/IntrinsicExecution.both_orders_inequivalent gives the opposite signed reads r and −r on the very same allowed preparation with u t = 1 and r positive, including the same exterior. Energy and silence pass both orders. This compares two laws on one state. It rules out deducing the order from those tests alone.

## The fixed-world distinction in CL-315

Here the evolution is the particular reversible, energy-preserving, state-controlled LoadedContact of Phase3_0264. The resting meter has two real coordinates. Its outlet is the square of the second. It is not the final protected register of an entire measurement train. A common linear isometry on the protected records and this nonlinear update have different stability properties.

IsometricLimit.trim removes the projection of X onto FullReturn.inletCut at depth d. SingleWorld.preserved_prefix and frozen give exact equality through d+1, then the meter of the cut state stays at the full meter value at d+1. IsometricLimit.small_error bounds the energy removed by a cut tending to infinity. In each comparison both states evolve under the same law with no further projections.

SingleWorld.one_world gives a finite-energy example with a divergent first clock moment. The stronger endpoint is Phase3_0265/SparseWorld.fixed_finite_moment. For each r there exists **one** X with conserved energy, a convergent joint inlet charge plus first moment bounded by 4, and arbitrarily late cuts with arbitrarily small removed energy. Its cut meter agrees exactly on the initial interval. From the cutoff time onwards the cut outlet is zero while at a later specified time the full outlet is r². Take r nonzero. The active energy tending to zero in this theorem refers to ClosedReturn.activeEnergy on the specified ports. It is not a statement that all stored meter energy tends to zero. The late release uses prepared stock. The small omitted vector is not required to supply r².

SparsePrice.joint_step assigns the j-th inlet coefficient f_j the cost (j+1)f_j². ClockSquare.operator_divergence checks divergence of the quadratic clock quantity on the specified sparse witness. Conversely, for unit pilot, initial unit meter and all finite partial sums of (j+1)²f_j² bounded by M, UniformMeter.quantitative and OutletStability.quantitative_occupation give, for every n,

$$
 (d+1)|O_n(X)-O_n(\mathrm{trim}_d X)|^2
 \le (d+1)\|z_n(X)-z_n(\mathrm{trim}_d X)\|^2 \le 8M .
$$

This does not make the second moment necessary. The original CL-315 candidate report already gives the analytical sufficient condition with summable reciprocal weights. The next two arguments sharpen the boundary.

## Signed accumulation criterion for one fixed state

**Analytical derivation in ordinary real coordinates, outside Lean.** Assume a unit pilot, nonzero resting meter and a square-summable sequence f_j of actual incoming coordinates. The last condition is also the finite-energy bound for the orthonormal inlet sequence. Use only LoadedContact.inlet_orbit, arrival and history and ContactTreeN.turn. Absorb the initial slot into z₁. For j starting at zero,

$$
 f_j=\langle W_j,X\rangle,\qquad
 z_{j+2}=T(f_j)z_{j+1},\qquad
 T(t)=\left(\frac{1-t^2}{1+t^2},\frac{2t}{1+t^2}\right).
$$

The pair multiplies by plane rotation, with angle 2 arctan(t). The complex notation in this argument is just two real coordinates. For the indicated trim cuts the following four conditions are equivalent.

1. Meter error tends to zero uniformly over all future horizons as d tends to infinity.
2. Outlet error tends to zero uniformly over all future horizons.
3. The full sequence z_n converges.
4. The signed series ∑ f_j converges, allowing conditional convergence.

**Proof.** By the exact prefix and freezing laws, uniform meter approximation is precisely the Cauchy criterion for the full meter. The same holds for the scalar outlet. Convergence of the meter implies convergence of the outlet. Conversely the meter has fixed nonzero radius and the step chord tends to zero since f_j tends to zero. On this circle any specified squared second coordinate has finitely many preimages. For a converging outlet the meter eventually lies in arbitrarily small disjoint neighborhoods of those points by compactness. Its vanishing steps eventually prevent hopping between the neighborhoods. It therefore converges to one point. This inference would fail for a single finite reading.

The difference between 2 arctan(t) and 2t has absolute value at most 2|t|³/3 by integration. A square-summable input is bounded and has summable absolute cubes. Hence the lifted angle series converges exactly when the signed inlet series converges. Conversely, if the points on the circle converge, take a small arc around the limit. The actual increments tend to zero. Eventually successive lifted angles in this arc differ by the actual increments, since an extra whole turn would have magnitude bounded away from zero. The lifted partial sums converge as real numbers. This also explains why modulo-phase readings alone at sparse times are insufficient. A fixed nonzero pilot multiplies the coefficients by a constant and gives the same test. A zero pilot or a zero meter is a degenerate exception.

**Matched occupation control.** Set f₀ = 0. For each k ≥ 1 and 2ᵏ ≤ j+1 < 2ᵏ⁺¹ choose magnitude 1/[2ᵏ(k+1)]. Use positive signs throughout in the first preparation and alternating signs in each band in the second. Both fit the pointwise dyadic bound in BoundedSynthesis.synthesis and have explicit rational names. The synthesis theorem supplies an inlet state orthogonal to the private meter modes and with zero initial slot. Add the same loaded unit pilot and unit meter as in SparseWorld.realize. The two preparations have the same f_j² at every j, with convergent first moment since a band costs at most 2/(k+1)². In one case each band adds 1/(k+1) to the signed series. The increasing total angle is unbounded with vanishing increments, hence the outlet approaches both zero and one along subsequences. In the other case each neighboring pair cancels exactly, and within-pair deviations go to zero. The outlet converges to zero. These are two different full preparations used to disprove sufficiency of all diagonal weights. Each stability comparison separately uses one fixed world.

## Sharp boundary for an entire weighted family

**Analytical extension.** Take fixed finite weights w_j ≥ 1 and a positive inlet budget M. Consider the unit-pilot, unit-meter class allowing every inlet with ∑ w_j f_j² ≤ M in the real Hilbert completion. This is a class test. It imposes no claim that every physical preparation is reachable. Uniform all-future truncation stability for this entire class holds exactly when ∑ 1/w_j is finite.

The sufficient direction is the CL-315 report's comparison. The chord of one turn is at most 2|f_j|. The triangle inequality and weighted Cauchy–Schwarz bound the squared meter error by 4M times the sum of reciprocal weights from d onwards. The outlet error squared inherits this bound. This includes every power w_j=(j+1)^α with α>1.

For the converse, choose disjoint consecutive finite blocks so that the reciprocal sum R on block k is at least 2^(k+1)/M, starting at k=0. Divergence guarantees that each block exists. Within one block start at t=0 and increment t by δ_j = 1/(R w_j). Thus t ends at 1. Set

$$
 f_j=\frac{\delta_j}{1+t(t+\delta_j)} .
$$

Direct multiplication gives T(f_j)T(t) = T(t+δ_j). The block makes one exact quarter-turn, with weighted cost at most ∑ w_j δ_j² = 1/R. The concatenated sequence has cost at most M, so its orthogonal partial sums are Cauchy. Use the resulting **single** inlet state with meter initially (1,0) and zero slot. After every two blocks the outlet is zero. Trimming at this point gives zero forever, while after the next block the full outlet is one. The omitted energy goes to zero. This defeats all-future stability even on that one world. The finite estimate is also two-sided for full transfer, 1/(2R) ≤ cost ≤ 1/R for this construction, since the total chord is √2.

This proof uses the real Hilbert completion and ordinary infinite series. The existing native BoundedSynthesis hypothesis is a particular dyadic bound which arbitrary positive weights need not satisfy. A general constructive Lean port needs named weights, witnessed reciprocal block lengths in the divergent case and a tail modulus or corresponding Cauchy name. In the finite case it needs a reciprocal-tail modulus for an effective depth guarantee. A bare assertion of divergence without witnesses is insufficient for the proposed executable construction.

## What this says about the three coupling classes

**Analytical composition and exhaustive finite check.** Use the three sets of three siblings in UNMARKED.md. Name the successive matchings f,g,k from block 0 to 1, 1 to 2 and 2 to 0. Their return permutation on block 0 is h=k∘g∘f. Only the response history has this loop. Each static sibling pair uses its unique two-edge tree path.

1. **Additive quantities fail.** For equal dipole strength m and positive sibling resistances r_i, the sum of the nine separate path costs is 2m²∑ r_i. Each child occurs twice. At unit resistance this is 18m². The same-time sum of signed differences against any one potential is zero by cancellation at every child. Even if each complete link uses its own time and potential, its sum is the source-block sum minus the target-block sum, independent of the bijection for fixed potentials. If the potential itself evolves differently under a different matching this latter condition no longer holds. The GF3 common sibling factor is c². These tests are blind to the class. Summing separate path costs is distinct from the energy of the sum of the nine oriented sources, which vanishes for this cycle.
2. **Ordered overlap succeeds.** Let D_ab be the sum of the three pair projectors (e_i−e_j)(e_i−e_j)ᵀ/2, in orthonormal bare-edge coordinates. The 00 block of T = D_20 D_12 D_01 is −H_h/8 where H_h is the permutation matrix of h. Each transfer to the next block contributes −1/2. All other diagonal blocks vanish. Hence tr(T) = −Fix(h)/8. Reversing the loop transposes T and preserves the trace.
3. **Retaining the complement matters.** Lift each link to E D_ab E* and put P on the outside of the product. Its finite-rank trace is a tr(T) because E*PE = aH and the D operators kill the constant vector. Inserting P between every two links gives a³ tr(T). At q=9 the two traces are −Fix(h)/9 and −64 Fix(h)/729. This is a diagnostic of ordered projectors, with no assumption that a dissipative projection sequence is the actual time evolution.
4. **A signed single-world test is possible.** For the isometric swaps I−2D on the very same edge coordinates, the actual outgoing block after three complete swaps equals H_h times the incoming block. This holds for arbitrary completed X under this specific word, because the lift fixes the orthogonal complement of the edge span. Measure two independent differences b₀−b₁, b₁−b₂ on block 0 before and after the word. Centering reconstructs each triple up to its irrelevant common offset. If the three initial numbers are distinct, exactly one permutation maps one centered triple to the other. Two equal numbers leave two possibilities, and three equal numbers leave six. The two inverse three-cycles are resolved in a fixed frame. A single observed input cannot certify that the operator is a permutation on all inputs. That is a separate hypothesis to test.

| Cycle class | Labeled matchings | tr(T) | Full projected trace at q=9 | Trace with intermediate projections |
|---|---:|---:|---:|---:|
| Identity | 36 | −3/8 | −1/3 | −64/243 |
| Transposition | 108 | −1/8 | −1/9 | −64/729 |
| Three-cycle | 72 | 0 | 0 | 0 |

For a root preparation S u supported on a balanced first triple, the full swap word followed by P yields first-block root coefficients (1−a)u+aH_h u. Projecting after each link instead yields (1−a)²u+a³H_h u there. Each follows by applying the compression formula in EDGE_ECHO.md, once for the complete word or once per link. The other blocks must also be retained for a full norm balance.

This measurement recovers a realized return under explicit conditions. The traces give no extremum rule and the class counts give no probabilities. No compact gauge group or particle is selected by this computation.

## Reusable next obligation

Use a single fixed world X and the actual history of directed edge drops, retaining the clock of the inlet and the age of the record separately. First test whether the specified evolution realizes the three matching transfers at the observed contacts. Prove an intertwining identity for their action on the measured differences or exhibit leakage and bound it. Use independent controls for reversed order, a symmetric input, and discarded exterior. The two-difference decoder is a falsifiable consequence once this identity holds. The second requirement is a stability estimate for the actual decisive margin at these contacts. Under an exchange symmetry of the entire world and law preserve the tie explicitly. An asymmetric feed can lift a regional tie, but a universal choice of law, initial asymmetry, nine-label sector or time sampling does not follow. In particular, transferring the resting-meter accumulation criterion to a radiative or protected-contact law requires a fresh proof of its evolution and observation equations.
