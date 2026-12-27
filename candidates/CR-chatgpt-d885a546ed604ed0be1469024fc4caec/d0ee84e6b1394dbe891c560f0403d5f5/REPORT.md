# Radiation on Ω | energy, clocks and the two rotation weights

## Statement and scope

CR-chatgpt-d885a546ed604ed0be1469024fc4caec, claim d0ee84e6b1394dbe891c560f0403d5f5. Native Lean 4.35.0. Reservation base db8e1a05ad9233d49fe85fdf6833f9d380678f33. Canonical published claim read back at eda8510be4d833160074837237d7131ce126ce08. Refresh at 870ed9a4e60888e19ef1befa745940151af3f216 adds only twelve Claude events. CL-318 and CL-332 are now closed. Native sources, baseline and the present reservation are unchanged. Author submission, isolated partial result. Independent review requested.

**Main finding.** On the free travelling packet, the phase measured by the lag-one Hilbert pairing is independent of the total Haar weight at fixed length and envelope. One edge cell contributes to the total weight but cannot contribute to that pairing. The increment norm and the oriented pairing give two distinct frequency-sensitive observables. The second result concerns a bilinear null vector from a marked two-component amplitude. A unit phase acts with its square on the transverse vector and with opposite weights on the two amplitude components. Positive reciprocal changes of the two null readings lift by positive square roots to that amplitude. Applied to the two disjoint real read pairs from the funded receiver, the squared norm of their **sum** is exactly the previously found spread. Each summand is null. No particle masses, common occupation, electric charge or absolute time are assumed or inferred.

## Reuse and dependencies

See [CONTEXT.md](CONTEXT.md) for the English A–H interface audit, alternate meanings of time, local and global response, the two types of transport, CAR restrictions, existing oscillator, geometry and assigned tasks. [pins.tsv](pins.tsv) binds 63 source or document paths by SHA-256. [sweep.py](sweep.py) scans paths and text of **all tracked Lean files** and searches the rebuilt catalogue. Topic counts overlap and include old candidates, classical comparison and tools. These counts describe retrieval, not proof coverage. The search at the claim readback included 5,643 Lean files, of which 3,122 matched explicit Lake module paths, 1,675 records, 16,780 anchors, 356 proof obligations, 412 change rows and 9 threads. Source review concentrated on the named chains. The 0029 production graph already contains the signed clock and the packet spread identity. The two-time theorem in PhaseRead is used as a comparison. The new affine and skipped sampling results use the actual funded recurrence.

The formal arguments use TreeN, TreeR QStar and the named Haar energy completion at any anchor p. Site c, Ports, the marked frame, the step and the packet envelope are explicit parameters. The spinor comparison selects a real-linear identification with a quaternion. There is no assumed equivalence of the following dynamical carriers.

| Carrier | Actual operation and read | Limits on reuse |
|---|---|---|
| DonorReload at SixArm.Site | next, run, preloaded start, contact, actual incoming modes and projected sibling taps | Signed samples require addressed access. The derived field equation acts on indices. |
| PhasePackets at Ports | MemoryLaw drive on each of two real copies, put and step_packet, pair on both copies | This is an outgoing travelling packet. A source that launches this very packet in the funded world is still needed. |
| Marked four-frame | p3ea_leftH acting on a written quaternion, visible lifts, null screens | The chosen representation is algebraic. Realization by one selected history at moving sites remains open. |
| Real pair list | ModeClock.packet_clock and the actual tail read list | Grouping into pairs is specified. The two entries have not been independently measured as spacetime momentum. |

## Derivation and countercheck

The only substantive proof contributor to this submission is ChatGPT. The first five modules are adopted byte-for-byte from the ChatGPT draft CNNA_FundedRead_2026-12-27.zip, candidates/CL-327/unsealed/src, declared at reservation, source-manifest SHA-256 e0ca0ca4f848bd2d83933d81badc01cd80ff2e8a8e92326a86f5a295f6dd46d4. No part of the sealed CL-327 attempt was altered. Six additional modules were authored for this claim. Prior integrated endpoints are invoked as lemmas with their existing provenance. No proof from the CL-277 attempt or another actor's unsealed draft was copied.

### 1. Energy and a measured phase on the free packet

Let the pair of real vectors be X=(A,B) and its actual successor Y=(C,D). PacketCorrelation.covar reads

$$
Q(X,Y)=(\langle A,C\rangle+\langle B,D\rangle,
         \langle A,D\rangle-\langle B,C\rangle).
$$

For any unit rotation z, any envelope v of squared size S and any starting address j, take the existing packet of length N=n+1. Write W for PhasePackets.mass, the sum of the two squared norms. Theorems measured, decode, equal_weight, no_mass_decoder, one_cell and phase_and_increment give

$$
W=NS,\quad Q=(N-1)S z,\quad
\|Y-X\|^2=2S+2(N-1)S(1-\Re z).
$$

The phase is obtained by a comparison of the actual pairings. Orthogonality eliminates the unmatched leading cell. Each of the n overlapping terms contributes S z. The proof uses step_packet, read_pair, observe_before, observe_head and size_phase. The two boundary cells give the 2S increment cost, even at zero phase. For N at least two and S positive, the equation Q=(W−S)u has the unique solution u=z, without an inverse oracle. For N=1 even the state is independent of z. For S=0 the read is degenerate. For fixed N and v the scalar W cannot return distinct phases selected by the preparer. In particular a common positive action coefficient times distinct positive principal frequencies cannot give this same W for both. The theorem does not rule out a different Hamiltonian or a preparation selecting an envelope and an occupation.

On the classical unit circle write z=exp(iθ). For A₀=W−S, the independent signed lag is A₀ sin θ, and the corrected squared difference is 4A₀ sin²(θ/2). On 0<θ<π with a specified short step Δt, division by Δt and Δt² respectively gives the usual first- and second-order small-step limits at fixed A₀ and θ=ωΔt. This is an analytical comparison. No such physical limit or value of A₀ was inserted into Lean. Equal read weights can give different frequency-sensitive observations, for example z=(3/5,4/5) and (4/5,3/5) with S positive. For the two choices the normalized signed lags are 4/5 and 3/5 and the corrected squared increments per A₀ are 4/5 and 2/5. Reversing z conjugates Q and preserves the increment cost. Sampling cannot resolve integer windings without a branch or refinement test. Two real sheets are used for Q. RealAnalyzer gives separate conditional one-sheet reads.

**Operational energy test.** A photon comparison needs a positive single-excitation energy difference ΔE at fixed occupation change and an independently determined angular frequency. Use a normalized, mode-matched source and vacuum control. Subtract the baseline and account for incoming work, outgoing energy, unobserved modes and residual excitation on both histories. Reverse the direction and also change the carrier at the same clock reading. Compare ΔE₁ ω₂ with ΔE₂ ω₁ before estimating a common slope. A nonzero intercept, helicity dependence, variable occupation, or drift with window length after the known edge correction each calls for a separate test. The arm ladder gap and the signed lag are candidates for different parts of this protocol. MaxwellChannel.no_creator_match already excludes a direct identification of the specified raising law with transport. A universal physical action quantum and its units remain open.

### 2. Response, receiver clocks and the exterior

In FundedRead through FundedWindow, put a=cl104A b, q=cl104Beta b, w=q²=1−a², t=a(1+a). Here t is a recurrence coefficient. At the specified start the first two nonzero inlet contacts have signs +1 and −1. The stored fresh values f₁=a(1+w), f₂=−f₁−w², f₃=w³ and the free tail rₙ=f₃₊ₙ satisfy

$$
r_{n+2}=t r_{n+1}-a r_n,\qquad
D_n=r_{n+1}^2-r_n r_{n+2}\ne0,\qquad D_{n+1}=aD_n .
$$

The proof of nondegeneracy uses the funded state itself. The first three signed taps implement the local graph-debit identity under the explicit next-slot silence condition. At a single cut 7+j, six addressed taps recover a and the second graph debit via validRead. This is an identifiability result. There is no claim of minimality or of a noninvasive reader. The surviving reserve plus donor squared stock is q⁶ and their projections keep alternating. The written amplitude f₃=q⁶ contributes f₃² to its own mode.

ProtectedClock proves for any fixed gain g and additive offset d that the successive differences of g rₙ+d have determinant g²wDₙ. Five samples still determine a for g nonzero. Taking every second original sample instead gives the determinant t²Dₙ with ratio a². Thus the raw one-step and two-step clocks have a definite relative test. This is a decay factor, not a phase angle. For the underdamped recurrence, 4a−t²=a(1−a)(a²+3a+4)>0, and the classical eigenphase satisfies cos θ=t/(2√a). This is a different evolution from the free packet. A drifting gain spoils the constant-gain inference. The initial determinant w⁶/(1+a)² becomes small at high arity, so exact injectivity does not supply a noise bound.

FundedFlux works for an arbitrary full x, with H=DonorReload.next, Rⱼ the regional tap, I₀ the actual slot and Iⱼ₊₁ the j-th incoming mode. The equations R₀(Hx)=f(x), Rⱼ₊₁(Hx)=Rⱼ(x), Iⱼ(Hx)=Iⱼ₊₁(x) follow from self-adjoint reminimization, fixed regional modes, donor transport and the sibling writer. Both sums and differences R±I obey the centered interior wave recurrence. Their product is the oriented current R²−I². For m=j+1 and the sum Bₘ of R²+I² on indices below m, balance gives

$$
B_m(Hx)-B_m(x)=f(x)^2-I_0(x)^2+I_m(x)^2-R_{m-1}(x)^2 .
$$

The outer incident term is indispensable. The sum is a window of squared probes, without assuming exhaustion of the full energy. The two probes occupy different sites. This equation alone neither constructs a local Maxwell field nor establishes co-location of the observations.

### 3. Rotation weights, boosts and a possible matter sector

AxisCurrent and RadiationBridge write the two complex-coordinate pairs (u,v) as quaternion coordinates (Re u, Im u, Re v, −Im v) on the marked frame. The actual left action of (Re q, Im q,0,0) sends them to (qu, conjugate(q)v). For a unit q the transverse product u conjugate(v) consequently turns by q². spin_screen checks the same turn on the existing null quotient. same_orientation combines the free-packet phase decoder with the existing opposite circular characters evaluated at q². The temporal phase z and rotation q are independent. The relation lifted is the specified action on packets. It is not a proof of a physical symmetry of every possible history. central_witness contrasts the squared visible action with the nontrivial squared lift on the written unit. The minus sign is observable as a vector difference in this representation. Measuring it would need a relative phase reference.

For complex-coordinate pairs define
$$
J(u,v)=(|u|^2+|v|^2, |u|^2-|v|^2, 2\Re(u\bar v),2\Im(u\bar v)).
$$
The vector is null for the existing (+−−−) form and invariant under a common unit phase. For any supplied ResponseCone.Boost with factors U,V positive and UV=1 the native square root gives the lift (√U u,√V v). Its product is unchanged transversely. The two longitudinal coordinates transform by the actual NullScreen boost with coefficients (U+V)/2 and (U−V)/2. The two rays scale by U and V. null_clock_lift obtains this family from the existing directed readings of a real pair **when its signed rate is positive**. This does not give a rest frame to a null ray. screen_energy_obstruction shows why the previously available waveAct on a single pulse is insufficient. The axial action fixes this pulse. Any nonzero read of that unchanged input fails to scale by U≠1 if the reader itself and the address are held fixed. A successful Doppler test must include a changed observer or sampling operation, independently realized.

For real x,y, real_split identifies J with the energy-like norm, current, signed rate and zero. spread_metric proves for **every finite list** that the Minkowski square of the sum is ModeClock.spread. In particular funded_nonnull and packet_defect yield 4t²Dₙ²≠0 for the two disjoint tail pairs. The separate aligned PacketTime.saturated example remains consistent. Analytically, for two general complex pairs, expansion of the same form gives
$$
[J(u,v)+J(r,s)]^2=4|us-vr|^2.
$$
This last complex-pair extension was checked exactly on a finite grid, with the real-list version proved in Lean. Collinearity kills the term and opposite directions can produce it even for two null vectors. The ModeClock.gap coefficient, the boundary increment, the symbol PhasePackets.mass and this invariant of a sum have distinct definitions. None is a measured one-particle mass. To test a mass term one needs an independently calibrated single-excitation dispersion and a surviving invariant under changes of resolution, grouping and frame.

These weights are compatible with an axial spinor/vector comparison. The test stops short of constructing a Lorentz representation on charged localized excitations. A current invariant under a common phase is not yet a conserved electric current. LocalStar.Rootless.g_mode_car and g_escape_fermion_normalization are the proper-corner opportunity and full-unit obstruction. Test a two-component charged mode with a second localized mode, anticommutation across sites, a common unit, a continuity equation and backreaction on the same transverse characteristic before claiming an electron field. See CONTEXT.md.

## Primary sources

* A. Einstein, [On the Electrodynamics of Moving Bodies](https://fourmilab.ch/etexts/einstein/specrel/specrel.pdf), 1905, §§7–8, especially the transformation of energy and frequency of a light complex. They acquire a common factor in that comparison. This does not fix a photon occupation or derive a Planck constant.
* P. A. M. Dirac, [The Quantum Theory of the Electron](https://www.math.ucsd.edu/~nwallach/Dirac1928.pdf), 1928, opening discussion and relativistic wave equation. A finite lift is a much weaker test than the spin dynamics of the relativistic electron.
* M. Havukainen, [Wavelets as basis functions in canonical quantization](https://arxiv.org/pdf/quant-ph/0006083), 2000, introduction and mode change. Canonical quantization is the starting setting there. An orthogonal Haar system cannot establish canonical field dynamics by analogy.
* Comparison definitions checked in [Tong, The Standard Model, §1](https://www.damtp.cam.ac.uk/user/tong/sm/standardmodel1.pdf), helicity and polarization, [QFT §5](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S5.html), fermionic quantization, [§6.3](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S6.html), matter current and coupling, and [University of Maryland, Physics 404, Lecture 10](https://www.physics.umd.edu/courses/Phys404/Anlage_Spring10/Lecture%2010%20Phys%20404.pdf), first page, energy per occupation. These references set comparison criteria and are not premises in the native proofs. No novelty or empirical claim.

## Implementation and build evidence

All eleven files are in src. Namespaces CNNA.FundedRead, CNNA.PacketCorrelation and CNNA.AxisCurrent. Run `LEAN_NUM_THREADS=1 LEAN_PATH=<compiled-native-stock> python3 replay.py <fresh-output-directory>` from this attempt. Direct native Lean with the pinned stock, no Mathlib. The individual commands, source hashes and exit codes are in [build.log](build.log). The first concurrent replay of all modules after successful compilation ended with signal 9, recorded as −9 in combined-attempt.log. Its cause is undetermined. Serial replay of each module passed. [axioms.log](axioms.log) covers all 80 public theorems and 35 public definitions, 95 with propext and Quot.sound, 20 with Quot.sound alone. Development errors in rewrites, namespace resolution and duplicate declarations were corrected before this clean run. Sixteen selected stock modules were replayed separately in stock.log. An earlier partial path shadowed sibling imports and symbolic links prevented discovery. Full dependency paths and ordinary copies of the selected objects resolved that issue. No new registered audit, production change, full build, export or independent verification.

Run `python3 controls.py` for the [24,947 exact arithmetic checks](controls.json) of signed overlaps, edge terms, quaternion action, null and combined invariants, reciprocal boosts, the scaled receiver update, two sample strides, affine controls and boundary flux. These finite checks use separate coordinate calculations. They do not prove world realizability, convergence or experimental agreement.

## Result and remaining obligations

Partial. Independent review should first replay the signs and the unmatched cell, then compare the four-component lift with the actual boost, then test the funded window with incoming exterior energy. No claim of full SRT, physical photon identification, a Planck law, photon mass, charged matter, gauge dynamics, or a full 3+1 Maxwell solution. The global overlaps, a derived direction, positive-frequency selection, spacetime locality, propagation of both divergence constraints, a calibrated detector and the H17/H13 bridge remain open. No new blocking child is asserted. The existing Haar photon obligation CR-chatgpt-0b25114c288743cb8e069f09fec94356 covers the next sector and coupling tests, with CL-183 and CL-204 as existing reuse targets.

## Integration and paper placement

A/B for completion hypotheses, C for axial weights, D1/D2 for the pairing, current and order of updates, E/F for protected clocks, G for occupation and CAR, H for two-frame tests. Preserve the existing claims in R2. After independent acceptance, use a fresh registered Phase3 group with explicit import rewrites within the candidate DAG, recheck all endpoints, record scoped evidence and add the paper links. No integration or closure is claimed by this report.
