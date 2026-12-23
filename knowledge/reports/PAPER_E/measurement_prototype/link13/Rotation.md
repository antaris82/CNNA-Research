# Rotation, orientation and what three register readings determine

Import `Rot13Synthesis`. Public names below are in `CNNA.PaperERotor`. The two additional upstream imports are `Phase3_0126.MarkedAlgebras` and `Phase3_0137.ZornQuaternion`. All eight modules use Lean 4.35.0 without Mathlib. The cross-references in the last section are an inventory, not extra proof dependencies.

## Readout result

Identify the already constructed real mode pair $(x,y)$ with $x+iy$ as a coordinate convention. Write $D(q)=x^2+y^2$, $R=(-3+i\sqrt7)/4$ and $q_i=R^iq$. For the existing gain $G>0$ the two stored quadratic readings are $A_i=Gx_i^2$ and $B_i=Gy_i^2$. The instrument index $i$ counts accepted emissions. It does not count raw pilot steps. The storage ages in each reading may be chosen separately.

For any two runs, with $D(q)>0$ for the first, the following equivalence holds.

$$
(A_i,B_i,B_{i+1})=(A'_j,B'_j,B'_{j+1})
\quad\Longleftrightarrow\quad q_i=q'_j\ \lor\ q_i=-q'_j.
$$

[Rot13Decode](Rot13Decode.lean), `decode`, also permits different starting directions, roots, indices and ages. `future` gives equality of the two quadratic readings at every equal subsequent offset. The calculation uses the known rotor and gain. With $c=\mathrm{Re}\,R$, $s=\mathrm{Im}\,R$, the existing `RateRecovery.decoder` and `rate_eq` use

$$
B_{i+1}=s^2 A_i+c^2 B_i+2csG x_i y_i,\qquad 2cs\ne0.
$$

The triple identifies $Gq_i^2=(A_i-B_i)+2iGx_i y_i$. [Rot13Readout](Rot13Readout.lean), `square_rays`, reduces the sign choice to unit representatives. [Rot13Lift](Rot13Lift.lean), `square_fibre`, proves that the only unit elements with equal square differ by a sign. A unit element whose square is one equals its conjugate. Its real part is separated from at least one of $1,-1$, so cancellation in $(x-1)(x+1)=0$ yields the other. The proof uses no equality test on arbitrary amplitudes. The premise $D(q)>0$ allows normalization. The zero case is outside this sign-selection theorem.

[Rot13Source](Rot13Source.lean), `pulse_at`, takes the head of the actual source tape immediately after a fresh pulse of `PaperEPilot.system`. It uses `PaperEPilot.emits`, the finite supply, the matched bank and $K\ge\mathrm{gain}(n)$ for the raw horizon $n$. An accepted slot $t$ has positive pilot bias and exactly $i$ earlier accepted slots. [Rot13Synthesis](Rot13Synthesis.lean), `native_decode`, compares two such heads with the calibrated register triples. The triples are defined by the register protocol for any block index. To collect them from one finite train requires that the following emission also occurs and that its record is available. The theorem does not assert availability after the last pulse. It identifies noiseless intensities, not detector events, efficiencies or latent residual charges. A stability theorem for noisy inversion would require bounds on $G$, $|2cs|$ and the signal strength.

## Which rotation appears where

* [Rot13Port](Rot13Port.lean), `J_plane` and `point_J`, uses the existing normalized commutator `omegaHaarSpectralComplex` for exactly the port anchors in `Trajectory.free`. It acts by $J(x,y)=(-y,x)$ and corresponds to `NullScreen.quarter`. The axis and diagonal operators are the existing port reflection and `omegaHaarSpectralSecondReflection`. The Clifford relation for these two reflections on their plane is `omegaHaarSpectralPlane_clifford` in G572. For a real pair $d$ the test $C_d=d_1 A+d_2 B$ acts as $q\mapsto d\bar q$ on this plane. Here $A,B$ denote the reflections, distinct from the scalar register readings. `test_ext` proves faithfulness. `native_winding` proves $U^k C_d=C_{R^{2k}d}U^k$ there for the actual ordered response $U$.
* `Rot13Readout.bilinear` specializes G673's `r179ComplexForm` to those reflections. Its value is $vw$, complex bilinear, whereas the real energy pairing yields $\operatorname{Re}(\bar v w)$. `winding_read` and `test_read` identify the last two nontrivial Stokes coordinates with $Gq_i^2$ and their projections with the tests. `actual_test` applies this result to a fresh head.
* `Rot13Lift.square_root` gives $w=\sqrt{1/8}(1+i\sqrt7)$ with $w^2=R$. Its real coefficient is the square root of the actual adjacent weight `ffGapAdjacent 0`. In [Rot13Hamilton](Rot13Hamilton.lean), `spin_action`, put $Q(z)=(\Re z,\Im z,0,0)$ and identify a four-vector with its four Hamilton coordinates. For $D(z)=1$, quaternion conjugation by $Q(z)$ fixes the first two coordinates and rotates the last two by $z^2$. `unique_lift` gives exactly $\pm w$ within this axial family for the screen rotation. `source_lift` specializes it to consecutive accepted emissions at arbitrary raw separation. In contrast, `recorded_lift` uses $Q(R)$ for the quadratic records, whose spatial axes are cyclically permuted by `ScreenTransport.cycleAxes`. These are two different rotation angles. No spin-half particle interpretation is required.
* `transverse_generator` in `Rot13Synthesis` identifies the same $J$ on transverse representatives with the existing signed Lorentz action `r177SignedAction` of `r175E34` on any marked four-frame. G659's `r177SignedAction_bracket` is the Lie representation theorem. Our equality is a comparison through the screen coordinates on an embedded plane. It supplies neither a continuous-time generator nor a preferred inertial frame. `frame_step` uses the existing left Hamilton action on a marked frame. The conjugation formula above is a distinct action.
* `embedded_step`, `injection`, `stored_norm` and `embedded_action` use the actual `Zorn.p3epEmbed`, `p3ep_embed_mul`, `p3ep_embed_norm` and `p3ep_embed_injective`. All products in these identities stay inside the associative Hamilton subalgebra. The larger doubled algebra has norm $N(h)-N(k)$ by `p3ep_double_norm`, the split octonion signature. The full indefinite norm is not used as a detector energy. Neither nonassociativity nor an extra degree of freedom enters the prediction.

## A sign control and its physical scope

[Rot13Sense](Rot13Sense.lean), `reverse_axis`, interchanges the actual reflection order. Starting at $(1,0)$, the reversed pilot has coordinates $\overline{R^k}$. `identical_tests` proves equality of the two instantaneous squared readings and the product of successive second coordinates at each raw step. This last product is the bias of the pilot. `distinct_sense` gives $+\sqrt7/4$ and $-\sqrt7/4$ for the two ordered pairings $\langle Jq_i,q_{i+1}\rangle$ with the same reference $J$. The sign comparison changes the ordered response, so it leaves the fixed-dynamics assumption of `decode`. The triangle area convention in `PaperEAction.area` is one half of this pairing.

`Rot13Source.next_pulse` and `covariant_sense` give $sD(q)$ for successive accepted emissions when the first transverse vector is quarter-turned before comparing it with the second. The identity survives any joint Lorentz transport of the two representatives and the chosen orientation. A sign measured against a transported reference differs from an absolute choice of orientation. Experimental access would require a calibrated two-sample phase-sensitive comparison. Neither separate powers nor the pilot signs provide it.

## Scope of nearby results

| Existing result | Scope and remaining identification |
|---|---|
| G571 `omegaHaarSpectralComplex_square`, G572 `omegaHaarSpectralPlane_complex_square`, `ExistingComplex.port_native_J_rebase` | The normalized commutator acts on the ambient space and squares to minus identity on the selected plane. G726 `r187FiniteComplexFamily_common_unit_kernel` prevents extending that inference to the whole space by taking only finitely many of these operators. |
| Phase3_0009 `p3i_complex_action_i`, `p3i_complex_action_energy`, Phase3_0011 `p3k_response_J_strong`, Phase3_0042 `p3ar_line_energy_split` | The existing paired complex action and its approximants concern a specified chain and closure. Identifying that action with this port $J$ on their common support, and proving invariance of all register cuts and the pilot switch, would require further intertwiners. Phase3_0174 `ff_complex_no_cut_local` already excludes simultaneous commutation in its specific single-line transport test. |
| R231 `r231_resolution_identity`, `r231_J_zero_part`, `r231_J_plus_part`, `r231_J_minus_part` | Spectral resolution on the complexified carrier has a residual sector for that operator. It gives no automatic identification of a positive-frequency sector with the measured source. |
| G603 `r166ShellVector_conjugate`, Phase3_0126 `p3ed_actual_action_kernel`, Paper H `spin_commutes_iff`, `h_lie_commutant_scalar` | The shell, finite lifted action and clock commutants have their own frames and symmetry hypotheses. The sign result here concerns the continuous axial family of unit pairs. General Lorentz spin surjectivity and all Mathlib bridge modules are outside these proofs. |
| Phase3_0251 `CR270e0dabPairedRadiation.dual_flight`, `CR270e0dabHaarScreen.oriented_put`, `CR270e0dabMobileFrame.no_global_quarter` | Paired travelling channels, ternary orientation and an overlap obstruction for the specified moving frames are separate constructions. A common action on all those frames is not inferred from a single transverse comparison. |
| Phase3_0252 `CRbb48f6c0ScreenSpin.little_action`, `little_oriented`, `CRbb48f6c0LoopScreenBridge.oriented_channels`, `CRbb48f6c0LoopCharacters.real_equal_weight`, `real_no_pure` | The ray stabilizer includes both orientations. A single real pair entered with an empty second sheet gives equal circular weights and cannot supply a nonzero pure circular character. |
| Phase3_0254 `CR53d36368HelicityTest.packet_character`, `marked_comparison` | Those character statements use circular packets with a lifted action. A physical helicity claim would require constructing the coherent second sheet and connecting its preparation, propagation and analysis to the registered signal. A signed area between emissions alone is insufficient. |
