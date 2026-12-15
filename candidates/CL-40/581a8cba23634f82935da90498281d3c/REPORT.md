# CL-40 / P38–P39: marked Clifford and spin comparison

## Statement and scope

This isolated classical comparison uses Lean 4.35.0, main baseline
`ce59cce3698f7214e69069368d75b25ca607c74d`, and the repository's existing
Mathlib pin `56a005855ea17e0b0958f73ec801ae140b0a1679`. The specific marked
Response frame is `p3fFrame4 o b c ρ`, with exactly the actual finite lift
`ResponseSpinFixture.LiftedUnit`. No new freestanding real chart is assumed.

* Evaluating the actual twisted quadratic form gives `Task11.qN`, with
  signature (+---), not the all-positive form used to define the native
  Euclidean bivector action. The signature comparison uses the same rays,
  mark and frame as the native form. The real spin chart has an existing
  coordinate section `spinInput`.
* With the classical spatial generators e₀,e₁,e₂ and ω=e₀e₁e₂, map the three
  Hamilton coordinates to Jᵢ=−ωeᵢ: (−e₁e₂,+e₀e₂,−e₀e₁). These are the three
  oriented spatial wedges in the existing Task11 iota map and hence in its
  even-Lorentz-Clifford diagram. They have square −1, Hamilton products,
  and reversion sends each to its negative.
* The map Φ sends Hamilton product to Clifford product and Hamilton
  conjugation to Clifford reversion. Actual marked chart readout followed by
  Φ intertwines the native left action and the existing actual general
  bivector action: 2Φ(A_B u) = −(Φ(Q₊(B))Φ(u)+Φ(u)Φ(Q₋(B))).
  Here Φ(u) denotes the evaluated `p3ea_readH o F u`, not a map on an
  unmarked space. Order is load-bearing. For the purely spatial slice,
  Q₋=−Q₊ and the formula becomes the oriented infinitesimal spatial
  commutator with a negative half.
* For every one of the eight actual lifts and every input in the actual chart,
  the Response action read back as a Clifford paravector is exactly
  `Task11.spinAct`. The lifts A and B have images J₀ and J₂; their product
  has image −J₁. The induced map is the existing classical proper Lorentz
  map, with the marked positive axis fixed. The visible conjugation kills the
  central sign, which the
  left action does not kill. The finite rotations are not a native
  representation of the full continuous Lorentz group.

## Reuse and dependencies

The native provenance is G644 `r175BivAction`/`r175Coords_embed`, G647
`r175QuaternionAction_global` and the oriented pair `r175QuatPlus`/
`r175QuatMinus`; Phase3_0125.MarkedChart and Phase3_0126.MarkedAlgebras,
SpinHamilton, SpinWanderBridge and SpinFaithfulness supply the actual marked
forms, read/write, finite lifts, action and central-sign separation.
`Bridge.AlgebraEvaluation` ports existing Hamilton multiplication and
conjugation; `Bridge.ResponseChart` ports the actual signed form.
`Task9.cle_sq`, `Task9.cle_anticomm` and `Task9.omega_central` are the
classical Clifford relations. `Task11.iota_bvec_bvec` identifies the spatial
products, and `Task11.iota_wedge_eq_even` factors them through the existing
`Task11.evenEquivCl3` (whose forward homomorphism is `evenToCl3`).
`Task11.spinAct` supplies the multiplication and reversion action. `Task11.spinLor_unique` and
`Task11.spinLorEquiv_mem_GLor` identify the induced carrier map and its proper
Lorentz membership. The
existing classical `SpinLorentz.spin_lorentz_double_cover` remains a
separate theorem, not an assumption that all its lifts have native inputs.
The missing construction was the commuting comparison on the concrete
Response frame (ProblemReview04 P39). CL-41's atlas instances and CL-39's
marked phase with reference line are separate, not reimplemented.

## Derivation and countercheck

Since ω is central and ω²=−1, JᵢJⱼ=−eᵢeⱼ. For i≠j the product changes sign
when the factors are swapped. The association x=(a,v) ↦ a+e(v) is a
paravector, not Φ(x); the two are related by a+ω(Φ(x)−a).
A unit lift fixes the real part under Hamilton conjugation, and its right
factor is the reverse, not the lift itself. This gives the commuting
finite rotation square. The actual all-positive bivector action transports
as two *ordered* quaternion actions. Coincidence on the spatial commutator
does not identify the six Euclidean actions with six Lorentz generators.
`countercheck.py` independently multiplies real Cl(3,0) bitmask words and
Hamilton tuples over exact fractions, testing the ordered signs, both
actions, the Lorentz paravector norm and the eight lifted conjugations.

## Primary sources

* W. R. Hamilton, *On Quaternions; or on a new System of Imaginaries in
  Algebra*, Philosophical Magazine (1844–1850), §§1–3,
  https://www.maths.tcd.ie/pub/HistMath/People/Hamilton/OnQuat/OnQuat.pdf .
  The coordinate i,j,k multiplication fixes the order convention here;
  Hamilton does not provide our Response carrier or its transition maps.
* W. K. Clifford, *Applications of Grassmann’s Extensive Algebra*,
  American Journal of Mathematics 1(4), 350–358 (1878), pp. 351–352,
  https://doi.org/10.2307/2369379 . The original quaternion/extension
  comparison fixes the historical comparison, not the sign convention of
  Lean's `ι(v)^2=q(v)`, which is checked via the pinned theorem.
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton (1989),
  Ch. I on Clifford and spin groups, for modern terminology;
  https://press.princeton.edu/books/hardcover/9780691085425/spin-geometry .
  Neither the historical comparison nor the global classical double cover
  is used to infer a native global lift.

## Implementation and build evidence

On the exact detached claim baseline, the targeted dependency build passed
(4,855 jobs). All three isolated modules and the check file replayed with
no candidate warnings. All 42 public endpoint probes used only propext,
Classical.choice and Quot.sound. The 2,464 exact rational controls passed.
See build.log, dependencies.log, axioms.log and countercheck.log. This is
not full project CI and neither independent review nor integration. No
production source changes.

## Result and remaining obligations

The chart and finite group hypotheses are
essential; no native full spin representation, new primitive word,
canonical atlas, continuously varying marking, or physical boost is
asserted. These are existing scope boundaries, not new required children.

## Integration and paper placement

Classical comparison for P38–P39. Submit only the isolated candidate and
its evidence; independent kernel review, mathematical countercheck and
algorithmic integration are separate. No claim of external peer review.
