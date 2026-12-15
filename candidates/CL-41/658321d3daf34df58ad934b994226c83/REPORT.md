# CL-41 / P40: the actual co-moving marked Response atlas

## Statement and scope

Fixed source baseline `1cf5342905d11ceee71ce575524a076bfff27c28`,
Lean 4.35.0, comparison Mathlib pin
`56a005855ea17e0b0958f73ec801ae140b0a1679`.
For every actual marked Response frame `p3fFrame4 o b c ρ`, let F_t
be its entire native family of translates along t : TreeZ. Native
chart transport from F_s to F_t is T_t T_(-s), with T from
`p3selTransport`. This preserves the actual energy pairing, is
identity at repeated indices, composes exactly on triples and
preserves all four co-moving coordinates, including the marked one.
It also preserves the Hamilton chart readout. No classical topology
is required for these native assertions.

The comparison base is the discrete **index set** TreeZ of this actual
family, not a quotient by equality of frames and not a proposed
physical spacetime. The cover has the two-point windows U_s={s,s+1};
successive windows genuinely overlap and all indices are covered.
The metric-oriented spatial model at each index is the existing
Task-XXVI Model. Its three real coordinates are explicitly written
into the actual marked frame with marked coordinate zero, transported
using the native carrier operation, and read back by the real
section. The resulting overlap operation is the identity in
the inherited visible model group. This realizes the comparison
atlas of the actual co-moving family, rather than merely citing the
abstract trivial test atlas over a different base.

The resulting Task-XXVII transition system has neutral
Task-XXXI global kernel-defect state. The inherited ordinary
frame side therefore admits a surjective global lift, with every
fibre having two points when the internal sign kernel has size two.
The same neutral conclusion applies to any specified open cover
using these co-moving identifications.

## Reuse and dependencies

Phase3_0119.SelectionTransport supplies `p3selTransport`,
`p3sel_transport_pair` and `p3sel_transport_inverse`.
Phase3_0126.SpinChartTransport supplies `p3edTransportFrame`,
`p3ed_transport_embed` and the marked chart identity.
The baseline frame and its left Hamilton action come from the
existing native marked algebra; no arbitrary ambient frame is
substituted. `Bridge.RealEvaluation` ports the coordinate coefficients.
The comparison reuses `MetricOrientedRankThreeFamily`,
`TopologicalFrameFamily.toOrdinaryTransitionSystem`,
`task27FrameSide`, `internalLiftable_of_transitions_trivial`,
`internalLiftable_iff_globalKernelDefect_neutral` and
`neutralDefect_constructs_globalTwofoldInternalFrameLift`.
The original negative witness is exactly
`NullSectorTask31.Examples.badSystem`, not a new non-spin example.

## Derivation and countercheck

In a triple move, the two middle translations cancel on the actual
carrier: T_u T_(-t) T_t T_(-s)=T_u T_(-s). Conjugating the two
chart embeddings by native transport carries the source write
operation to the target write operation. Read-after-write then gives
the same coordinates. Consequently the marked axis is kept and the
spatial comparison is the identity, which is an orientation-preserving
isometry. The open-cover equations include repeated as well as distinct
indices. Constant unit internal transitions lift these identity
overlaps, and the inherited kernel-defect theorem supplies the global
object.

The fixed continuous bad system has no compatible continuous internal
lift even though its visible cocycle is a coboundary: for gauges
a₀(x)=1 and a₁(x)=x one has gᵢⱼ(x)=aⱼ(x)aᵢ(x)⁻¹ in all four cases.
Hence its ordinary overlap data become the trivial cocycle after a
visible chart change. This is compatible with non-neutrality of the
**specified fixed system** because that visible chart change is not
required to lift to continuous internal representatives. It cannot
establish an intrinsic non-spin obstruction of its underlying ordinary
bundle. The fixed negative witness and the visible coboundary formula
are both explicit Lean statements in the comparison.

## Primary sources

J. Milnor, *Spin Structures on Manifolds*, L'Enseignement Mathématique
9 (1963), 198–203, original scan:
https://web.math.utk.edu/~afreire/teaching/m664s22/Milnor_Spin_Manifolds.pdf .
Its opening definition is a bundle-level lift of an oriented orthogonal
bundle, not the lifting question for one fixed presentation of
transition functions. The present discrete comparison base is not
postulated to be a Riemannian manifold. Neither Milnor's manifold
obstruction theory nor a Stiefel–Whitney-class identification is
assumed in the proof.

## Implementation and build evidence

Exact detached baseline: 4,800 targeted jobs passed, then three
isolated modules and the check file replayed without candidate warnings.
All 32 endpoint probes used only the allowed axioms, including 10 native
probes allowing just propext and Quot.sound. See build.log, dependencies.log
and axioms.log. No production modules are changed.

## Result and remaining obligations

This instantiates the inherited lift classification on the full
translation-indexed family of every actual fixed marked seed.
The topology here is a stated comparison topology, not a uniqueness
or emergence theorem. Overlaps that change arity, move the marking
independently, or identify unrelated seeds are not this family.
There is no claim of an intrinsic global Ω spin structure, an
identification with a characteristic class, or a full Lorentz
bundle. Existing CL-40/58 concern the separate marked rotation
and admissible transport distinctions. No new required child
arises within the stated co-moving family.

## Integration and paper placement

Classical comparison for P40 with separate native bounds.
Candidate submission does not imply independent review, integration,
paper release or external peer review.
