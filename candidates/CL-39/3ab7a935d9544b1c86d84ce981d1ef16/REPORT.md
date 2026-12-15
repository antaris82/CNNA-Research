# CL-39 / P37: relative contrast of the marked Ω holonomy with an actual reference line

## Statement and scope

Claim 3ab7a935d9544b1c86d84ce981d1ef16, baseline f1bb7c513b2b7aa1d8308a12d3f6b9b98323bb32. On the named Ω carrier fix a marking at adjacent nodes v and w. Bind the actual marked holonomy to the first plane in a real four-dimensional chart. The other plane consists of two actual orthogonal edge units outside both finite shell supports. Equip the chart with the positive-frame quarter-turn on each plane. The extension used here acts by the actual marked rotation on the first complex line and the identity on the reference line. For phase z with |z|=1 the balanced two-line packet has squared projective defect (1 − Re z)/2, strictly positive if the marked holonomy moves the designated marking vector.

This is a finite-dimensional classical comparison on an actual native carrier. The reference extension is specified explicitly, not forced by the predicate r173Holonomy (which constrains only the marked plane). No assertion that a particular globally supplied H fixes the reference outside the plane, that this extension is a primitive reflection word, or that a canonical global J extends the two chosen quarter-turns.

## Reuse and dependencies

P37 and its existing ProjectiveDistance/ProjectiveOrientation and ResponseGeometryBridge anchors already provide the energy-pairing scope and the scalar contrast target. G656.r176Marked_holonomy_rotation gives the oriented orthonormal frame and unit rotation q for the actual marked plane. G636.r173MarkedRectangle_holonomy_exists and G689.r181Holonomy_not_unique_endpoint distinguish a genuinely moving marking loop from the identity. G594.r164ShellProjection_coord_out, G596.r164MarkedShell_nodup, and G592.r163EdgeUnit_pair_self / r163EdgeUnit_pair_distinct identify the orthogonal reference without an added Hilbert factor. H1e5a.omegaParentIter_injective and the existing Bridge.FiniteIndexPort arithmetic provide an infinite sequence of distinct Ω edge indices. Bridge.RealEvaluation transfers exact native scalars to real coordinates with injectivity. This package does not need the still-unintegrated CL-23 global representation.

## Derivation and countercheck

Both native marking vectors are supported on the two finite marked shells. A parent-ray sequence has pairwise distinct edge labels as edges of Ω, so one can avoid both shells and then avoid the first chosen edge when choosing the second. The pairings against the supported vectors vanish by the shell-coordinate theorem; they vanish on all of the marked plane by bilinearity. The resulting two orthonormal planes have all cross pairings zero. This argument also allows a finite family of marked shell supports if a common reference is desired across a specified finite marking path.

Take chart coordinates (z,w) in C², with real and imaginary parts as coefficients of the two actual native real frames using realInput. The native energy pairing is the real part of the coordinate Hermitian product. In particular the real chart is injective, so scalar multiplication by i in these coordinates is an unambiguous J on its image. The marked action in its oriented plane is exact multiplication by z, with Re z and Im z determined by the recorded q. The declared lift L(z)(u,w)=(zu,w) commutes with the common J and fixes the nonzero reference. If z=1, real-scalar injectivity would make the actual marked action the identity on that plane, contrary to the moved marking vector. An available moving rectangle thus supplies nonzero contrast within this chart without choosing an angle parameter.

The unit packet (1,1)/sqrt(2) has overlap (1+z)/2 with its transported version, so its squared projective defect is 1−|(1+z)/2|²=(1−Re z)/2. If both components acquire the same phase instead, the result is in the original projective line and the defect is zero. Identity holonomy and z=−1 give the endpoints zero and one. The independent Fraction control covers 288 rational unit phases and explicitly compares the same-phase control. The finite sweep is not a proof of the real/complex identity.

## Primary sources

N. Mukunda and R. Simon, *Quantum Kinematic Approach to the Geometric Phase. I. General Formalism*, Annals of Physics 228 (1993), 205–268, [DOI 10.1006/aphy.1993.1093](https://www.sciencedirect.com/science/article/pii/S0003491683710936). Checked the authors' abstract for its Hilbert-space kinematic phase of smooth unit-vector paths and gauge invariance. This is a comparator for the projective reading, not a derivation of the discrete Ω marking loop or an identification with dynamical or Berry phase. The article body was not relied on.

## Implementation and build evidence

The candidate sources separate native reference support, scalar complex contrast, and actual carrier binding. A detached baseline replay on Lean 4.35.0 / Mathlib 56a0058 completed 3,289 targeted jobs, three isolated modules, 21 public axiom probes (only propext, Classical.choice, Quot.sound), and 288 rational controls; no candidate diagnostics. Run replay.txt with Bash from the detached baseline. See build.log and axioms.log. No full comparison build, CI, integration, or external review is implied.

## Result and remaining obligations

Independent review required. The exact target is the existence of the stated comparison extension on the actual carrier; automatic identity on the complement, global J, primitive-word synthesis of the lift, physical reference generation and an experimental readout are not claimed. Existing CL-40/41 concern different global action/lift binding. No blocking child for those separate scopes.

## Integration and paper placement

Register only as a classical chart comparison for C, with a possible cross-reference in E. Cite the real pairing identity and fixed-reference hypothesis explicitly. Preserve distinction between an actual marked action restricted to its plane and the constructed extension on the comparison carrier.
