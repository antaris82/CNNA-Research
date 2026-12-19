# Fixed-cut readout of an autonomous native sibling contrast

Two isolated native Lean drafts for Paper E/F. Base be7209f7ee5cca0c9d8a560cf5bade447dc237e8, tree 26c69ff45a9d6537f4a20778650c673cc52ad3b8. No catalogue registration, claim, seal, branch push or independent review.

## Actual construction

Use the CL-107 word U, the ordered sibling reflections followed by the base reflection, on the same Ω Haar energy completion. Fix a distinct sibling list L and a sum-zero contrast f on L. Set v to its actual chart mode, A to the sum of the actual sibling projections, P₀ to the base projection, and λ=1/P² (P is arity). Let x=(I−P₀)Av and choose positive b with b²=λ(1−λ). The balanced modal basis is (b v,x). The two signed scalar channels for any ambient y are

    R₀(y)=b⟨v,P₀y⟩,
    R₁(y)=Σᵢ⟨v,Pᵢy⟩−λ⟨v,P₀y⟩.

With two marked siblings this uses three underlying cuts, but only two resulting scalar channels. Each projection here specifies a read on y; no projection is inserted as an intervention before the next U.

## Checked results

- FixedPhaseReadDraft.lean: the channels equal ⟨b v,y⟩ and ⟨x,y⟩. This uses the actual eigen-equation, self-adjoint cut projections and residual decomposition. By pulling each test vector back through the inverse rotation in its actual invariant plane, prove R(Uy)=Rot R(y) for every ambient y, not only prepared plane vectors. The read norm is preserved, and all finite powers obey the autonomous rule. Hence any two states with equal reads have equal future reads; hidden coordinates outside the selected plane cannot force this pair for this particular word.
- On a contrast chart state a·(b v)+d·x the read is exactly the same nonzero scale b²⟨v,v⟩ times (a,d) when nondegenerate. This gives native injectivity. FixedPhaseWitnessDraft.lean constructs positive roots in the native carrier and establishes nonzero calibration for a proper marked list with two distinct members. It reuses the already integrated contrast witness instead of postulating independence of the sibling coordinates.
- Negative control: for the actual residual x the whole base projection is zero, but after one U the base projection is nonzero in the nondegenerate case. This excludes a one-cut autonomous description of this phase. A general sufficiency theorem says any larger read preserving the individual cut projections preserves both coordinates. It does not assert that a single canonical geometrically bounded region realizes all those projections.

## Dependencies and meaning

Reuse CL-95/CL-107 actual word, pairing-preserving primitive reflections, ff_mc_sibling_contrast_eigen, c99_proper_contrast_witness, and the G632 native root. No Mathlib, new axiom or added registered module. The temporary Audit.lean.txt is a replay driver only; it is not imported by the drafts. Lean build, all-constants audit and exact rational controls are included. The rational control uses the unbalanced basis with Gram diag(1, λ(1−λ)), and an independent extra component that cancels in the aggregate read. It checks the identities, not physical locality.

Boundary comparison: Lidar, Chuang and Whaley, Decoherence-Free Subspaces for Quantum Computation, PRL 81, 2594–2597 (1998), https://doi.org/10.1103/PhysRevLett.81.2594 and https://arxiv.org/abs/quant-ph/9807004. Their protection condition concerns the generators of the specified error dynamics, not survival under just one word. Here the exact statement is for one actual CNNA word; robustness under other nearby steps and a fixed bounded geometric region are separate. No claim is made about a detector producing both signed data without disturbance, commutativity of physical instruments, a detector event, or autonomous physical particle creation.

Next proof target: locate, or rule out, an already defined fixed regional Response projector retaining the base and marked-cut tests, then repeat the invariance test for the enlarged allowed set of dynamical words. Only the finite fixed footprint in terms of actual cuts, not that stronger localization, follows here.

## Executed replay

Pinned Lean 4.35.0. Registered dependency build: 1117 jobs, success. Both modules: exit 0, no warnings. All 91 draft constants, including generated/private constants, within propext and Quot.sound. Exact controls: 24,948 modal ledgers and 44 base-only fixtures.
