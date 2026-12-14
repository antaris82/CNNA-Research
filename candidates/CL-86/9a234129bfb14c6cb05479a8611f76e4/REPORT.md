# CL-86 / P103: defect of the actual ambient Ω pair shift

## Statement and scope

Claim `9a234129bfb14c6cb05479a8611f76e4` is bound to source commit `47383dcb32e4b5979a11a7dcbce0aaa2b4253211` and baseline SHA-256 `1f07bac1271dc8b8d89ec06f64ef4cb362338f1987fd314c8e98ad4db4273fe9`. Lean 4.35.0. For every actual anchor `o`, arity parameter `b`, child `x` and branch prefix `ρ`, let T be the extension of the native ambient forward pair shift and S its adjoint, identified with the native backward pair shift on embedded vectors. For every natural n, the defect of T to the n-th power is `D_n = I - T^n S^n`. The finite sum is `D_n = Σ_{k<n} T^k D_1 S^k`. Its range is the span of the n mutually orthogonal translates of the native two-dimensional head; the real rank is exactly `2*n`. Includes n=0. Classical comparison, not a new native axiom or physical time law.

## Reuse and dependencies

The native carrier is `LocalStar.Rootless.R174Vector` (the named ambient Ω energy completion). Reuse `omegaHaarCompletion_pair_definite`, the native additive/scaling laws and `Bridge.RealEvaluation.realValue` / `realInput`. `p3bh_ambient_shift_pair` gives the norm isometry; `p3bi_ambient_adjoint` in `Phase3_0059.AmbientShiftLaws` supplies the exact native adjoint identity. `p3bi_ambient_defect_split` and `p3bi_defect_coordinates` give the one-step split and read the first two coefficients against the existing native unit increments. `p3bj_omega_shift_defect_twice` and its orthogonality endpoint are the existing two-step results, not a proof of arbitrary n. No parallel shift model, choice of new head, or hypothesis of vanishing residual is used. This is separate from the P96 mean-free mass-space spectral completion and from a full Wold decomposition.

## Derivation and countercheck

1. Scalarize the actual native pairing and native vector laws via `realValue` and its inverse. The resulting inner product is definite by the native pair-definiteness theorem. `embed` is the canonical injective dense completion map and `embed_pair` preserves the native pairing exactly.
2. The native ambient adjoint identity yields linearity of the forward shift. Extend its isometry to the Hilbert completion; identify the Hilbert adjoint with the native backwards map on embedded vectors by density. The residual is not removed: the extension fixes embedded native vectors on which the projector vanishes.
3. Prove the algebraic telescoping identity separately; it uses only the bounded linear maps and not the adjoint hypothesis. The range, orthogonality and dimension use the left-inverse and adjoint laws. An excess of backward steps annihilates each translated head. Translates at different indices are orthogonal; at the same index their Gram matrix is unchanged by isometry. The range is exactly, not just contained in, their span since the defect fixes each translated head with index below n.
4. Identify the actual first defect with the two native coefficient vectors on embeds. Continuity and closedness of their finite-dimensional span give the same range bound on the full comparison Hilbert space. Apply the abstract theorem, then identify the resulting defect on native vectors for every n. Rank 0, 2 and 4 examples check the empty, one- and two-step cases. No surjectivity/unitarity hypothesis on T is smuggled into S; the native construction is an isometry with a nontrivial head.

## Primary sources

P. Masani, *Isometric flows on Hilbert space*, Bull. Amer. Math. Soc. 68 (1962), 624–632, [DOI](https://doi.org/10.1090/S0002-9904-1962-10878-7), [article scan](https://scispace.com/pdf/isometric-flows-on-hilbert-space-1eigsdr76q.pdf#page=1), introduction, equation (1.1) and the immediately following orthogonality assertion, checked in the text. It states the general wandering-range mechanism for a complex isometry. The present finite identity is over a real Hilbert space and binds the wandering head to the two actual native Ω coefficients; it does not assert Masani's continuous-semigroup hypotheses. Masani cites P. R. Halmos, *Shifts on Hilbert spaces*, J. Reine Angew. Math. 208 (1961), 102–112, [DOI](https://doi.org/10.1515/crll.1961.208.102); bibliographic record checked, full Halmos text not used as evidence.

## Implementation and build evidence

Five candidate files, in replay order: `FiniteShiftDefect`, `OmegaRealCarrier`, `OmegaPairHilbert`, `OmegaPairDefect`, and `DefectChecks`. The three Ω modules bind the actual carrier, maps, and ranked defect respectively. Reproduce from the pinned Mathlib bridge using a clean output directory, `LEAN_PATH=<dir>`, and `lake env lean --root=<dir> -o <dir>/<module>.olean <dir>/<module>.lean` in that order. No candidate is registered in the production Lake graph. See `build.log` for Lean version, exact targeted prerequisites and individual exits. The targeted Lake graph completed 2,447 jobs; original output in targets.log. The independent rational comparator in finite-check.py replayed 300 fixtures with a fixed residual component. See `axioms.log` for 58 named public declaration probes; only the approved comparison axioms occur. No full-project build or integrated host PASS is claimed.

## Result and remaining obligations

Candidate resolves CL-86 for the stated real realization, subject to independent review. No new required child was found. The proof does not identify the comparison completion with a different Hilbert space, promote the ambient isometry to a unitary, assert that the residual vanishes, or assert a physical event, selection mechanism or time variable.

## Integration and paper placement

Register only in the comparison project after independent review and qualify the intra-candidate imports there. Instances used to scalarize the native carrier are scoped to this comparison namespace. Bind the real pairing, both map identifications and exact rank to P103 and preserve the separate native and comparison statuses. Suitable for the mathematical D2 comparison, not a native paper release.
