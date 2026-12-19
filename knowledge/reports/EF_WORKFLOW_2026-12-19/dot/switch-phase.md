# A single primitive switches energy between the contrast and collective Ω planes

Native addendum to the fixed phase readout candidates. Isolated draft; not registered, reserved, pushed or independently reviewed. Replay baseline be7209f7ee5cca0c9d8a560cf5bade447dc237e8, tree 26c69ff45a9d6537f4a20778650c673cc52ad3b8. No changes to the earlier bundle.

## Exact native result

For two distinct marked siblings i,j, use the actual base cut Q and sibling cuts A,B in CL-95/107. Put v=e_i−e_j, w=e_i+e_j, λ=1/P², μ=(P−2)/P³. In the actual energy carrier let s=(A+B)v, d=(A−B)v and t=(A+B)w.

- ff_switch_one_cut_cross proves QAv=λe_i, QBv=−λe_j, QAw=μe_i and QBw=μe_j, with ff_switch_native_lambdas proving the exact native scalars above.
- ff_switch_visible_contrast_leakage proves d orthogonal to v and s, E(d)=λE(v), and R_A v=(s−v)+d under the repository reflection convention 2A−I. Thus d is the orthogonal component outside the contrast plane span(v,s), and a nonzero visible contrast transfers the fraction 1/P² in one step. The total energy is preserved by the existing reflection isometry.
- ff_switch_exact_collective_transfer proves μ R_A s=λt. For P>2 this identifies R_A s in the collective plane span(w,t). Since R_A s=d and s lies in the contrast plane, a prepared contrast-plane state transfers wholly to the collective plane in a single primitive step. P=2 is degenerate on the collective side and is not included in that interpretation. The native identity needs no division by μ.

Distinct projected lines are orthogonal; the equal-norm/Gram identities and reflection preserve energy. This is coherent transfer, not noise or dissipation. Complete-word autonomy of each plane from CL-107 and the earlier fixed-read bundle is not contradicted: a single reflection is a different dynamical word.

## Analytic supplements (not new Lean theorems)

For x=s−λv and a contrast state a v+b x, the outgoing energy outside the contrast plane is λ(a+(1−λ)b)²E(v). The retained energy is exactly (1−λ)(a−λb)²E(v), so the fully transferred state occurs at a=λb. The bounded exact arithmetic check in exact_controls.py is a comparison, not kernel evidence.

For P>2 the linear span of e_i,e_j,Av,Bv is invariant under the base and the two marked sibling projections, thus also their reflections and arbitrary words in that alphabet. It is the smallest such linear span containing v: subtract/reflection exposes each projected line, and the base pulls each projected line back to its corresponding visible vector. Conversely the child projections take each visible basis vector into its own projected line by the same Q-zero/energy argument used in SwitchPhaseDraft. The two planes are orthogonal and nondegenerate. A third distinct marked child for P≥4 can already break this closure; its base-projected response on w has a nonzero e_k component, independent from e_i,e_j. These are analytical extensions, not formal claims in the attached draft. No single geometric region, particle or click law is inferred.
