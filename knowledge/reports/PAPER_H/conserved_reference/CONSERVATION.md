# Finite native words and the conservation of the conditional spectral energy

Proposed follow-up target CL-288 (identifier provisional until exact catalogue replay). Analytic comparison on the existing real edge carrier of [GLOBAL_TIME](../triple/GLOBAL_TIME.md). The word domain and actual projections are those of [MIX](../transport/MIX.md), [STAR](../local_global/STAR.md) and [WORD](../reactivation/WORD.md). No new Lean replay.

## 1. Two different energy notions

The norm squared of the real completed carrier is preserved by every native turn. This does not imply preservation of the subsequently constructed positive bounded spectral operator H=(-K²)^(1/2), K=S-S*, S e=sum_j w_j f_j(e), with real positive weights of GLOBAL_TIME. In particular S is an isometry, ||H||<=2, K injective and ran K dense; these are conditional on that particular weighted construction. Exact preservation of the quadratic form <x,Hx> for ALL x by a real orthogonal W implies W* H W=H by real polarization, hence [W,H]=0, even when W is not complex-linear in the derived complex structure. A claim about energy conservation for a single preparation is weaker.

## 2. A fresh-cone rigidity theorem

Let W be any finite word of actual star turns (including arbitrary repetitions, different finite widths and finitely many centers, common pinned carrier). Each factor is the product of two reflections 2D-I, 2E-I, with D the harmonic projection of one finite-width selected rooted tree, E a finite sum of child harmonic projections. From the support formula in MIX §1, a projection is zero on every unit edge outside its selected tree. This follows also from `p3dr_omitted_edge_unit` used in RootLayerDraft `omitted_fixed`, the R249 balanced block and density endpoints and the drops of G255. The double reflection is identity on the common omitted coordinates; each reflection separately acts as minus identity there.

Fix ANY edge e. Take an index j above every arity used in this finite word and such that the cone beginning with f=f_j(e) contains no projection center. This is possible because there are infinitely many j and finitely many centers; the daughter cones are disjoint. A selected tree starting above this cone cannot traverse the unadmitted j; a tree starting elsewhere is disjoint. Thus every factor fixes pointwise the closed span of f and all its descendants. In particular W f=f and W S²f=S²f. The choice of j may depend on e and W, and the bound is NOT uniform in the word lengths or arities.

The isometry and unique predecessor give S*f=w_j e and S*S f=f. Expanding K² gives the exact identity

    K² f=S² f - f - w_j K e.

Therefore

    (W K²-K² W) f = -w_j (W-I) K e.

Since H²=-K², also

    ||[W,H²] f||=w_j ||(W-I)Ke||.

Every w_j>0. If [W,H]=0, the right side is zero for every e. Edge sums are dense, and ran K is dense, so W=I. Conversely I is conservative. This does not exclude a nontrivial word representing the identity, invariance of special states, conservation of the norm, or other generators. No complex-linearity of W was assumed.

A quantitative witness is ||[W,H]|| >= w_j ||(W-I)Ke||/4, using [W,H²]=[W,H]H+H[W,H]. A nonidentity word necessarily gives a positive witness for some e. Since w_j tends to zero, this does not yield a uniform lower bound for refining words. Strong limits may commute with H although no nonidentity finite word does; [REALIZATION](REALIZATION.md) gives such a conditional construction and distinguishes strong from operator-norm approximation.

## 3. Across-gap regeneration with fixed H

In the derived flat spectral representation of [SPECTRAL_CLOCK](../active_reference/SPECTRAL_CLOCK.md), any complex-linear unitary that commutes with H commutes with its spectral projections (the analogous real spectral projection statement does not need complex-linearity). Therefore if x is supported wholly in (0,1), no such writer can move any norm into (1,2). The L_1 gap read is identically zero on every such output. This is a support obstruction; C_1=0 due merely to cancellation between occupied energies is different. No prohibition on manipulation within the degenerate H fibers follows.

Under the spectral-weighted comparison H_Lambda of [STABILIZE](../monotone_reference/STABILIZE.md), Lambda=H-L*L is conserved but H is not. For a normalized lower-band packet (f,0), the upper-band probability p(t) in the mathematical fold equals the old energy increase: <H>_t-<H>_0=p(t), since H=Lambda+L*L. By Cauchy-Schwarz, |C_1(t)|²<=p(t)(1-p(t)); to obtain magnitude c requires p(t)>=(1-sqrt(1-4c²))/2. This bound depends on the fixed-folded-energy law, not on all ways of changing H. In H_Lambda the limiting drift is

    p(infty)=1/2 integral_0^1 ||f(E)||² E²/[E²+(1-E)²] dE >0.

Thus the earlier asymptotic regeneration really involves old spectral energy transfer. For f supported in [1/4,3/4], p(infty)>=1/20. For the normalized flat lower packet p(infty)=1/4 by E↔1-E symmetry. General energy-preserving comparison must use a different kind of coherence; see [MULTIPLICITY](MULTIPLICITY.md).
