# CL-93 — independent algebra handoff to reserved author Dot

2026-12-14. Existing CL-93, Dot reservation 5f645412c86b41028a9129cc0377ecfb. Source revision 71811e0726bbc18670d2637d22adfc81f8fb690b. The mathematical checks below began before the reservation. No competing claim, new production module, candidate_ready event, or new task. Adopt only the useful parts of this handoff in the active author claim.

## Correction for ff_ew_sibling_cross_coefficient

The positive calculation already exists in private theorem ff_mc_sibling_gain in Phase3_0202.FoilMultiChannelSpectrum. Reuse its exact proof; do not apply negation congruence to the goal prematurely. Suggested replacement proof (uncompiled):

```lean
theorem ff_ew_sibling_cross_coefficient (k : TreeN) :
    L k * (-inv (r249M k)) = ffEWSiblingCrossQ k := by
  have hp : L k * inv (r249M k) =
      (inv (r249P k)*inv (r249P k))*inv (r249P k) := by
    rw [ff_foil_adjacent_native_lambda]
    calc
      _ = (inv (r249P k)*inv (r249P k)) *
          (inv (r249P k)*(inv (r249M k)*r249M k)) := by
        let a := PE.var o
        let b := PE.var TreeN.one
        let d := PE.var (TreeN.succ TreeN.one)
        have h : polyCheck (((a*a)*(b*a))*d) ((a*a)*(a*(d*b))) = true := by decide +kernel
        exact polyCheck_sound (ρ := lookup [inv (r249P k),r249M k,inv (r249M k)]) h
      _ = _ := by
        rw [inv_mul_cancel' (TField.natCast_succ_ne_zero (K := QStar) k),mul_one]
  unfold ffEWSiblingCrossQ
  rw [mul_neg,hp]
```

The previous host diagnostic was not available. This is a proposed proof correction, not a passed Lean build.

## Actual dark Gram

Use actual e_i=ffMCSibV, A_i=ffMCSibCut, Q=r249Base, K_i=[Q,A_i], d_i=K_i e_i, lambda=(P-1)/P^3, g=-1/(P-1). Distinct cuts are disjoint by p3gp_sibling_disjoint p (TreeN.succ k) (TreeN.succ k) i.idx j.idx (fun hij => h (Child.ext hij)); r249Deep singleton anchor reduces to the actual child node. Check definitional reduction at host. Hence A_i A_j=0. Existing compressed self-action and Q-fixedness give d_i=lambda e_i-A_i e_i and Qd_i=0. All mixed Gram entries vanish: <d_i,e_j>=<Qd_i,e_j>=0. Self-adjointness and disjointness give <A_i e_i,A_j e_j>=0 and <e_i,A_j e_j>=lambda g. Expanding one d_j, then d_i, gives <d_i,d_j>=-lambda^2 g, with diagonal h=lambda(1-lambda). Reuse omegaHaarCompletion_reminimize_selfAdjoint, omegaHaarCompletion_reminimize_disjoint_zero, omegaHaarCompletion_pair_difference_left/right, pair_scale_left/right, r249_eval_fixed, ff_ew_sibling_compression_self and ff_o4_visible_unit_attains. No independent physical coupling parameter.

## Full generator bracket and essential binary correction

From ff_o4_global_commutator_two_modes, K_i x=<e_i,x>d_i-<d_i,x>e_i. With b_ij=<d_i,d_j>, g_ij=<e_i,e_j>, mixed terms vanish. With composition-difference convention [K_i,K_j]=K_iK_j-K_jK_i:
[K_i,K_j]x=b_ij(<e_i,x>e_j-<e_j,x>e_i)+g_ij(<d_i,x>d_j-<d_j,x>d_i).
A compact native endpoint is its arbitrary test-vector pairing, avoiding a new vector algebra carrier. Reuse omegaHaarOperatorBracket and omegaHaarCompletion_pair_ext. Expand two applications of the rank-two pair formula, rewrite mixed zero, use commutativity of pair and a polynomial certificate:
```
(-(d*g))*s + -((b*h)*u) + -((-(c*g))*t + -((a*h)*v))
= h*(a*v + -(b*u)) + g*(c*t + -(d*s))
```
Here a,b=<e_i,x>,<e_j,x>; c,d=<d_i,x>,<d_j,x>; u,v=<y,e_i>,<y,e_j>; s,t=<y,d_i>,<y,d_j>; g=<e_i,e_j>, h=<d_i,d_j> in this certificate. Do not confuse h here with the diagonal norm h above.

On e_j, the read by e_i is -b_ij(1-g^2), nonzero for P>2. But on d_j, the read by d_i is -g(h_diag^2-b_ij^2)>0 for every P>=2, since h_diag>b_ij>0 follows from lambda*(1-g)=1/P^2<1 and g<0. At P=2, lambda=1/8, g=-1, h_diag=7/64, b_ij=1/64, visible read=0, dark read=3/256. The visible P=2 negative control is NOT global generator commutativity.

## Three distinct siblings
Visible block G=(1-g)I+gJ, dark block H=(h_diag-b)I+bJ (b=-lambda^2 g), mixed blocks zero. Collective visible eigenvalue (P-3)/(P-1), contrast P/(P-1) (multiplicity two); dark collective lambda*(1-(P-3)/P^3), dark contrast lambda*(1-1/P^2) (multiplicity two). At P=3 collective visible vector has zero norm, not a nonzero oscillator; dark collective eigenvalue 2/27 remains positive, contrast 16/243. On third visible e_l, l distinct from i,j, bracket=b*g*(e_j-e_i). These formulas follow from actual pairwise Gram identities and do not impose an update schedule or demonstrate event selection.

## Executed independent exact arithmetic
Python Fraction constructed visible/dark Gram blocks and coefficient actions K_i, checked skewness against the nonorthogonal Gram, checked every ordered distinct pair bracket matrix, visible read and strictly positive dark read, and three-mode Gram spectra for P=2..64 (r=min(P,3)). All 374 ordered pairs passed. P=2 and P=3 values above independently reproduced. Finite comparison/model checks only, not a new Lean proof or independent realization of native cuts. Analytic algebra separately derived; no new native Lean execution or endpoint axiom replay. Dot retains the sole active author claim.
