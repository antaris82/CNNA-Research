import Phase3_0196.GenesisDRPPolynomialBudget

/-!
# CL-73 — quantitative five-probe bound (P91)

For the quadratic energy ray `x(s) = c + s l + s² q` of `Phase3_0196.GenesisDRPPolynomialBudget`
and an affine comparator ray `c' + s l'`, five energy probes at `0, ±1, ±t` control the curvature
energy: if every probe differs from the comparator by at most `ε` in the relevant direction and
`0 ≤ 1 - t²`, then `t² (1 - t²) E(q) ≤ 2ε`.  The exact rigidity theorem
`ff_rp_five_probe_rigidity` is the case `ε = 0` with `t² ≠ 0, 1`.  Only one side of each probe
difference is used.  The parameter `t` is any element of the native real field; `t = 1/2`
(coefficient `3/16`, i.e. `E(q) ≤ 32ε/3`) and `t² = 1/2` (coefficient `1/4`, i.e. `E(q) ≤ 8ε`)
are instances.
-/

open CSR CRing TField TOField TreeR LocalStar.PolyId

namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy

private def j0 : TreeN := TreeN.zero
private def j1 : TreeN := TreeN.succ j0
private def j2 : TreeN := TreeN.succ j1
private def j3 : TreeN := TreeN.succ j2
private def j4 : TreeN := TreeN.succ j3
private def j5 : TreeN := TreeN.succ j4
private def j6 : TreeN := TreeN.succ j5
private def j7 : TreeN := TreeN.succ j6
private def j8 : TreeN := TreeN.succ j7
private def j9 : TreeN := TreeN.succ j8

private def cl73Evt : PE := (PE.var j4 + PE.var j8 * (PE.var j6 + -(PE.var j4))) + PE.var j9
private def cl73Evt' : PE := PE.var j5 + PE.var j8 * (PE.var j7 + -(PE.var j5))
private def cl73Em : PE := (cl73Evt + cl73Evt) + -(PE.var j0)
private def cl73Fm : PE := (cl73Evt' + cl73Evt') + -(PE.var j2)
private def cl73E1m : PE := (PE.var j6 + PE.var j6) + -(PE.var j1)
private def cl73F1m : PE := (PE.var j7 + PE.var j7) + -(PE.var j3)
private def cl73Rhs : PE :=
  ((PE.var j2 + -(PE.var j0)) + (cl73Fm + -cl73Em)) +
    (((PE.one + -(PE.var j8)) * (PE.var j4 + -(PE.var j5))) +
      ((PE.one + -(PE.var j8)) * (PE.var j4 + -(PE.var j5)))) +
    PE.var j8 * ((PE.var j1 + -(PE.var j3)) + (cl73E1m + -cl73F1m))

private theorem cl73_solve_add {K : Type} [CRing K] {a b s : K} (h : a + b = s) :
    b = s + -a := by
  rw [← h]
  exact polyCheck_sound (ρ := lookup [a,b])
    (show polyCheck (PE.var j1) ((PE.var j0 + PE.var j1) + -(PE.var j0)) = true from by
      decide +kernel)

private theorem cl73_solve_sub {K : Type} [CRing K] {x y k : K} (h : x + -y = k) :
    x = y + k := by
  rw [← h]
  exact polyCheck_sound (ρ := lookup [x,y])
    (show polyCheck (PE.var j0) (PE.var j1 + (PE.var j0 + -(PE.var j1))) = true from by
      decide +kernel)

/-- The exact linear identity behind the five-probe estimate: twice the negated curvature term is
the signed combination of the five probe differences.  Pure commutative-ring algebra. -/
private theorem cl73_probe_identity {K : Type} [CRing K]
    (et em e1 e1m ft fm f1 f1m ec ec' evt ev1 evt' ev1' t2 k : K)
    (r1 : et + em = evt + evt) (r2 : e1 + e1m = ev1 + ev1)
    (r3 : ft + fm = evt' + evt') (r4 : f1 + f1m = ev1' + ev1')
    (c1 : evt + -(ec + t2 * (ev1 + -ec)) = k)
    (c2 : evt' + -(ec' + t2 * (ev1' + -ec')) = 𝟘) :
    -k + -k =
      ((ft + -et) + (fm + -em)) +
        (((𝟙 + -t2) * (ec + -ec')) + ((𝟙 + -t2) * (ec + -ec'))) +
          t2 * ((e1 + -f1) + (e1m + -f1m)) := by
  have hem := cl73_solve_add r1
  have he1m := cl73_solve_add r2
  have hfm := cl73_solve_add r3
  have hf1m := cl73_solve_add r4
  have hevt := cl73_solve_sub c1
  have hevt' : evt' = ec' + t2 * (ev1' + -ec') := by
    have h := cl73_solve_sub c2
    rw [h, add_zero]
  subst hem he1m hfm hf1m
  subst hevt hevt'
  exact polyCheck_sound (ρ := lookup [et,e1,ft,f1,ec,ec',ev1,ev1',t2,k])
    (show polyCheck (-(PE.var j9) + -(PE.var j9)) cl73Rhs = true from by decide +kernel)

private theorem cl73_neg_curv {K : Type} [CRing K] (t2 x : K) :
    -((t2 * (t2 + -𝟙)) * x) = (t2 * (𝟙 + -t2)) * x :=
  polyCheck_sound (ρ := lookup [t2,x])
    (show polyCheck (-((PE.var j0 * (PE.var j0 + -PE.one)) * PE.var j1))
      ((PE.var j0 * (PE.one + -(PE.var j0))) * PE.var j1) = true from by decide +kernel)

private theorem cl73_budget {K : Type} [CRing K] (t2 e : K) :
    (e + e) + (((𝟙 + -t2) * e) + ((𝟙 + -t2) * e)) + t2 * (e + e) = (e + e) + (e + e) :=
  polyCheck_sound (ρ := lookup [t2,e])
    (show polyCheck
      ((PE.var j1 + PE.var j1) + (((PE.one + -(PE.var j0)) * PE.var j1) +
        ((PE.one + -(PE.var j0)) * PE.var j1)) + PE.var j0 * (PE.var j1 + PE.var j1))
      ((PE.var j1 + PE.var j1) + (PE.var j1 + PE.var j1)) = true from by decide +kernel)

private theorem cl73_half_le {x y : F} (h : x + x ≤ y + y) : x ≤ y := by
  apply TreeR.le_of_not_lt
  intro hyx
  have h1 : y + y < x + x :=
    TreeR.lt_of_lt_of_le (TreeR.add_lt_add_right y hyx) (TreeR.add_le_add_left x (TreeR.le_of_lt hyx))
  exact TreeR.lt_irrefl _ (TreeR.lt_of_lt_of_le h1 h)

/-- **Quantitative five-probe bound (CL-73).**  Five energy probes of the quadratic ray at
`0, ±1, ±t`, each within `ε` of an affine comparator ray in the stated direction, bound the
curvature energy: `t² (1 - t²) E(q) ≤ 2ε` whenever `0 ≤ 1 - t²`. -/
theorem ff_rp_five_probe_quantitative (p : N) (c l q c' l' : H p) (t ε : F)
    (ht : (𝟘 : F) ≤ 𝟙 + -(t*t))
    (h0 : E p c + -E p c' ≤ ε)
    (h1p : E p (ffResponseQuadraticRay p c l q 𝟙) +
      -E p (ffResponseQuadraticRay p c' l' (Z p) 𝟙) ≤ ε)
    (h1m : E p (ffResponseQuadraticRay p c l q (-𝟙)) +
      -E p (ffResponseQuadraticRay p c' l' (Z p) (-𝟙)) ≤ ε)
    (htp : E p (ffResponseQuadraticRay p c' l' (Z p) t) +
      -E p (ffResponseQuadraticRay p c l q t) ≤ ε)
    (htm : E p (ffResponseQuadraticRay p c' l' (Z p) (-t)) +
      -E p (ffResponseQuadraticRay p c l q (-t)) ≤ ε) :
    ((t*t) * (𝟙 + -(t*t))) * E p q ≤ ε + ε := by
  have hid := cl73_probe_identity
    (E p (ffResponseQuadraticRay p c l q t)) (E p (ffResponseQuadraticRay p c l q (-t)))
    (E p (ffResponseQuadraticRay p c l q 𝟙)) (E p (ffResponseQuadraticRay p c l q (-𝟙)))
    (E p (ffResponseQuadraticRay p c' l' (Z p) t)) (E p (ffResponseQuadraticRay p c' l' (Z p) (-t)))
    (E p (ffResponseQuadraticRay p c' l' (Z p) 𝟙)) (E p (ffResponseQuadraticRay p c' l' (Z p) (-𝟙)))
    (E p c) (E p c')
    (ffResponseRayEven p c l q t) (ffResponseRayEven p c l q 𝟙)
    (ffResponseRayEven p c' l' (Z p) t) (ffResponseRayEven p c' l' (Z p) 𝟙)
    (t*t) (((t*t) * (t*t + -𝟙)) * E p q)
    (ff_rp_ray_even_reads p c l q t) (ff_rp_ray_even_reads p c l q 𝟙)
    (ff_rp_ray_even_reads p c' l' (Z p) t) (ff_rp_ray_even_reads p c' l' (Z p) 𝟙)
    (ff_rp_ray_even_curvature p c l q t) (ff_rp_affine_even_curvature_zero p c' l' t)
  rw [cl73_neg_curv] at hid
  have ht2 : (𝟘 : F) ≤ t*t := omegaReal_square_nonneg t
  have hsum :=
    TreeR.add_le_add (TreeR.add_le_add (TreeR.add_le_add htp htm)
      (TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left ht h0)
        (TreeR.mul_le_mul_of_nonneg_left ht h0)))
      (TreeR.mul_le_mul_of_nonneg_left ht2 (TreeR.add_le_add h1p h1m))
  rw [← hid, cl73_budget] at hsum
  exact cl73_half_le hsum

/-- Symmetric form: all five probe differences bounded by `ε` in absolute value. -/
theorem ff_rp_five_probe_quantitative_symm (p : N) (c l q c' l' : H p) (t ε : F)
    (ht : (𝟘 : F) ≤ 𝟙 + -(t*t))
    (h0 : E p c + -E p c' ≤ ε ∧ E p c' + -E p c ≤ ε)
    (h1p : E p (ffResponseQuadraticRay p c l q 𝟙) + -E p (ffResponseQuadraticRay p c' l' (Z p) 𝟙) ≤ ε ∧
      E p (ffResponseQuadraticRay p c' l' (Z p) 𝟙) + -E p (ffResponseQuadraticRay p c l q 𝟙) ≤ ε)
    (h1m : E p (ffResponseQuadraticRay p c l q (-𝟙)) + -E p (ffResponseQuadraticRay p c' l' (Z p) (-𝟙)) ≤ ε ∧
      E p (ffResponseQuadraticRay p c' l' (Z p) (-𝟙)) + -E p (ffResponseQuadraticRay p c l q (-𝟙)) ≤ ε)
    (htp : E p (ffResponseQuadraticRay p c l q t) + -E p (ffResponseQuadraticRay p c' l' (Z p) t) ≤ ε ∧
      E p (ffResponseQuadraticRay p c' l' (Z p) t) + -E p (ffResponseQuadraticRay p c l q t) ≤ ε)
    (htm : E p (ffResponseQuadraticRay p c l q (-t)) + -E p (ffResponseQuadraticRay p c' l' (Z p) (-t)) ≤ ε ∧
      E p (ffResponseQuadraticRay p c' l' (Z p) (-t)) + -E p (ffResponseQuadraticRay p c l q (-t)) ≤ ε) :
    ((t*t) * (𝟙 + -(t*t))) * E p q ≤ ε + ε :=
  ff_rp_five_probe_quantitative p c l q c' l' t ε ht h0.1 h1p.1 h1m.1 htp.2 htm.2

/-- The rational probe `t = 1/2`: coefficient `(1/4)(3/4) = 3/16`, so `3 E(q) ≤ 32 ε`
in the form `(3/16) E(q) ≤ 2ε`. -/
theorem ff_rp_five_probe_half (p : N) (c l q c' l' : H p) (ε : F)
    (h0 : E p c + -E p c' ≤ ε)
    (h1p : E p (ffResponseQuadraticRay p c l q 𝟙) +
      -E p (ffResponseQuadraticRay p c' l' (Z p) 𝟙) ≤ ε)
    (h1m : E p (ffResponseQuadraticRay p c l q (-𝟙)) +
      -E p (ffResponseQuadraticRay p c' l' (Z p) (-𝟙)) ≤ ε)
    (htp : E p (ffResponseQuadraticRay p c' l' (Z p) (TreeR.ofQ (eps (K := QStar) TreeN.one))) +
      -E p (ffResponseQuadraticRay p c l q (TreeR.ofQ (eps (K := QStar) TreeN.one))) ≤ ε)
    (htm : E p (ffResponseQuadraticRay p c' l' (Z p) (-(TreeR.ofQ (eps (K := QStar) TreeN.one)))) +
      -E p (ffResponseQuadraticRay p c l q (-(TreeR.ofQ (eps (K := QStar) TreeN.one)))) ≤ ε) :
    TreeR.ofQ (eps (K := QStar) TreeN.one * eps (K := QStar) TreeN.one *
        (𝟙 + -(eps (K := QStar) TreeN.one * eps (K := QStar) TreeN.one))) * E p q ≤ ε + ε := by
  have hq : (𝟘 : QStar) ≤ 𝟙 + -(eps (K := QStar) TreeN.one * eps (K := QStar) TreeN.one) := by
    decide +kernel
  have ht := TreeR.ofQ_le_ofQ hq
  simp only [TreeR.ofQ_zero, TreeR.ofQ_add, TreeR.ofQ_one, TreeR.ofQ_neg, TreeR.ofQ_mul] at ht
  have h := ff_rp_five_probe_quantitative p c l q c' l' _ ε ht h0 h1p h1m htp htm
  simp only [TreeR.ofQ_add, TreeR.ofQ_one, TreeR.ofQ_neg, TreeR.ofQ_mul]
  exact h

/-- The coefficient of the rational probe `t = 1/2` is `3/16`: `16 · (1/4)(3/4) = 3`. -/
theorem ff_rp_five_probe_half_coeff :
    (((𝟙+𝟙)*(𝟙+𝟙))*((𝟙+𝟙)*(𝟙+𝟙)) : QStar) *
      (eps (K := QStar) TreeN.one * eps (K := QStar) TreeN.one *
        (𝟙 + -(eps (K := QStar) TreeN.one * eps (K := QStar) TreeN.one))) = 𝟙+𝟙+𝟙 :=
  @of_decide_eq_true _ (LocalStar.decEqK _ _) rfl

end LocalStar.Rootless
