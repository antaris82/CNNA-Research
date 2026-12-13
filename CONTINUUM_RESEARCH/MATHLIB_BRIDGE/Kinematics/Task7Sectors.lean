import Kinematics.CompatibilityImports
import Kinematics.Task6MatrixUnits

/-!
# Task 7, Part C : how much of the matrix-unit table is *derivable*?

Task 6 assumed the complete normalized matrix-unit table (`MatrixUnits.Data`).  Here the
hypotheses are weakened as far as they can be, and each relation is classified as

* **automatic** (proved below from complementarity, support and the star), or
* **genuinely extra** (a counterexample in `Kinematics/Task7Counterexamples.lean`).

Summary of this file.

* `C1`  `p² = p`, `p† = p`, `p + q = 1`, `q ≠ 0` already force `q² = q`, `q† = q`,
  `pq = qp = 0`.  Orthogonality is *not* an extra assumption.
* `C2`  from `p e = e = e q` and `p + q = 1` one gets `q e = 0`, `e p = 0`, and all four
  support relations for `f = e†` come from the star; they are *not* extra assumptions.
* `C3`  `e e†` always lies in the corner `pBp` and is self-adjoint.  If the corners are
  one-dimensional then `e e† = α p` and `e† e = β q` with `α = β` real (**proved**), but
  `α ≠ 0` and `α > 0` are **not** derivable (counterexamples).  Given `α > 0` the canonical
  normalization `ẽ = α^{-1/2} e` produces the full normalized table.
* `C4`  one-dimensional corners `pBp = ℂp`, `qBq = ℂq`, `pBq = ℂe`, `qBp = ℂe†` *plus*
  nondegeneracy `e e† ≠ 0` and positivity of the resulting scalar give
  `MatrixUnits.Data B`, hence `B ≅ M₂(ℂ)` when the corners generate `B`.
-/

noncomputable section

namespace Task7
namespace Sectors

variable {B : Type*} [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]

/-! ## C1 : minimal sector data -/

omit [Algebra ℂ B] [StarRing B] [StarModule ℂ B] in
/-- **C1.**  Complementarity plus idempotence of `p` forces idempotence of `q`. -/
theorem q_idem_of_complementary {p q : B} (hp : p * p = p) (hsum : p + q = 1) :
    q * q = q := by
  have hq : q = 1 - p := by rw [← hsum]; abel
  rw [hq]
  have hexp : (1 - p) * (1 - p) = 1 - p - p + p * p := by noncomm_ring
  rw [hexp, hp]
  abel

omit [Algebra ℂ B] [StarModule ℂ B] in
/-- **C1.**  Complementarity plus self-adjointness of `p` forces self-adjointness of `q`. -/
theorem star_q_of_complementary {p q : B} (hstar : star p = p) (hsum : p + q = 1) :
    star q = q := by
  have hq : q = 1 - p := by rw [← hsum]; abel
  rw [hq, star_sub, star_one, hstar]

omit [Algebra ℂ B] [StarRing B] [StarModule ℂ B] in
/-- **C1.**  Orthogonality of the sectors is automatic: it never has to be assumed. -/
theorem orthogonal_of_complementary {p q : B} (hp : p * p = p) (hsum : p + q = 1) :
    p * q = 0 ∧ q * p = 0 := by
  have hq : q = 1 - p := by rw [← hsum]; abel
  constructor
  · rw [hq, mul_sub, mul_one, hp, sub_self]
  · rw [hq, sub_mul, one_mul, hp, sub_self]

/-! ## C2 : minimal cross-sector support -/

omit [Algebra ℂ B] [StarRing B] [StarModule ℂ B] in
/-- **C2.**  The two remaining support relations for `e` follow from `p e = e = e q`. -/
theorem cross_support {p q e : B} (hsum : p + q = 1) (hpe : p * e = e) (heq : e * q = e) :
    q * e = 0 ∧ e * p = 0 := by
  have hq : q = 1 - p := by rw [← hsum]; abel
  have hp : p = 1 - q := by rw [← hsum]; abel
  constructor
  · rw [hq, sub_mul, one_mul, hpe, sub_self]
  · rw [hp, mul_sub, mul_one, heq, sub_self]

omit [Algebra ℂ B] [StarModule ℂ B] in /-- **C2.**  All four support relations for `f = e†` follow from the star structure; none of
them is an independent assumption. -/
theorem cross_support_star {p q e : B} (hsp : star p = p) (hsq : star q = q)
    (hsum : p + q = 1) (hpe : p * e = e) (heq : e * q = e) :
    star e * p = star e ∧ q * star e = star e ∧ p * star e = 0 ∧ star e * q = 0 := by
  obtain ⟨hqe, hep⟩ := cross_support hsum hpe heq
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := congrArg star hpe
    rwa [star_mul, hsp] at this
  · have := congrArg star heq
    rwa [star_mul, hsq] at this
  · have := congrArg star hep
    rwa [star_mul, hsp, star_zero] at this
  · have := congrArg star hqe
    rwa [star_mul, hsq, star_zero] at this

/-! ## C3 : the products `e e†` and `e† e` -/

omit [Algebra ℂ B] [StarModule ℂ B] in /-- `e e†` lies in the corner `pBp`. -/
theorem ee_star_mem_corner {p q e : B} (hsp : star p = p) (hsq : star q = q)
    (hsum : p + q = 1) (hpe : p * e = e) (heq : e * q = e) :
    p * (e * star e) * p = e * star e := by
  obtain ⟨hfp, -, -, -⟩ := cross_support_star hsp hsq hsum hpe heq
  calc p * (e * star e) * p = (p * e) * (star e * p) := by noncomm_ring
    _ = e * star e := by rw [hpe, hfp]

omit [Algebra ℂ B] [StarModule ℂ B] in /-- `e† e` lies in the corner `qBq`. -/
theorem star_ee_mem_corner {p q e : B} (hsp : star p = p) (hsq : star q = q)
    (hsum : p + q = 1) (hpe : p * e = e) (heq : e * q = e) :
    q * (star e * e) * q = star e * e := by
  obtain ⟨-, hqf, -, -⟩ := cross_support_star hsp hsq hsum hpe heq
  calc q * (star e * e) * q = (q * star e) * (e * q) := by noncomm_ring
    _ = star e * e := by rw [hqf, heq]

omit [Algebra ℂ B] [StarModule ℂ B] in
/-- `e e†` is self-adjoint. -/
theorem ee_star_selfAdjoint (e : B) : star (e * star e) = e * star e := by
  rw [star_mul, star_star]

omit [StarModule ℂ B] in /-- **C3 (1).**  If the corner `pBp` is one-dimensional then `e e† = α p` for a scalar `α`,
and likewise `e† e = β q`. -/
theorem exists_alpha_of_corner {p q e : B} (hsp : star p = p) (hsq : star q = q)
    (hsum : p + q = 1) (hpe : p * e = e) (heq : e * q = e)
    (hcorner : ∀ x : B, ∃ c : ℂ, p * x * p = c • p) :
    ∃ a : ℂ, e * star e = a • p := by
  obtain ⟨c, hc⟩ := hcorner (e * star e)
  exact ⟨c, by rw [← ee_star_mem_corner hsp hsq hsum hpe heq, hc]⟩

omit [StarModule ℂ B] in
/-- **C3 (2).**  `α = β` follows from associativity and the support relations alone. -/
theorem alpha_eq_beta {p q e : B} {a b : ℂ} (he : e ≠ 0)
    (hpe : p * e = e) (heq : e * q = e)
    (h₁ : e * star e = a • p) (h₂ : star e * e = b • q) : a = b := by
  have hL : (e * star e) * e = a • e := by
    rw [h₁, smul_mul_assoc, hpe]
  have hR : e * (star e * e) = b • e := by
    rw [h₂, mul_smul_comm, heq]
  have : a • e = b • e := by rw [← hL, ← hR, mul_assoc]
  have hz : (a - b) • e = 0 := by
    rw [sub_smul, this, sub_self]
  have := MatrixUnits.eq_zero_of_smul_eq_zero hz he
  linear_combination this

/-- **C3.**  The scalar `α` is real.  (Only the star and `p ≠ 0` are used.) -/
theorem alpha_isReal {p e : B} {a : ℂ} (hp0 : p ≠ 0) (hsp : star p = p)
    (h₁ : e * star e = a • p) : (starRingEnd ℂ) a = a := by
  have h := ee_star_selfAdjoint e
  rw [h₁, star_smul, hsp] at h
  have hz : ((starRingEnd ℂ) a - a) • p = 0 := by
    rw [sub_smul]
    simpa [RCLike.star_def] using sub_eq_zero.2 h
  have := MatrixUnits.eq_zero_of_smul_eq_zero hz hp0
  linear_combination this

/-- **C3 (3).**  Canonical normalization.  If `e e† = α p` and `e† e = α q` with `α > 0`
real, then `ẽ = α^{-1/2} e` satisfies the normalized relations `ẽ ẽ† = p`, `ẽ† ẽ = q`. -/
theorem normalize_cross {p q e : B} {al : ℝ} (hal : 0 < al)
    (h₁ : e * star e = ((al : ℂ)) • p) (h₂ : star e * e = ((al : ℂ)) • q) :
    ((((Real.sqrt al)⁻¹ : ℝ) : ℂ) • e) * star ((((Real.sqrt al)⁻¹ : ℝ) : ℂ) • e) = p ∧
      star ((((Real.sqrt al)⁻¹ : ℝ) : ℂ) • e) * ((((Real.sqrt al)⁻¹ : ℝ) : ℂ) • e) = q := by
  set c : ℂ := (((Real.sqrt al)⁻¹ : ℝ) : ℂ) with hc
  have hsq : Real.sqrt al ^ 2 = al := Real.sq_sqrt hal.le
  have hspos : 0 < Real.sqrt al := Real.sqrt_pos.2 hal
  have hcr : star c = c := by rw [hc]; simp
  have hcc : c * c * (al : ℂ) = 1 := by
    have hr : ((Real.sqrt al)⁻¹ : ℝ) * ((Real.sqrt al)⁻¹ : ℝ) * al = 1 := by
      field_simp
      nlinarith [hsq, hspos]
    rw [hc]
    exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) hr
  have hstar : star (c • e) = c • star e := by rw [star_smul, hcr]
  constructor
  · rw [hstar, smul_mul_smul_comm, h₁, smul_smul, hcc, one_smul]
  · rw [hstar, smul_mul_smul_comm, h₂, smul_smul, hcc, one_smul]

/-! ## C4 : reconstruction from one-dimensional corners -/

/-- **C4.**  The weakened hypotheses — self-adjoint idempotent `p`, complementary `q`,
a cross element `e` with `p e = e = e q`, and the *normalized* products — assemble into the
Task-6 matrix-unit data.  Orthogonality, the support relations for `f = e†` and the
idempotence and self-adjointness of `q` are all supplied by the theorems above, so they are
no longer assumptions. -/
def dataOfNormalized {p q e : B} (hsp : star p = p) (hsum : p + q = 1)
    (hp : p * p = p) (hp0 : p ≠ 0) (hq0 : q ≠ 0)
    (hpe : p * e = e) (heq : e * q = e)
    (h₁ : e * star e = p) (h₂ : star e * e = q) :
    MatrixUnits.Data B where
  p := p
  q := q
  e := e
  star_p := hsp
  star_q := star_q_of_complementary hsp hsum
  p_idem := hp
  q_idem := q_idem_of_complementary hp hsum
  p_mul_q := (orthogonal_of_complementary hp hsum).1
  q_mul_p := (orthogonal_of_complementary hp hsum).2
  p_add_q := hsum
  p_ne_zero := hp0
  q_ne_zero := hq0
  p_mul_e := hpe
  e_mul_q := heq
  q_mul_e := (cross_support hsum hpe heq).1
  e_mul_p := (cross_support hsum hpe heq).2
  e_mul_f := h₁
  f_mul_e := h₂

/-- **C4 (corner form).**  One-dimensional corners `pBp = ℂp` and `qBq = ℂq`, together with
*positivity* of the resulting scalar `α` (which is **not** derivable — see
`Task7Counterexamples`), yield the full normalized matrix-unit data after the canonical
rescaling `ẽ = α^{-1/2} e`. -/
theorem matrixUnits_of_corners {p q e : B} (hsp : star p = p) (hsum : p + q = 1)
    (hp : p * p = p) (hp0 : p ≠ 0) (hq0 : q ≠ 0)
    (hpe : p * e = e) (heq : e * q = e) (he0 : e ≠ 0)
    (hcornerQ : ∀ x : B, ∃ c : ℂ, q * x * q = c • q)
    {al : ℝ} (hal : 0 < al) (h₁ : e * star e = ((al : ℂ)) • p) :
    ∃ d : MatrixUnits.Data B, d.p = p ∧ d.q = q ∧
      d.e = ((((Real.sqrt al)⁻¹ : ℝ) : ℂ) • e) := by
  have hsq : star q = q := star_q_of_complementary hsp hsum
  obtain ⟨b, hb⟩ := hcornerQ (star e * e)
  have h₂ : star e * e = b • q := by
    rw [← star_ee_mem_corner hsp hsq hsum hpe heq, hb]
  have hab : ((al : ℂ)) = b := alpha_eq_beta he0 hpe heq h₁ h₂
  rw [← hab] at h₂
  obtain ⟨hn₁, hn₂⟩ := normalize_cross hal h₁ h₂
  set c : ℂ := (((Real.sqrt al)⁻¹ : ℝ) : ℂ) with hc
  refine ⟨dataOfNormalized hsp hsum hp hp0 hq0 ?_ ?_ hn₁ hn₂, rfl, rfl, rfl⟩
  · rw [mul_smul_comm, hpe]
  · rw [smul_mul_assoc, heq]

/-- **C4 (reconstruction).**  If in addition the four corners generate `B`, then
`B ≅ M₂(ℂ)` as a complex algebra.  Compare with Task 6, where the *entire* matrix-unit table
was assumed: here orthogonality, the `f`-support relations and one of the two normalizations
are theorems, while one-dimensional corners, `e ≠ 0` and `α > 0` remain hypotheses. -/
theorem algEquiv_matrix_of_corners {p q e : B} (hsp : star p = p) (hsum : p + q = 1)
    (hp : p * p = p) (hp0 : p ≠ 0) (hq0 : q ≠ 0)
    (hpe : p * e = e) (heq : e * q = e) (he0 : e ≠ 0)
    (hcornerQ : ∀ x : B, ∃ c : ℂ, q * x * q = c • q)
    {al : ℝ} (hal : 0 < al) (h₁ : e * star e = ((al : ℂ)) • p)
    (hgen : ∀ d : MatrixUnits.Data B, d.p = p → d.q = q →
      Algebra.adjoin ℂ ({d.p, d.e, d.f, d.q} : Set B) = ⊤) :
    Nonempty (B ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨d, hdp, hdq, -⟩ :=
    matrixUnits_of_corners hsp hsum hp hp0 hq0 hpe heq he0 hcornerQ hal h₁
  exact ⟨(d.algEquivOfGenerates (hgen d hdp hdq)).symm⟩

end Sectors
end Task7
