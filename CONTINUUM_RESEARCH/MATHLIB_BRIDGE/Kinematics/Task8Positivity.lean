import Kinematics.CompatibilityImports
import Kinematics.Task7Sectors
import Kinematics.Task7Counterexamples
import Kinematics.Task7ComplexStructure
import Kinematics.Task7Star
import Kinematics.Task8Cone

/-!
# Task 8, Parts G2–G3, H and I

* **H1** identifies a weak, purely algebraic positivity condition on the involution —
  *definiteness*, `x x⋆ = 0 → x = 0` — under which the cross-channel normalization
  coefficient `α` in `e e⋆ = α p` is automatically **positive**
  (`Task8.Positivity.alpha_pos_of_star_definite`).  No `C*`-algebra, no norm, no order
  structure is assumed.
* **H2** records that the condition cannot be dropped: the Task-7 counterexamples realize
  `α = 0` and `α < 0`.
* **H3** relates this to the intrinsic square cone in the concrete model.
* **G3** upgrades the Task-7 corner reconstruction theorem: the hypothesis `α > 0` may be
  replaced by definiteness of the involution.
* **G2** packages the real-form/star equivalence of Task 7 as a single `iff`.
* **I1/I2** test centrality of every complex structure produced by the sector data.
-/

noncomputable section

open Matrix Complex Herm2
open scoped ComplexOrder

namespace Task8
namespace Positivity

open Task7.Sectors

variable {B : Type*} [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]

/-- Definiteness of the involution: the weakest condition used below.  It is strictly weaker
than assuming a `C*`-norm: only the implication `x x⋆ = 0 → x = 0` is required. -/
def StarDefinite (B : Type*) [Ring B] [StarRing B] : Prop := ∀ x : B, x * star x = 0 → x = 0

omit [StarModule ℂ B] in
/-- **H1 (step 1).**  Definiteness excludes the degenerate value `α = 0`. -/
theorem alpha_ne_zero_of_star_definite (hdef : StarDefinite B) {p e : B} (he0 : e ≠ 0)
    {al : ℝ} (h₁ : e * star e = ((al : ℂ)) • p) : al ≠ 0 := by
  intro h
  apply he0
  apply hdef
  rw [h₁, h]
  simp

/-- **H1 (main).**  Under definiteness of the involution, the cross-channel coefficient of a
complementary sector pair is strictly positive.  No `C*`-structure and no ordering of the
algebra are used; only the support relations, the star, and `x x⋆ = 0 → x = 0`. -/
theorem alpha_pos_of_star_definite (hdef : StarDefinite B) {p q e : B}
    (hsp : star p = p) (hsum : p + q = 1) (hp : p * p = p)
    (hpe : p * e = e) (heq : e * q = e) (he0 : e ≠ 0)
    {al : ℝ} (h₁ : e * star e = ((al : ℂ)) • p) : 0 < al := by
  have hep : e * p = 0 := (cross_support hsum hpe heq).2
  have hpse : p * star e = 0 := by
    have hs : star (p * star e) = e * p := by rw [StarMul.star_mul, star_star, hsp]
    rw [hep] at hs
    have := congrArg star hs
    rwa [star_star, star_zero] at this
  have hpq : p * q = 0 := (orthogonal_of_complementary hp hsum).1
  have hal0 : al ≠ 0 := alpha_ne_zero_of_star_definite hdef he0 h₁
  rcases lt_trichotomy al 0 with hneg | hzero | hpos
  · exfalso
    have hinv : 0 < -1 / al := by
      rw [div_pos_iff]
      right
      exact ⟨by norm_num, hneg⟩
    set c : ℝ := Real.sqrt (-1 / al) with hcdef
    have hcpos : 0 < c := Real.sqrt_pos.2 hinv
    have hc2 : c * c = -1 / al := Real.mul_self_sqrt hinv.le
    set x : B := p + (c : ℂ) • e with hxdef
    have hstarx : star x = p + (c : ℂ) • star e := by
      rw [hxdef, star_add, hsp, star_smul]
      congr 1
      simp
    have hexp : x * star x = p * p + (c : ℂ) • (p * star e) + (c : ℂ) • (e * p)
        + ((c : ℂ) * (c : ℂ)) • (e * star e) := by
      rw [hstarx, hxdef]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
      module
    rw [hp, hpse, hep, h₁] at hexp
    simp only [smul_zero, add_zero] at hexp
    rw [smul_smul] at hexp
    have hcoef : ((c : ℂ) * (c : ℂ) * (al : ℂ)) = -1 := by
      have hr : c * c * al = -1 := by
        rw [hc2]
        field_simp
      calc ((c : ℂ) * (c : ℂ) * (al : ℂ)) = ((c * c * al : ℝ) : ℂ) := by push_cast; ring
        _ = ((-1 : ℝ) : ℂ) := by rw [hr]
        _ = -1 := by norm_num
    rw [hcoef] at hexp
    have hxx : x * star x = 0 := by
      rw [hexp]
      module
    have hxq : x * q = (c : ℂ) • e := by
      rw [hxdef, add_mul, hpq, smul_mul_assoc, heq, zero_add]
    have hx0 : x ≠ 0 := by
      intro h
      have hz : (c : ℂ) • e = 0 := by rw [← hxq, h, zero_mul]
      have hc0 : (c : ℂ) = 0 := MatrixUnits.eq_zero_of_smul_eq_zero hz he0
      have : c = 0 := by exact_mod_cast hc0
      exact absurd this (ne_of_gt hcpos)
    exact hx0 (hdef x hxx)
  · exact absurd hzero hal0
  · exact hpos

/-! ## H2 : necessity of the definiteness hypothesis -/

/-- **H2 (α = 0 is possible without definiteness).**  In the Task-7 degenerate corner algebra
all sector and corner hypotheses hold, `e ≠ 0`, and yet `e e† = 0`, i.e. `α = 0`. -/
theorem alpha_zero_counterexample :
    ∃ (e : Task7.Counterexample.Deg), e ≠ 0 ∧ e * star e = 0 :=
  ⟨Task7.Counterexample.Deg.e, Task7.Counterexample.Deg.e_ne_zero,
    Task7.Counterexample.Deg.e_mul_star_e⟩

/-- Therefore that algebra's involution is **not** definite: the hypothesis of `H1` genuinely
excludes it. -/
theorem deg_not_star_definite : ¬ StarDefinite Task7.Counterexample.Deg := by
  intro h
  exact Task7.Counterexample.Deg.e_ne_zero
    (h _ Task7.Counterexample.Deg.e_mul_star_e)

/-- **H2 (α < 0 is possible without definiteness).**  For the indefinite involution
`X⋆ = G X† G` one has `e e⋆ = -p`. -/
theorem alpha_neg_counterexample :
    Herm2.E12 * Task7.Counterexample.SignStar.starG Herm2.E12 = ((-1 : ℂ)) • Herm2.PP :=
  Task7.Counterexample.SignStar.E12_mul_starG_E12

/-- The indefinite involution is not definite either: an explicit nonzero `x` with
`x x⋆ = 0`.  (This is the exact obstruction isolated by `H1`.) -/
theorem starG_not_definite :
    ∃ X : Herm2.M2, X ≠ 0 ∧ X * Task7.Counterexample.SignStar.starG X = 0 := by
  refine ⟨!![1, 1; 0, 0], ?_, ?_⟩
  · intro h
    have := congrFun (congrFun h 0) 0
    simp at this
  · have hstar : Task7.Counterexample.SignStar.starG !![1, 1; 0, 0] = !![1, 0; -1, 0] := by
      unfold Task7.Counterexample.SignStar.starG
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Task7.Counterexample.SignStar.G, Matrix.mul_apply, Fin.sum_univ_succ,
          Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply]
    rw [hstar]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ]

/-! ## H3 : the square cone and the sign of the star -/

/-- **H3 (positive direction).**  For the standard involution of the concrete model, every
element `X X†` lies in the intrinsic square cone. -/
theorem mul_conjTranspose_mem_squareCone (X : Herm2.M2) : X * Xᴴ ∈ Task7.SquareCone := by
  rw [Task7.squareCone_eq_psd]
  exact Matrix.posSemidef_self_mul_conjTranspose X

/-- **H3 (negative direction).**  For the indefinite involution `X⋆ = G X† G` the element
`e e⋆ = -p` is Hermitian but does **not** lie in the intrinsic square cone.  So the condition
"`x x⋆ ∈ 𝒞_J` for all `x`" *detects* the wrong involution. -/
theorem starG_value_not_mem_squareCone :
    Herm2.E12 * Task7.Counterexample.SignStar.starG Herm2.E12 ∉ Task7.SquareCone := by
  rw [alpha_neg_counterexample]
  intro hmem
  have hpsd := Task7.posSemidef_of_mem_squareCone hmem
  have h00 : (0 : ℂ) ≤ (((-1 : ℂ)) • Herm2.PP) 0 0 := hpsd.diag_nonneg
  have hval : (((-1 : ℂ)) • Herm2.PP) 0 0 = -1 := by simp [Herm2.PP]
  rw [hval] at h00
  norm_num [Complex.le_def] at h00

/-! ## G3 : the corner reconstruction theorem with positivity replaced by definiteness -/

/-- **G3 (strengthened corner theorem).**  In the Task-7 reconstruction theorem the
hypothesis `α > 0` — which is *not* implied by the algebraic relations — may be replaced by
definiteness of the involution.  All remaining hypotheses are the ones isolated in Task 7:
a self-adjoint idempotent `p`, its complement `q`, a nonzero cross element `e` with
`p e = e = e q`, one-dimensional corners, and generation of `B` by the four matrix units. -/
theorem algEquiv_matrix_of_corners_of_star_definite (hdef : StarDefinite B) {p q e : B}
    (hsp : star p = p) (hsum : p + q = 1) (hp : p * p = p) (hp0 : p ≠ 0) (hq0 : q ≠ 0)
    (hpe : p * e = e) (heq : e * q = e) (he0 : e ≠ 0)
    (hcornerP : ∀ x : B, ∃ c : ℂ, p * x * p = c • p)
    (hcornerQ : ∀ x : B, ∃ c : ℂ, q * x * q = c • q)
    (hgen : ∀ d : MatrixUnits.Data B, d.p = p → d.q = q →
      Algebra.adjoin ℂ ({d.p, d.e, d.f, d.q} : Set B) = ⊤) :
    Nonempty (B ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) := by
  have hsq : star q = q := star_q_of_complementary hsp hsum
  obtain ⟨a, ha⟩ := exists_alpha_of_corner hsp hsq hsum hpe heq hcornerP
  have hareal : (starRingEnd ℂ) a = a := alpha_isReal hp0 hsp ha
  have hre : ((a.re : ℝ) : ℂ) = a := Complex.conj_eq_iff_re.1 hareal
  have h₁ : e * star e = ((a.re : ℝ) : ℂ) • p := by rw [hre]; exact ha
  have hpos : 0 < a.re := alpha_pos_of_star_definite hdef hsp hsum hp hpe heq he0 h₁
  exact algEquiv_matrix_of_corners hsp hsum hp hp0 hq0 hpe heq he0 hcornerQ hpos h₁ hgen

end Positivity

/-! ## G2 : the exact real-form / star equivalence -/

namespace StarForm

open Task7.StarRecon

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- **G2 (exact equivalence).**  For a real form `V ⊆ A` with its canonical conjugation
`σ(H + iK) = H - iK`, anti-multiplicativity of `σ` on `V`,

`σ(HK) = σ(K)σ(H)` for all `H, K ∈ V`,

holds **iff** for all `H, K ∈ V` the product splits as

`HK = S + iT`,  `KH = S - iT`  with `S, T ∈ V`,

i.e. iff the symmetric part of `HK` lies in `V` and its antisymmetric part lies in `iV`.
All hypotheses are explicit: `A` is a ring and a `ℂ`-algebra, `F` is a real form (existence
and uniqueness of the decomposition), and nothing else — no positivity, no norm, no
topology. -/
theorem sigma_antimul_iff (F : RealForm A) :
    (∀ {H K : A}, H ∈ F.V → K ∈ F.V → F.sigma (H * K) = F.sigma K * F.sigma H)
      ↔ (∀ H ∈ F.V, ∀ K ∈ F.V, ∃ S ∈ F.V, ∃ T ∈ F.V,
            H * K = S + Complex.I • T ∧ K * H = S - Complex.I • T) := by
  constructor
  · intro hanti H hH K hK
    obtain ⟨h1, h2, h3⟩ := F.pair_spec (H * K)
    refine ⟨(F.pair (H * K)).1, h1, (F.pair (H * K)).2, h2, h3, ?_⟩
    have hs : F.sigma (H * K) = K * H := by
      rw [hanti hH hK, F.sigma_fix hH, F.sigma_fix hK]
    rw [← hs]
    rfl
  · intro hclos H K hH hK
    obtain ⟨S, hS, T, hT, h1, h2⟩ := hclos H hH K hK
    rw [h1, F.sigma_spec hS hT, F.sigma_fix hH, F.sigma_fix hK, ← h2]

end StarForm

/-! ## I : complex structures produced by the sector data are never central -/

namespace ComplexObstruction

open Task7.ComplexStructure

/-- **I1.**  `I = e - e†` squares to `-1` but is not central. -/
theorem qI_not_central : ∃ X : Herm2.M2, qI * X ≠ X * qI := by
  by_contra h
  push Not at h
  exact cross_difference_not_central (fun X => h X)

/-- **I1.**  `J = i(e + e†)` squares to `-1` but is not central. -/
theorem qJ_not_central : ∃ X : Herm2.M2, qJ * X ≠ X * qJ := by
  refine ⟨Herm2.PP, ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [qJ, Herm2.PP, Herm2.E12, Herm2.E21, Matrix.mul_apply, Fin.sum_univ_succ,
    Complex.ext_iff] at h01

/-- **I1.**  `K = IJ` squares to `-1` but is not central either. -/
theorem qK_not_central : ∃ X : Herm2.M2, qK * X ≠ X * qK := by
  refine ⟨Herm2.E12, ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [qK, qI, qJ, Herm2.E12, Herm2.E21, Matrix.mul_apply, Fin.sum_univ_succ,
    Complex.ext_iff] at h01
  exact absurd h01 (by norm_num)

/-- **I2 (summary).**  Every complex structure canonically produced by the sector /
cross-channel data — `I`, `J` and their product `K` — squares to `-1` and is noncentral,
while the central square roots of `-1` are exactly `± i·1` (Task 7).  Hence no canonical
operation on the sector data (products of two of the available complex structures included)
produced a central complex structure: the complex scalar field remains an unresolved
(`NOT_DERIVED`) input. -/
theorem sector_complex_structures_noncentral :
    (qI * qI = -1 ∧ qJ * qJ = -1 ∧ qK * qK = -1) ∧
      (∃ X : Herm2.M2, qI * X ≠ X * qI) ∧ (∃ X : Herm2.M2, qJ * X ≠ X * qJ) ∧
      (∃ X : Herm2.M2, qK * X ≠ X * qK) :=
  ⟨⟨qI_sq, qJ_sq, qK_sq⟩, qI_not_central, qJ_not_central, qK_not_central⟩

end ComplexObstruction

end Task8
