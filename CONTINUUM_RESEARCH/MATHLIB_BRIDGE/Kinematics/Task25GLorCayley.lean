import Kinematics.CompatibilityImports
import Kinematics.Task25GLorTopology

/-!
# Task 25, Part 2 : the intrinsic Cayley parametrization of `G_L`

This file provides the *intrinsic* local parametrization of the frozen group `Task10.GLor`
(realized as `Task25.GLU ≤ EndSˣ`) which is used in Part 3 to build its smooth structure.

Everything is expressed through the intrinsic data only:

* the intrinsic quadratic form `N_𝒮` and its polarization `B_𝒮`;
* the intrinsic square cone `𝒞_𝒮` (time orientation);
* the intrinsic determinant condition.

The two central objects are the intrinsic Lie algebra

`𝔤 = {A : 𝒮 →L[ℝ] 𝒮 | adj A = -A}`  (`B_𝒮`-skew endomorphisms)

and the Cayley maps

`cay A = (1 - A)⁻¹ (1 + A)`,  `icay u = (u - 1)(u + 1)⁻¹`,

which are mutually inverse rational bijections between the `‖·‖ < 1` ball of `𝔤` and a
neighbourhood of `1` in `G_L`.  No exponential map, no implicit-function theorem, and above
all no standard-Minkowski comparison is used: the only input is the intrinsic adjoint.
-/

noncomputable section

open Task9

namespace Task25

/-! ## The adjoint of a unit -/

/-- The `B_𝒮`-adjoint of an invertible endomorphism, as a unit. -/
def adjU (u : EndSˣ) : EndSˣ where
  val := adj (u : EndS)
  inv := adj ((u⁻¹ : EndSˣ) : EndS)
  val_inv := by rw [← adj_mul, Units.inv_mul, adj_one]
  inv_val := by rw [← adj_mul, Units.mul_inv, adj_one]

@[simp] theorem adjU_val (u : EndSˣ) : ((adjU u : EndSˣ) : EndS) = adj (u : EndS) := rfl

theorem adj_neg (A : EndS) : adj (-A) = -adj A := by
  have h : (-A) = (-1 : ℝ) • A := by module
  rw [h, adj_smul]
  module

theorem adj_sub (A B : EndS) : adj (A - B) = adj A - adj B := by
  rw [sub_eq_add_neg, adj_add, adj_neg, ← sub_eq_add_neg]

/-! ## Norm preservation is adjoint-inverse -/

/-- Preservation of `N_𝒮` implies preservation of the polarized form `B_𝒮`. -/
theorem BS_of_NS_preserving {F : EndS} (h : ∀ x, NS (F x) = NS x) (x y : Spin) :
    BS (F x) (F y) = BS x y := by
  unfold BS
  rw [← map_add, h, h, h]

/-- **`N_𝒮`-preservation ⇔ `adj F ∘ F = id`.** -/
theorem adj_mul_self_of_NS {F : EndS} (h : ∀ x, NS (F x) = NS x) : adj F * F = 1 := by
  refine ContinuousLinearMap.ext fun y => ?_
  refine BS_ext fun x => ?_
  show BS x (adj F (F y)) = BS x ((1 : EndS) y)
  rw [BS_adj]
  exact BS_of_NS_preserving h x y

theorem NS_of_adj_mul_self {F : EndS} (h : adj F * F = 1) (x : Spin) : NS (F x) = NS x := by
  have hBS : ∀ x y : Spin, BS (F x) (F y) = BS x y := by
    intro x y
    rw [← BS_adj]
    show BS x (adj F (F y)) = BS x y
    have : adj F (F y) = ((adj F * F : EndS)) y := rfl
    rw [this, h]
    rfl
  rw [← Task10.BS_self, ← Task10.BS_self, hBS]

/-! ## Time orientation from the intrinsic cone -/

theorem NS_neg (x : Spin) : NS (-x) = NS x := by
  rw [Task10.NS_def, Task10.NS_def]
  have : sip (-x).2 (-x).2 = sip x.2 x.2 := by
    have := Task10.sip_smul_self (-1 : ℝ) x.2
    simpa using this
  rw [this]
  simp

/-- Two "future" vectors of positive intrinsic norm pair positively. -/
theorem BS_pos_of_future {x y : Spin} (hx : 0 < NS x) (hx1 : 0 < x.1)
    (hy : 0 < NS y) (hy1 : 0 < y.1) : 0 < BS x y := by
  rw [Task10.NS_def] at hx hy
  rw [BS_apply]
  have hcs := Task10.sip_cauchy x.2 y.2
  have hxx := sip_self_nonneg x.2
  have hyy := sip_self_nonneg y.2
  nlinarith [mul_pos hx1 hy1, sq_nonneg (sip x.2 y.2), mul_pos (mul_pos hx1 hy1) (mul_pos hx1 hy1)]

/-- A "future" and a "past" vector of positive intrinsic norm pair negatively. -/
theorem BS_neg_of_future_past {x y : Spin} (hx : 0 < NS x) (hx1 : 0 < x.1)
    (hy : 0 < NS y) (hy1 : y.1 < 0) : BS x y < 0 := by
  have h := BS_pos_of_future hx hx1 (y := -y) (by rw [NS_neg]; exact hy) (by simpa using hy1)
  have : BS x (-y) = -BS x y := by
    have := Task10.BS_smul_right (-1 : ℝ) x y
    simpa using this
  linarith [this ▸ h]

/-- If `F` preserves `N_𝒮` and maps the intrinsic unit into the future, it maps every
future vector of positive norm to a future vector. -/
theorem time_pos_of_NS_preserving {F : EndS} (hN : ∀ x, NS (F x) = NS x)
    (h1 : 0 < (F sOne).1) {x : Spin} (hx : 0 < NS x) (hx1 : 0 < x.1) : 0 < (F x).1 := by
  have hFone : 0 < NS (F sOne) := by
    rw [hN]
    rw [Task10.NS_def]; simp [sOne, sip]
  have hFx : 0 < NS (F x) := by rw [hN]; exact hx
  have hne : (F x).1 ≠ 0 := by
    intro h0
    rw [Task10.NS_def, h0] at hFx
    nlinarith [sip_self_nonneg (F x).2]
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exfalso
    have hlt : BS (F sOne) (F x) < 0 := BS_neg_of_future_past hFone h1 hFx hneg
    have heq : BS (F sOne) (F x) = BS sOne x := BS_of_NS_preserving hN sOne x
    rw [heq, Task10.BS_symm, BS_sOne] at hlt
    linarith
  · exact hpos

/-- **Time orientation.**  An `N_𝒮`-preserving invertible endomorphism which maps the
intrinsic unit into the future preserves the intrinsic square cone. -/
theorem cone_of_time_pos {u : EndSˣ} (hN : ∀ x, NS ((u : EndS) x) = NS x)
    (h1 : 0 < ((u : EndS) sOne).1) (x : Spin) : x ∈ ConeS ↔ (u : EndS) x ∈ ConeS := by
  have hNinv : ∀ x, NS (((u⁻¹ : EndSˣ) : EndS) x) = NS x := by
    intro x
    have := hN (((u⁻¹ : EndSˣ) : EndS) x)
    have hux : (u : EndS) (((u⁻¹ : EndSˣ) : EndS) x) = x := by
      have : ((u : EndS) * ((u⁻¹ : EndSˣ) : EndS)) = 1 := u.mul_inv
      calc (u : EndS) (((u⁻¹ : EndSˣ) : EndS) x)
          = ((u : EndS) * ((u⁻¹ : EndSˣ) : EndS)) x := rfl
        _ = x := by rw [this]; rfl
    rw [hux] at this
    exact this.symm
  have h1inv : 0 < (((u⁻¹ : EndSˣ) : EndS) sOne).1 := by
    have hNone : 0 < NS (((u⁻¹ : EndSˣ) : EndS) sOne) := by
      rw [hNinv, Task10.NS_def]; simp [sOne, sip]
    set z : Spin := ((u⁻¹ : EndSˣ) : EndS) sOne with hz
    have hne : z.1 ≠ 0 := by
      intro h0
      rw [Task10.NS_def, h0] at hNone
      nlinarith [sip_self_nonneg z.2]
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · exfalso
      have hz' : 0 < (-z).1 := by simpa using hneg
      have hNz' : 0 < NS (-z) := by rw [NS_neg]; exact hNone
      have := time_pos_of_NS_preserving hN h1 hNz' hz'
      have huz : (u : EndS) z = sOne := by
        have h2 : ((u : EndS) * ((u⁻¹ : EndSˣ) : EndS)) = 1 := u.mul_inv
        calc (u : EndS) z = ((u : EndS) * ((u⁻¹ : EndSˣ) : EndS)) sOne := rfl
          _ = sOne := by rw [h2]; rfl
      rw [map_neg, huz] at this
      simp [sOne] at this
      linarith
    · exact hpos
  -- the key one-sided statement, applied to `u` and to `u⁻¹`
  have key : ∀ (v : EndSˣ), (∀ x, NS ((v : EndS) x) = NS x) → 0 < ((v : EndS) sOne).1 →
      ∀ y : Spin, y ∈ ConeS → (v : EndS) y ∈ ConeS := by
    intro v hNv h1v y hy
    rw [Task10.mem_coneS_iff] at hy ⊢
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨?_, by rw [hNv]; exact hy2⟩
    by_contra hcon
    push Not at hcon
    set t : ℝ := -((v : EndS) y).1 / (2 * ((v : EndS) sOne).1) with ht
    have ht0 : 0 < t := by
      rw [ht]
      apply div_pos (by linarith) (by linarith)
    have hfut : 0 < NS (y + t • sOne) ∧ 0 < (y + t • sOne).1 := by
      constructor
      · rw [Task10.NS_def]
        have h2 : (y + t • sOne).1 = y.1 + t := by simp [sOne]
        have h3 : (y + t • sOne).2 = y.2 := by simp [sOne]
        rw [h2, h3]
        rw [Task10.NS_def] at hy2
        nlinarith
      · have h2 : (y + t • sOne).1 = y.1 + t := by simp [sOne]
        rw [h2]; linarith
    have := time_pos_of_NS_preserving hNv h1v hfut.1 hfut.2
    rw [map_add, map_smul] at this
    have hsum : ((v : EndS) y + t • (v : EndS) sOne).1
        = ((v : EndS) y).1 + t * ((v : EndS) sOne).1 := by simp
    rw [hsum, ht] at this
    have hne : ((v : EndS) sOne).1 ≠ 0 := ne_of_gt h1v
    field_simp at this
    linarith
  constructor
  · exact key u hN h1 x
  · intro hx
    have := key u⁻¹ hNinv h1inv _ hx
    have hux : ((u⁻¹ : EndSˣ) : EndS) ((u : EndS) x) = x := by
      have h2 : (((u⁻¹ : EndSˣ) : EndS) * (u : EndS)) = 1 := u.inv_mul
      calc ((u⁻¹ : EndSˣ) : EndS) ((u : EndS) x)
          = (((u⁻¹ : EndSˣ) : EndS) * (u : EndS)) x := rfl
        _ = x := by rw [h2]; rfl
    rwa [hux] at this

/-- **Membership criterion for the intrinsic group.** -/
theorem mem_GLU_of_criteria {u : EndSˣ} (hadj : adj (u : EndS) * (u : EndS) = 1)
    (htime : 0 < ((u : EndS) sOne).1)
    (hdet : LinearMap.det (((u : EndS) : Spin →ₗ[ℝ] Spin)) = 1) : u ∈ GLU := by
  have hN : ∀ x, NS ((u : EndS) x) = NS x := NS_of_adj_mul_self hadj
  exact ⟨⟨hN, cone_of_time_pos hN htime⟩, hdet⟩

/-! ## The intrinsic Lie algebra of `B_𝒮`-skew endomorphisms -/

/-- The intrinsic Lie algebra: the `B_𝒮`-skew endomorphisms of the carrier. -/
def glAlg : Submodule ℝ EndS := LinearMap.ker (adjₗ + LinearMap.id)

theorem mem_glAlg {A : EndS} : A ∈ glAlg ↔ adj A = -A := by
  constructor
  · intro h
    have : adj A + A = 0 := h
    linear_combination (norm := module) this
  · intro h
    show adj A + A = 0
    rw [h]
    abel

/-- The `B_𝒮`-skew projection of the ambient algebra onto the intrinsic Lie algebra. -/
def projGlie : EndS →L[ℝ] ↥glAlg :=
  ContinuousLinearMap.codRestrict
    ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ EndS - adjL)) glAlg (by
      intro A
      rw [mem_glAlg]
      show adj ((1 / 2 : ℝ) • (A - adj A)) = -((1 / 2 : ℝ) • (A - adj A))
      rw [adj_smul, adj_sub, adj_adj]
      module)

@[simp] theorem projGlie_apply (A : EndS) :
    ((projGlie A : ↥glAlg) : EndS) = (1 / 2 : ℝ) • (A - adj A) := rfl

theorem projGlie_of_mem {A : EndS} (hA : A ∈ glAlg) : ((projGlie A : ↥glAlg) : EndS) = A := by
  rw [projGlie_apply, (mem_glAlg.1 hA)]
  module

/-! ## The Cayley maps -/

/-- The Cayley map `cay A = (1 - A)⁻¹ (1 + A)`, as an ambient rational map. -/
def cayE (A : EndS) : EndS := Ring.inverse (1 - A) * (1 + A)

/-- The inverse Cayley map `icay u = (u - 1)(u + 1)⁻¹`, as an ambient rational map. -/
def icayE (A : EndS) : EndS := (A - 1) * Ring.inverse (A + 1)

/-- A nonzero real multiple of a unit is a unit. -/
def smulUnit (r : ℝ) (hr : r ≠ 0) (u : EndSˣ) : EndSˣ where
  val := r • (u : EndS)
  inv := r⁻¹ • ((u⁻¹ : EndSˣ) : EndS)
  val_inv := by
    rw [smul_mul_smul_comm, u.mul_inv, mul_inv_cancel₀ hr, one_smul]
  inv_val := by
    rw [smul_mul_smul_comm, u.inv_mul, inv_mul_cancel₀ hr, one_smul]

@[simp] theorem smulUnit_val (r : ℝ) (hr : r ≠ 0) (u : EndSˣ) :
    ((smulUnit r hr u : EndSˣ) : EndS) = r • (u : EndS) := rfl

@[simp] theorem smulUnit_inv_val (r : ℝ) (hr : r ≠ 0) (u : EndSˣ) :
    (((smulUnit r hr u)⁻¹ : EndSˣ) : EndS) = r⁻¹ • ((u⁻¹ : EndSˣ) : EndS) := rfl

/-- For `‖A‖ < 1` the element `1 - A` is a unit. -/
abbrev oneSubU (A : EndS) (h : ‖A‖ < 1) : EndSˣ := Units.oneSub A h

@[simp] theorem oneSubU_val (A : EndS) (h : ‖A‖ < 1) :
    ((oneSubU A h : EndSˣ) : EndS) = 1 - A := rfl

/-- For `‖A‖ < 1` the Cayley transform is a unit. -/
def cayUnit (A : EndS) (h : ‖A‖ < 1) : EndSˣ :=
  (oneSubU A h)⁻¹ * Units.oneSub (-A) (by simpa using h)

theorem cayUnit_val (A : EndS) (h : ‖A‖ < 1) : ((cayUnit A h : EndSˣ) : EndS) = cayE A := by
  show (((oneSubU A h)⁻¹ : EndSˣ) : EndS) * (1 - -A) = Ring.inverse (1 - A) * (1 + A)
  rw [sub_neg_eq_add, ← Ring.inverse_unit (oneSubU A h), oneSubU_val]

/-- `A` commutes with `(1 - A)⁻¹`. -/
theorem commute_self_oneSubU (A : EndS) (h : ‖A‖ < 1) :
    Commute A (((oneSubU A h)⁻¹ : EndSˣ) : EndS) := by
  have h1 : Commute A ((oneSubU A h : EndSˣ) : EndS) := by
    rw [oneSubU_val]
    exact (Commute.one_right A).sub_right (Commute.refl A)
  exact h1.units_inv_right

theorem cayE_eq (A : EndS) (h : ‖A‖ < 1) :
    cayE A = (((oneSubU A h)⁻¹ : EndSˣ) : EndS) * (1 + A) := by
  rw [cayE, ← Ring.inverse_unit (oneSubU A h), oneSubU_val]

theorem cayE_sub_one (A : EndS) (h : ‖A‖ < 1) :
    cayE A - 1 = (((oneSubU A h)⁻¹ : EndSˣ) : EndS) * ((2 : ℝ) • A) := by
  have h1 : (1 : EndS) = (((oneSubU A h)⁻¹ : EndSˣ) : EndS) * (1 - A) := by
    rw [← oneSubU_val A h, (oneSubU A h).inv_mul]
  calc cayE A - 1
      = (((oneSubU A h)⁻¹ : EndSˣ) : EndS) * (1 + A)
        - (((oneSubU A h)⁻¹ : EndSˣ) : EndS) * (1 - A) := by rw [cayE_eq A h, ← h1]
    _ = (((oneSubU A h)⁻¹ : EndSˣ) : EndS) * ((2 : ℝ) • A) := by
        rw [two_smul, ← mul_sub]
        congr 1
        abel

theorem cayE_add_one (A : EndS) (h : ‖A‖ < 1) :
    cayE A + 1 = (2 : ℝ) • (((oneSubU A h)⁻¹ : EndSˣ) : EndS) := by
  have h1 : (1 : EndS) = (((oneSubU A h)⁻¹ : EndSˣ) : EndS) * (1 - A) := by
    rw [← oneSubU_val A h, (oneSubU A h).inv_mul]
  calc cayE A + 1
      = (((oneSubU A h)⁻¹ : EndSˣ) : EndS) * (1 + A)
        + (((oneSubU A h)⁻¹ : EndSˣ) : EndS) * (1 - A) := by rw [cayE_eq A h, ← h1]
    _ = (2 : ℝ) • (((oneSubU A h)⁻¹ : EndSˣ) : EndS) := by
        rw [← mul_add, show (1 + A) + (1 - A) = (2 : ℝ) • (1 : EndS) by rw [two_smul]; abel,
          mul_smul_comm, mul_one]

/-- `1 + cay A` is invertible for `‖A‖ < 1`. -/
theorem isUnit_one_add_cay {A : EndS} (h : ‖A‖ < 1) : IsUnit (cayE A + 1) := by
  refine ⟨smulUnit 2 (by norm_num) ((oneSubU A h)⁻¹), ?_⟩
  rw [smulUnit_val, cayE_add_one A h]

/-- Characterization of the inverse Cayley transform. -/
theorem icayE_eq_of {X A : EndS} (r : EndSˣ) (hr : (r : EndS) = X + 1)
    (h : X - 1 = A * (X + 1)) : icayE X = A := by
  rw [icayE, ← hr, Ring.inverse_unit, h, ← hr, mul_assoc, r.mul_inv, mul_one]

/-- `icay` inverts `cay` on the unit ball. -/
theorem icay_cay {A : EndS} (h : ‖A‖ < 1) : icayE (cayE A) = A := by
  refine icayE_eq_of (smulUnit 2 (by norm_num) ((oneSubU A h)⁻¹)) ?_ ?_
  · rw [smulUnit_val, cayE_add_one A h]
  · rw [cayE_sub_one A h, cayE_add_one A h]
    have hcomm := commute_self_oneSubU A h
    calc (((oneSubU A h)⁻¹ : EndSˣ) : EndS) * ((2 : ℝ) • A)
        = (2 : ℝ) • ((((oneSubU A h)⁻¹ : EndSˣ) : EndS) * A) := by rw [mul_smul_comm]
      _ = (2 : ℝ) • (A * (((oneSubU A h)⁻¹ : EndSˣ) : EndS)) := by rw [hcomm.eq]
      _ = A * ((2 : ℝ) • (((oneSubU A h)⁻¹ : EndSˣ) : EndS)) := by rw [mul_smul_comm]

/-- `cay` inverts `icay` wherever `1 + u` is invertible. -/
theorem cay_icay {u : EndSˣ} (h1 : IsUnit ((u : EndS) + 1)) :
    cayE (icayE (u : EndS)) = (u : EndS) := by
  obtain ⟨q, hq⟩ := h1
  have hqv : (q : EndS) = (u : EndS) + 1 := hq
  have hqq : ((q : EndS)) * ((q⁻¹ : EndSˣ) : EndS) = 1 := q.mul_inv
  have hcomm : Commute ((u : EndS)) (((q⁻¹ : EndSˣ) : EndS)) := by
    have hc : Commute ((u : EndS)) ((q : EndS)) := by
      rw [hqv]; exact (Commute.refl _).add_right (Commute.one_right _)
    exact hc.units_inv_right
  have hicay : icayE (u : EndS) = ((u : EndS) - 1) * ((q⁻¹ : EndSˣ) : EndS) := by
    rw [icayE, ← hqv, Ring.inverse_unit]
  have hkey : (1 - icayE (u : EndS)) * (u : EndS) = 1 + icayE (u : EndS) := by
    rw [hicay]
    have hexp : ((((u : EndS) - 1) * (u : EndS)) * ((q⁻¹ : EndSˣ) : EndS))
        = ((u : EndS) - 1) * ((q : EndS) * ((q⁻¹ : EndSˣ) : EndS))
          - ((u : EndS) - 1) * ((q⁻¹ : EndSˣ) : EndS) := by
      have hstep : ((u : EndS) + 1) * ((q⁻¹ : EndSˣ) : EndS) - ((q⁻¹ : EndSˣ) : EndS)
          = (u : EndS) * ((q⁻¹ : EndSˣ) : EndS) := by
        rw [add_mul, one_mul]; abel
      rw [hqv, ← mul_sub, hstep, mul_assoc]
    calc (1 - ((u : EndS) - 1) * ((q⁻¹ : EndSˣ) : EndS)) * (u : EndS)
        = (u : EndS) - ((u : EndS) - 1) * (((q⁻¹ : EndSˣ) : EndS) * (u : EndS)) := by
          rw [sub_mul, one_mul, mul_assoc]
      _ = (u : EndS) - ((u : EndS) - 1) * ((u : EndS) * ((q⁻¹ : EndSˣ) : EndS)) := by
          rw [hcomm.eq]
      _ = (u : EndS) - ((((u : EndS) - 1) * (u : EndS)) * ((q⁻¹ : EndSˣ) : EndS)) := by
          rw [mul_assoc]
      _ = 1 + ((u : EndS) - 1) * ((q⁻¹ : EndSˣ) : EndS) := by
          rw [hexp, hqq, mul_one]
          abel
  have hinvsub : IsUnit (1 - icayE (u : EndS)) := by
    refine ⟨smulUnit 2 (by norm_num) q⁻¹, ?_⟩
    rw [smulUnit_val, hicay]
    calc (2 : ℝ) • ((q⁻¹ : EndSˣ) : EndS)
        = ((q : EndS) - ((u : EndS) - 1)) * ((q⁻¹ : EndSˣ) : EndS) := by
          rw [hqv, show ((u : EndS) + 1 - ((u : EndS) - 1)) = (2 : ℝ) • (1 : EndS) by
            rw [two_smul]; abel, smul_mul_assoc, one_mul]
      _ = 1 - ((u : EndS) - 1) * ((q⁻¹ : EndSˣ) : EndS) := by rw [sub_mul, hqq]
  obtain ⟨w, hw⟩ := hinvsub
  rw [cayE, ← hw, Ring.inverse_unit]
  rw [← hkey, ← mul_assoc, ← hw, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

/-! ### The adjoint behaviour of the Cayley transform -/

theorem adjU_mul (u v : EndSˣ) : adjU (u * v) = adjU v * adjU u := by
  refine Units.ext ?_
  show adj ((u : EndS) * (v : EndS)) = adj (v : EndS) * adj (u : EndS)
  rw [adj_mul]

theorem adjU_one : adjU (1 : EndSˣ) = 1 := by
  refine Units.ext ?_
  show adj (1 : EndS) = 1
  rw [adj_one]

theorem adjU_inv (u : EndSˣ) : adjU u⁻¹ = (adjU u)⁻¹ := by
  have h := adjU_mul u⁻¹ u
  rw [inv_mul_cancel, adjU_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- The Cayley transform of a skew element preserves the intrinsic form. -/
theorem cay_adj_mul_self {A : EndS} (hA : A ∈ glAlg) (h : ‖A‖ < 1) :
    adj (cayE A) * cayE A = 1 := by
  set p : EndSˣ := oneSubU A h with hp
  set q : EndSˣ := Units.oneSub (-A) (by simpa using h) with hq
  have hpv : (p : EndS) = 1 - A := rfl
  have hqv : (q : EndS) = 1 + A := by
    show 1 - -A = 1 + A
    abel
  have hadjp : adjU p = q := by
    refine Units.ext ?_
    show adj ((p : EndS)) = (q : EndS)
    rw [hpv, hqv, adj_sub, adj_one, mem_glAlg.1 hA]
    abel
  have hadjq : adjU q = p := by
    refine Units.ext ?_
    show adj ((q : EndS)) = (p : EndS)
    rw [hqv, hpv, adj_add, adj_one, mem_glAlg.1 hA]
    abel
  have hcomm : Commute p q := by
    have hpq : p * q = q * p := by
      refine Units.ext ?_
      show ((p : EndS)) * (q : EndS) = ((q : EndS)) * (p : EndS)
      rw [hpv, hqv, sub_mul, one_mul, mul_add, mul_one, add_mul, one_mul, mul_sub, mul_one]
      abel
    exact hpq
  have hcay : cayE A = ((p⁻¹ * q : EndSˣ) : EndS) := by
    rw [Units.val_mul, cayE_eq A h, hqv]
  have hadjcay : adj (cayE A) = ((p * q⁻¹ : EndSˣ) : EndS) := by
    have hstep : adjU (p⁻¹ * q) = p * q⁻¹ := by
      rw [adjU_mul, hadjq, adjU_inv, hadjp]
    calc adj (cayE A) = ((adjU (p⁻¹ * q) : EndSˣ) : EndS) := by rw [hcay]; rfl
      _ = ((p * q⁻¹ : EndSˣ) : EndS) := by rw [hstep]
  rw [hadjcay, hcay, ← Units.val_mul]
  have hprod : (p * q⁻¹) * (p⁻¹ * q) = 1 := by
    have h1 : p * q⁻¹ = q⁻¹ * p := (hcomm.inv_right).eq
    rw [h1, mul_assoc, ← mul_assoc p p⁻¹, mul_inv_cancel, one_mul, inv_mul_cancel]
  rw [hprod, Units.val_one]

/-! ### Determinant -/

/-- The determinant of an ambient endomorphism, as a real number. -/
def detE (X : EndS) : ℝ := LinearMap.det ((X : Spin →ₗ[ℝ] Spin))

theorem detE_mul (X Y : EndS) : detE (X * Y) = detE X * detE Y := by
  show LinearMap.det ((X : Spin →ₗ[ℝ] Spin) ∘ₗ (Y : Spin →ₗ[ℝ] Spin)) = _
  rw [LinearMap.det_comp]
  rfl

theorem detE_one : detE (1 : EndS) = 1 := by
  show LinearMap.det (LinearMap.id : Spin →ₗ[ℝ] Spin) = 1
  simp

theorem detE_adj (X : EndS) : detE (adj X) = detE X := det_adj X

theorem detE_unit_ne_zero (v : EndSˣ) : detE ((v : EndS)) ≠ 0 := by
  intro h0
  have h := detE_mul ((v : EndS)) (((v⁻¹ : EndSˣ) : EndS))
  rw [v.mul_inv, detE_one, h0, zero_mul] at h
  exact absurd h.symm (by norm_num)

/-- The Cayley transform of a skew element has determinant one. -/
theorem det_cay {A : EndS} (hA : A ∈ glAlg) (h : ‖A‖ < 1) : detE (cayE A) = 1 := by
  have hkey : ((1 : EndS) - A) * cayE A = 1 + A := by
    rw [cayE_eq A h, ← mul_assoc, ← oneSubU_val A h, (oneSubU A h).mul_inv, one_mul]
  have hadj : adj ((1 : EndS) - A) = (1 : EndS) + A := by
    rw [adj_sub, adj_one, mem_glAlg.1 hA]; abel
  have hdetsub : detE ((1 : EndS) - A) = detE ((1 : EndS) + A) := by
    rw [← hadj, detE_adj]
  have hne : detE ((1 : EndS) + A) ≠ 0 := by
    have heq : ((1 : EndS) + A) = ((Units.oneSub (-A) (by simpa using h) : EndSˣ) : EndS) := by
      show _ = 1 - -A
      abel
    rw [heq]
    exact detE_unit_ne_zero _
  have h1 := detE_mul ((1 : EndS) - A) (cayE A)
  rw [hkey, hdetsub] at h1
  have h2 : detE ((1 : EndS) + A) * 1 = detE ((1 : EndS) + A) * detE (cayE A) := by
    rw [mul_one]; exact h1
  exact (mul_left_cancel₀ hne h2).symm

/-! ### Time orientation -/

/-- The Cayley transform of a skew element is time-orientation preserving.  This is proved by
connecting `cay A` to the identity along the intrinsic segment `t ↦ cay (t • A)`, `t ∈ [0,1]`,
on which the trace component of `cay (t • A) 1` never vanishes. -/
theorem cay_time_pos {A : EndS} (hA : A ∈ glAlg) (h : ‖A‖ < 1) : 0 < ((cayE A) sOne).1 := by
  have hball : ∀ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 → ‖t • A‖ < 1 := by
    intro t ht
    have hnorm : ‖t • A‖ = |t| * ‖A‖ := by rw [norm_smul]; simp
    have habs : |t| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [ht.1], ht.2⟩
    rw [hnorm]
    nlinarith [norm_nonneg A]
  have hskew : ∀ t : ℝ, t • A ∈ glAlg := fun t => glAlg.smul_mem t hA
  set f : ℝ → ℝ := fun t => ((cayE (t • A)) sOne).1 with hf
  have hNone : NS sOne = 1 := by rw [Task10.NS_def]; simp [sOne, sip]
  have hne : ∀ t ∈ Set.Icc (0:ℝ) 1, f t ≠ 0 := by
    intro t ht h0
    have hns : NS ((cayE (t • A)) sOne) = NS sOne :=
      NS_of_adj_mul_self (cay_adj_mul_self (hskew t) (hball t ht)) sOne
    rw [hNone, Task10.NS_def] at hns
    have h0' : ((cayE (t • A)) sOne).1 = 0 := h0
    rw [h0'] at hns
    nlinarith [sip_self_nonneg ((cayE (t • A)) sOne).2]
  have hf0 : f 0 = 1 := by
    have hc : cayE ((0:ℝ) • A) = 1 := by
      rw [zero_smul, cayE, sub_zero, add_zero, Ring.inverse_one, one_mul]
    show ((cayE ((0:ℝ) • A)) sOne).1 = 1
    rw [hc]
    show (sOne : Spin).1 = 1
    simp [sOne]
  have hcont : ContinuousOn f (Set.Icc 0 1) := by
    intro t ht
    have hu : ‖t • A‖ < 1 := hball t ht
    have hcu : ContinuousAt Ring.inverse ((1 : EndS) - t • A) :=
      NormedRing.inverse_continuousAt (oneSubU (t • A) hu)
    have hs1 : ContinuousAt (fun s : ℝ => (1 : EndS) - s • A) t := by fun_prop
    have hs2 : ContinuousAt (fun s : ℝ => Ring.inverse ((1 : EndS) - s • A)) t :=
      ContinuousAt.comp (g := Ring.inverse) (f := fun s : ℝ => (1 : EndS) - s • A) hcu hs1
    have hs3 : ContinuousAt (fun s : ℝ => (1 : EndS) + s • A) t := by fun_prop
    have hs4 : ContinuousAt (fun s : ℝ => cayE (s • A)) t := hs2.mul hs3
    have h2 : Continuous (fun B : EndS => (B sOne).1) :=
      continuous_fst.comp ((ContinuousLinearMap.apply ℝ Spin sOne).continuous)
    exact (h2.continuousAt.comp hs4).continuousWithinAt
  by_contra hcon
  push Not at hcon
  have hmem : (0:ℝ) ∈ Set.Icc (f 1) (f 0) := by
    refine ⟨?_, ?_⟩
    · show f 1 ≤ 0
      have hone : f 1 = ((cayE A) sOne).1 := by
        show ((cayE ((1:ℝ) • A)) sOne).1 = ((cayE A) sOne).1
        rw [one_smul]
      rw [hone]
      exact hcon
    · rw [hf0]; norm_num
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1) hcont hmem
  exact hne t ht hft

/-- **The Cayley transform of a skew element lies in the intrinsic group.** -/
theorem cayUnit_mem_GLU {A : EndS} (hA : A ∈ glAlg) (h : ‖A‖ < 1) : cayUnit A h ∈ GLU := by
  refine mem_GLU_of_criteria ?_ ?_ ?_ <;> rw [cayUnit_val A h]
  · exact cay_adj_mul_self hA h
  · exact cay_time_pos hA h
  · exact det_cay hA h

/-- **The inverse Cayley transform of a group element is skew.** -/
theorem icay_mem_glAlg {u : EndSˣ} (hu : u ∈ GLU) (h1 : IsUnit ((u : EndS) + 1)) :
    icayE (u : EndS) ∈ glAlg := by
  obtain ⟨q, hq⟩ := h1
  have hqv : (q : EndS) = (u : EndS) + 1 := hq
  have hadju : adjU u = u⁻¹ := by
    have hN : ∀ x, NS ((u : EndS) x) = NS x := hu.1.1
    have hadj : adj (u : EndS) * (u : EndS) = 1 := adj_mul_self_of_NS hN
    have hone : (adjU u) * u = 1 := Units.ext hadj
    exact eq_inv_of_mul_eq_one_left hone
  have hadjuval : adj (u : EndS) = ((u⁻¹ : EndSˣ) : EndS) :=
    congrArg (fun v : EndSˣ => (v : EndS)) hadju
  have hadjq : adjU q = u⁻¹ * q := by
    refine Units.ext ?_
    show adj ((q : EndS)) = (((u⁻¹ * q : EndSˣ)) : EndS)
    rw [hqv, adj_add, adj_one, hadjuval, Units.val_mul, hqv, mul_add, mul_one, u.inv_mul]
    abel
  have hcommuq : Commute ((u : EndS)) (((q⁻¹ : EndSˣ) : EndS)) := by
    have hc : Commute ((u : EndS)) ((q : EndS)) := by
      rw [hqv]; exact (Commute.refl _).add_right (Commute.one_right _)
    exact hc.units_inv_right
  have hicay : icayE (u : EndS) = ((u : EndS) - 1) * ((q⁻¹ : EndSˣ) : EndS) := by
    rw [icayE, ← hqv, Ring.inverse_unit]
  have hadjqinv : adj (((q⁻¹ : EndSˣ) : EndS)) = ((q⁻¹ * u : EndSˣ) : EndS) := by
    have hstep : adjU q⁻¹ = (adjU q)⁻¹ := adjU_inv q
    rw [hadjq] at hstep
    have h2 : ((u⁻¹ * q : EndSˣ))⁻¹ = q⁻¹ * u := by group
    rw [h2] at hstep
    exact congrArg (fun v : EndSˣ => (v : EndS)) hstep
  have hadjsub : adj ((u : EndS) - 1) = ((u⁻¹ : EndSˣ) : EndS) - 1 := by
    rw [adj_sub, adj_one, hadjuval]
  rw [mem_glAlg, hicay, adj_mul, hadjqinv, hadjsub]
  calc ((q⁻¹ * u : EndSˣ) : EndS) * (((u⁻¹ : EndSˣ) : EndS) - 1)
      = ((q⁻¹ : EndSˣ) : EndS) * ((u : EndS) * ((u⁻¹ : EndSˣ) : EndS))
        - ((q⁻¹ : EndSˣ) : EndS) * (u : EndS) := by
        rw [Units.val_mul, mul_sub, mul_one, mul_assoc]
    _ = ((q⁻¹ : EndSˣ) : EndS) * (1 - (u : EndS)) := by
        rw [u.mul_inv, mul_sub, mul_one]
    _ = -(((u : EndS) - 1) * ((q⁻¹ : EndSˣ) : EndS)) := by
        rw [mul_sub, mul_one, sub_mul, one_mul, hcommuq.eq]
        abel

end Task25
