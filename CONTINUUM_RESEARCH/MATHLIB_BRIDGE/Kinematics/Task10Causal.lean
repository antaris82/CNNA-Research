import Kinematics.CompatibilityImports
import Kinematics.Task10Base

/-!
# Task 10, Branch 2 : the intrinsic order relation of the square cone

**Consumed Task 1–9 data.**  Only the additive carrier `𝒮 = Task9.Spin`, the Task-9 square
cone `Task9.ConeS` and the Task-9 quadratic norm `Task9.NS`.  Nothing else: no topology, no
differentiability, no orientation, no coordinates, no standard causal notions.

The relation

`x ≼ y  :↔  y - x ∈ 𝒞_𝒮`

is defined with no causal terminology; the standard words *timelike / null / spacelike* are
attached to the three intrinsic norm classes only in the final comparison section.
-/

noncomputable section

namespace Task10

open Task9

/-! ## C1 : the relation -/

/-- **C1 (definition).**  The intrinsic order relation attached to the square cone. -/
def CLe (x y : Spin) : Prop := y - x ∈ ConeS

@[inherit_doc] scoped infix:50 " ≼ₛ " => CLe

/-- **C1 (definition).**  The strict relation attached to the interior of the square cone. -/
def CLt (x y : Spin) : Prop := y - x ∈ IntFuture

@[inherit_doc] scoped infix:50 " ≺ₛ " => CLt

/-! ## C2 : order properties -/

/-- **C2.1 (reflexivity).** -/
theorem CLe_refl (x : Spin) : x ≼ₛ x := by
  have : x - x = (0 : Spin) := sub_self x
  rw [CLe, this]
  exact zero_mem_coneS

/-- **C2.2 (transitivity).**  Consumes convexity of the cone. -/
theorem CLe_trans {x y z : Spin} (h₁ : x ≼ₛ y) (h₂ : y ≼ₛ z) : x ≼ₛ z := by
  have h : z - x = (y - x) + (z - y) := by abel
  rw [CLe, h]
  exact add_mem_coneS h₁ h₂

/-- **C2.3 (antisymmetry).**  Consumes pointedness of the cone; this is exactly the place
where pointedness is indispensable. -/
theorem CLe_antisymm {x y : Spin} (h₁ : x ≼ₛ y) (h₂ : y ≼ₛ x) : x = y := by
  have hneg : -(y - x) = x - y := by abel
  have := coneS_pointed h₁ (by rw [hneg]; exact h₂)
  have : y = x := by
    have := sub_eq_zero.1 this
    exact this
  exact this.symm

/-- **C2 (packaged).**  The intrinsic relation is a partial order on the carrier.  This is a
bundled term, *not* an instance: `𝒮 = ℝ × (Fin 3 → ℝ)` already carries the unrelated
componentwise product order. -/
@[instance_reducible] def causalPartialOrder : PartialOrder Spin where
  le := CLe
  lt := fun x y => CLe x y ∧ ¬ CLe y x
  lt_iff_le_not_ge := fun _ _ => Iff.rfl
  le_refl := CLe_refl
  le_trans := fun _ _ _ => CLe_trans
  le_antisymm := fun _ _ h₁ h₂ => CLe_antisymm h₁ h₂

/-! ## C3 : properties of the strict relation -/

theorem NS_smul (r : ℝ) (x : Spin) : NS (r • x) = r ^ 2 * NS x := by
  show (r * x.1) ^ 2 - sip (r • x.2) (r • x.2) = r ^ 2 * (x.1 ^ 2 - sip x.2 x.2)
  rw [sip_smul_self]; ring

theorem smul_mem_intFuture {x : Spin} (hx : x ∈ IntFuture) {r : ℝ} (hr : 0 < r) :
    r • x ∈ IntFuture := by
  refine ⟨smul_mem_coneS hx.1 hr.le, ?_⟩
  rw [NS_smul]
  exact mul_pos (by positivity) hx.2

/-- The interior future is closed under addition. -/
theorem add_mem_intFuture {x y : Spin} (hx : x ∈ IntFuture) (hy : y ∈ IntFuture) :
    x + y ∈ IntFuture := by
  refine ⟨add_mem_coneS hx.1 hy.1, ?_⟩
  have hax : 0 < x.1 := intFuture_fst_pos hx
  have hay : 0 < y.1 := intFuture_fst_pos hy
  have hNx : 0 < NS x := hx.2
  have hNy : 0 < NS y := hy.2
  rw [NS_def] at hNx hNy
  have hcs : (sip x.2 y.2) ^ 2 ≤ sip x.2 x.2 * sip y.2 y.2 := sip_cauchy _ _
  have hsum : sip (x + y).2 (x + y).2
      = sip x.2 x.2 + 2 * sip x.2 y.2 + sip y.2 y.2 := by
    show sip (x.2 + y.2) (x.2 + y.2) = _
    rw [sip_add_left, sip_add_right, sip_add_right, sip_comm y.2 x.2]; ring
  show 0 < (x.1 + y.1) ^ 2 - sip (x + y).2 (x + y).2
  rw [hsum]
  nlinarith [sip_self_nonneg x.2, sip_self_nonneg y.2, mul_pos hax hay,
    sq_nonneg (x.1 * y.1 - sip x.2 y.2)]

/-- **C3.1.**  The strict relation refines the order relation. -/
theorem CLe_of_CLt {x y : Spin} (h : x ≺ₛ y) : x ≼ₛ y := h.1

/-- **C3.2 (irreflexivity).** -/
theorem CLt_irrefl (x : Spin) : ¬ (x ≺ₛ x) := by
  intro h
  have h0 : x - x = (0 : Spin) := sub_self x
  rw [CLt, h0] at h
  have := h.2
  rw [NS_def] at this
  simp [sip_zero_left] at this

/-- **C3.3 (transitivity).** -/
theorem CLt_trans {x y z : Spin} (h₁ : x ≺ₛ y) (h₂ : y ≺ₛ z) : x ≺ₛ z := by
  have h : z - x = (y - x) + (z - y) := by abel
  rw [CLt, h]
  exact add_mem_intFuture h₁ h₂

/-! ## C4 : invariance -/

/-- **C4 (`G_L`-invariance).** -/
theorem CLe_GLor {F : Spin ≃ₗ[ℝ] Spin} (hF : F ∈ GLor) (x y : Spin) :
    x ≼ₛ y ↔ F x ≼ₛ F y := by
  have h : F y - F x = F (y - x) := by rw [map_sub]
  rw [CLe, CLe, h]
  exact GLor_cone hF (y - x)

/-- **C4 (`G_L`-invariance of the strict relation).** -/
theorem CLt_GLor {F : Spin ≃ₗ[ℝ] Spin} (hF : F ∈ GLor) (x y : Spin) :
    x ≺ₛ y ↔ F x ≺ₛ F y := by
  have h : F y - F x = F (y - x) := by rw [map_sub]
  rw [CLt, CLt, h]
  exact GLor_intFuture hF (y - x)

/-- **C4 (translation invariance).**  This is the additive half of `G_P`-invariance; the
full statement is `Task10.CLe_poincare` in the affine branch. -/
theorem CLe_translate (a x y : Spin) : x ≼ₛ y ↔ (a + x) ≼ₛ (a + y) := by
  have h : (a + y) - (a + x) = y - x := by abel
  rw [CLe, CLe, h]

theorem CLt_translate (a x y : Spin) : x ≺ₛ y ↔ (a + x) ≺ₛ (a + y) := by
  have h : (a + y) - (a + x) = y - x := by abel
  rw [CLt, CLt, h]

/-! ## C5 : the three intrinsic norm classes -/

/-- Intrinsic class I: `N(y-x) > 0`. -/
def RelClassPos (x y : Spin) : Prop := 0 < NS (y - x)

/-- Intrinsic class II: `N(y-x) = 0`. -/
def RelClassZero (x y : Spin) : Prop := NS (y - x) = 0

/-- Intrinsic class III: `N(y-x) < 0`. -/
def RelClassNeg (x y : Spin) : Prop := NS (y - x) < 0

/-- **C5.1.**  The three classes are exhaustive and mutually exclusive. -/
theorem relClass_trichotomy (x y : Spin) :
    (RelClassPos x y ∨ RelClassZero x y ∨ RelClassNeg x y) ∧
    ¬(RelClassPos x y ∧ RelClassZero x y) ∧
    ¬(RelClassPos x y ∧ RelClassNeg x y) ∧
    ¬(RelClassZero x y ∧ RelClassNeg x y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases lt_trichotomy (NS (y - x)) 0 with h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
  · rintro ⟨h1, h2⟩; rw [RelClassZero] at h2; rw [RelClassPos, h2] at h1; exact lt_irrefl _ h1
  · rintro ⟨h1, h2⟩; exact absurd h1 (not_lt.2 h2.le)
  · rintro ⟨h1, h2⟩; rw [RelClassZero] at h1; rw [RelClassNeg, h1] at h2; exact lt_irrefl _ h2

/-- **C5.2.**  The three classes are `G_L`-invariant. -/
theorem relClass_GLor {F : Spin ≃ₗ[ℝ] Spin} (hF : F ∈ GLor) (x y : Spin) :
    (RelClassPos x y ↔ RelClassPos (F x) (F y)) ∧
    (RelClassZero x y ↔ RelClassZero (F x) (F y)) ∧
    (RelClassNeg x y ↔ RelClassNeg (F x) (F y)) := by
  have h : NS (F y - F x) = NS (y - x) := by rw [← map_sub, GLor_NS hF]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [RelClassPos, RelClassZero, RelClassNeg, h]

/-- **C5.3.**  For an ordered pair, class I is exactly the strict relation. -/
theorem clt_iff_cle_and_pos {x y : Spin} : x ≺ₛ y ↔ (x ≼ₛ y ∧ RelClassPos x y) :=
  Iff.rfl

/-! ## C6 : Alexandrov intervals -/

/-- **C6 (definition).**  Alexandrov interval of the strict intrinsic relation. -/
def AlexandrovInterval (x y : Spin) : Set Spin := {z | x ≺ₛ z ∧ z ≺ₛ y}

/-- **C6.1.**  If `x ≺ y` the interval is nonempty: the affine midpoint lies in it. -/
theorem midpoint_mem_alexandrov {x y : Spin} (h : x ≺ₛ y) :
    x + (2 : ℝ)⁻¹ • (y - x) ∈ AlexandrovInterval x y := by
  constructor
  · have hd : (x + (2 : ℝ)⁻¹ • (y - x)) - x = (2 : ℝ)⁻¹ • (y - x) := by abel
    rw [CLt, hd]
    exact smul_mem_intFuture h (by norm_num)
  · have hd : y - (x + (2 : ℝ)⁻¹ • (y - x)) = (2 : ℝ)⁻¹ • (y - x) := by
      rw [show y - (x + (2 : ℝ)⁻¹ • (y - x)) = (y - x) - (2 : ℝ)⁻¹ • (y - x) by abel]
      module
    rw [CLt, hd]
    exact smul_mem_intFuture h (by norm_num)

/-- **C6.2.**  Alexandrov intervals are `G_L`-equivariant. -/
theorem alexandrov_GLor {F : Spin ≃ₗ[ℝ] Spin} (hF : F ∈ GLor) (x y z : Spin) :
    z ∈ AlexandrovInterval x y ↔ F z ∈ AlexandrovInterval (F x) (F y) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(CLt_GLor hF x z).1 h1, (CLt_GLor hF z y).1 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(CLt_GLor hF x z).2 h1, (CLt_GLor hF z y).2 h2⟩

/-! ## C7 : comparison with the standard causal vocabulary

Only here are the standard words attached.  They were **not** used in any proof above. -/

/-- **C7 (STANDARD_IDENTIFICATION).**  In the intrinsic decomposition `𝒮 = ℝ ⊕ V` the three
classes are the usual timelike / lightlike / spacelike conditions of the `(1,3)` quadratic
form, and the order relation is the usual causal order. -/
theorem relClass_coords (x y : Spin) :
    (RelClassPos x y ↔ (y.1 - x.1) ^ 2 > sip (y.2 - x.2) (y.2 - x.2)) ∧
    (RelClassZero x y ↔ (y.1 - x.1) ^ 2 = sip (y.2 - x.2) (y.2 - x.2)) ∧
    (RelClassNeg x y ↔ (y.1 - x.1) ^ 2 < sip (y.2 - x.2) (y.2 - x.2)) := by
  have h : NS (y - x) = (y.1 - x.1) ^ 2 - sip (y.2 - x.2) (y.2 - x.2) := rfl
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [RelClassPos, RelClassZero, RelClassNeg, h] <;> constructor <;> intro hh <;>
      linarith

/-- **C7 (STANDARD_IDENTIFICATION).**  The order relation in the intrinsic decomposition. -/
theorem CLe_coords (x y : Spin) :
    x ≼ₛ y ↔ (0 ≤ y.1 - x.1 ∧ sip (y.2 - x.2) (y.2 - x.2) ≤ (y.1 - x.1) ^ 2) := by
  rw [CLe, mem_coneS_iff, NS_def]
  simp only [Prod.fst_sub, Prod.snd_sub]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by linarith⟩

end Task10
