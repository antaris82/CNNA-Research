import Kinematics.CompatibilityImports
import Kinematics.Task10Causal

/-!
# Task 11, Phase I, obligation B1 : chronological relation versus strict causal order

Task 10 defined two relations on the carrier `𝒮 = Task9.Spin`:

* `Task10.CLe x y ↔ y - x ∈ 𝒞` — the causal (partial) order;
* `Task10.CLt x y ↔ y - x ∈ IntFuture` — the relation attached to the *interior* of the
  cone.

The Task-10 documentation occasionally called the second one "the strict causal order".
That is imprecise: the strict part of a partial order is `x ≼ y ∧ x ≠ y`, and it is
strictly weaker than the interior relation.  This file separates the two notions
formally, proves the implication that does hold, refutes the converse by an explicit
future-null counterexample, and proves the exact decomposition of the strict causal
order into a chronological part and a future-null part.

Everything here is intrinsic: only `Task9.NS`, `Task9.ConeS`, `Task10.IntFuture` and the
additive structure of `𝒮` are used.  This module imports no comparison module.
-/

noncomputable section

namespace Task11

open Task9 Task10

/-! ## B1.1 : the two relations -/

/-- **B1 (definition).**  The *strict causal order*: the strict part of the causal partial
order `≼`, defined by the order structure itself. -/
def CStrict (x y : Spin) : Prop := CLe x y ∧ x ≠ y

@[inherit_doc] scoped infix:50 " ≺c " => CStrict

/-- **B1 (definition).**  The *chronological relation*: `y - x` lies in the interior future
(a cone element of strictly positive norm).  This is Task 10's `CLt`, renamed so that no
theorem calls it a strict order. -/
def Chron (x y : Spin) : Prop := CLt x y

@[inherit_doc] scoped infix:50 " ≪c " => Chron

theorem chron_iff (x y : Spin) : x ≪c y ↔ (y - x ∈ ConeS ∧ 0 < NS (y - x)) := Iff.rfl

theorem cstrict_iff (x y : Spin) : x ≺c y ↔ (y - x ∈ ConeS ∧ x ≠ y) := Iff.rfl

/-- **B1 (definition).**  The intrinsic *future-null* relation: a nonzero cone element of
vanishing norm. -/
def NullSep (x y : Spin) : Prop := y - x ≠ 0 ∧ NS (y - x) = 0 ∧ y - x ∈ ConeS

/-! ## B1.2 : chronological implies strict causal -/

/-- **B1 (main implication).**  `x ≪ y → x ≺_c y`. -/
theorem cstrict_of_chron {x y : Spin} (h : x ≪c y) : x ≺c y := by
  refine ⟨h.1, ?_⟩
  rintro rfl
  have h2 := h.2
  rw [sub_self] at h2
  rw [NS_def] at h2
  simp [sip_zero_left] at h2

/-! ## B1.3 : the converse fails exactly on future-null pairs -/

/-- The explicit future-null witness `(1, e₀)`: it is a nonzero element of the cone with
vanishing norm. -/
def nullWitness : Spin := ((1 : ℝ), ![1, 0, 0])

theorem nullWitness_ne_zero : nullWitness ≠ 0 := by
  intro h
  have : (nullWitness).1 = 0 := by rw [h]; rfl
  norm_num [nullWitness] at this

theorem nullWitness_NS : NS nullWitness = 0 := by
  show (1 : ℝ) ^ 2 - sip ![1, 0, 0] ![1, 0, 0] = 0
  simp [sip]

theorem nullWitness_mem_cone : nullWitness ∈ ConeS := by
  rw [mem_coneS_iff, nullWitness_NS]
  exact ⟨by norm_num [nullWitness], le_refl _⟩

/-- **B1 (falsification test K1).**  The converse implication fails: there is a pair which
is strictly causally related but not chronologically related.  The obstruction is exactly
future-null separation. -/
theorem cstrict_not_imp_chron :
    ∃ x y : Spin, (x ≺c y) ∧ ¬ (x ≪c y) := by
  refine ⟨0, nullWitness, ⟨?_, ?_⟩, ?_⟩
  · show nullWitness - 0 ∈ ConeS
    rw [sub_zero]; exact nullWitness_mem_cone
  · intro h
    exact nullWitness_ne_zero h.symm
  · rintro ⟨-, hpos⟩
    rw [sub_zero, nullWitness_NS] at hpos
    exact lt_irrefl _ hpos

/-- **B1 (exact decomposition).**  The strict causal order is the disjoint union of the
chronological relation and the future-null relation. -/
theorem cstrict_iff_chron_or_null (x y : Spin) :
    x ≺c y ↔ (x ≪c y) ∨ NullSep x y := by
  constructor
  · rintro ⟨hc, hne⟩
    have hne' : y - x ≠ 0 := fun h => hne (by
      have := sub_eq_zero.1 h
      exact this.symm)
    rcases lt_or_eq_of_le (coneS_NS_nonneg hc) with h | h
    · exact Or.inl ⟨hc, h⟩
    · exact Or.inr ⟨hne', h.symm, hc⟩
  · rintro (h | ⟨hne, hN, hc⟩)
    · exact cstrict_of_chron h
    · exact ⟨hc, fun h => hne (by rw [h, sub_self])⟩

/-- **B1 (disjointness).**  The two cases of the decomposition exclude each other. -/
theorem chron_nullSep_disjoint (x y : Spin) : ¬ ((x ≪c y) ∧ NullSep x y) := by
  rintro ⟨⟨-, hpos⟩, ⟨-, hzero, -⟩⟩
  rw [hzero] at hpos
  exact lt_irrefl _ hpos

/-! ## B1.4 : order-theoretic sanity of the two relations -/

theorem cstrict_irrefl (x : Spin) : ¬ (x ≺c x) := fun h => h.2 rfl

theorem cstrict_trans {x y z : Spin} (h₁ : x ≺c y) (h₂ : y ≺c z) : x ≺c z := by
  refine ⟨CLe_trans h₁.1 h₂.1, ?_⟩
  rintro rfl
  exact h₁.2 (CLe_antisymm h₁.1 h₂.1)

theorem chron_irrefl (x : Spin) : ¬ (x ≪c x) := CLt_irrefl x

theorem chron_trans {x y z : Spin} (h₁ : x ≪c y) (h₂ : y ≪c z) : x ≪c z := CLt_trans h₁ h₂

/-- The chronological relation absorbs the causal order on both sides: this is the standard
"push-up" property, and it is the reason the two relations are not interchangeable. -/
theorem chron_of_chron_of_cle {x y z : Spin} (h₁ : x ≪c y) (h₂ : y ≼ₛ z) : x ≪c z := by
  have h : z - x = (y - x) + (z - y) := by abel
  refine ⟨?_, ?_⟩
  · rw [h]; exact add_mem_coneS h₁.1 h₂
  · rw [h]
    have hy : y - x ∈ IntFuture := h₁
    have hz : z - y ∈ ConeS := h₂
    -- positivity of the norm of a sum of an interior element and a cone element
    have hax : 0 < (y - x).1 := intFuture_fst_pos hy
    have hay : 0 ≤ (z - y).1 := coneS_fst_nonneg hz
    have hNx : 0 < NS (y - x) := hy.2
    have hNy : 0 ≤ NS (z - y) := coneS_NS_nonneg hz
    rw [NS_def] at hNx hNy
    have hcs : (sip (y - x).2 (z - y).2) ^ 2
        ≤ sip (y - x).2 (y - x).2 * sip (z - y).2 (z - y).2 := sip_cauchy _ _
    have hsum : sip ((y - x) + (z - y)).2 ((y - x) + (z - y)).2
        = sip (y - x).2 (y - x).2 + 2 * sip (y - x).2 (z - y).2
          + sip (z - y).2 (z - y).2 := by
      show sip ((y - x).2 + (z - y).2) ((y - x).2 + (z - y).2) = _
      rw [sip_add_left, sip_add_right, sip_add_right, sip_comm (z - y).2 (y - x).2]; ring
    show 0 < ((y - x) + (z - y)).1 ^ 2 - sip ((y - x) + (z - y)).2 ((y - x) + (z - y)).2
    have hfst : ((y - x) + (z - y)).1 = (y - x).1 + (z - y).1 := rfl
    rw [hfst, hsum]
    nlinarith [sip_self_nonneg (y - x).2, sip_self_nonneg (z - y).2,
      mul_nonneg hax.le hay, sq_nonneg ((y - x).1 * (z - y).1 - sip (y - x).2 (z - y).2)]

/-! ## B1.5 : invariance of the corrected relations -/

theorem cstrict_GLor {F : Spin ≃ₗ[ℝ] Spin} (hF : F ∈ GLor) (x y : Spin) :
    x ≺c y ↔ F x ≺c F y := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(CLe_GLor hF x y).1 h1, fun h => h2 (F.injective h)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(CLe_GLor hF x y).2 h1, fun h => h2 (by rw [h])⟩

theorem chron_GLor {F : Spin ≃ₗ[ℝ] Spin} (hF : F ∈ GLor) (x y : Spin) :
    x ≪c y ↔ F x ≪c F y := CLt_GLor hF x y

theorem nullSep_GLor {F : Spin ≃ₗ[ℝ] Spin} (hF : F ∈ GLor) (x y : Spin) :
    NullSep x y ↔ NullSep (F x) (F y) := by
  have hsub : F y - F x = F (y - x) := by rw [map_sub]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hsub]
      intro h
      exact h1 (F.map_eq_zero_iff.mp h)
    · rw [hsub, GLor_NS hF]; exact h2
    · rw [hsub]; exact (GLor_cone hF _).1 h3
  · rintro ⟨h1, h2, h3⟩
    rw [hsub] at h1 h2 h3
    refine ⟨fun h => h1 (by rw [h, map_zero]), ?_, ?_⟩
    · rwa [GLor_NS hF] at h2
    · exact (GLor_cone hF _).2 h3

end Task11
