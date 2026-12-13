module

public import LocalStar.Shunt

@[expose] public section

/-!
# Task 04 — Maximum principle and shunt-variation formula for the shunted response

* `harmS_trunc` — **truncation principle**: if `F : QStar → QStar` does not increase squared
  differences nor squares, and fixes the terminal data, then `F ∘ U = U` on `V` for the shunted
  harmonic extension `U` (proof: energy splitting + Dirichlet principle + grounded kernel).
* `lowCut`, `highCut` — the truncations at `0` and at `1`; `harmS_nonneg`, `harmS_le_one`,
  `harmS_bounds` — the finite **maximum principle**: data in `[0,1]` on `B ∩ V` give a potential
  in `[0,1]` on `V` (nonnegative shunt).
* `dtnMatS_sub` — **shunt-variation formula**: for terminals `x, y`,
  `Λ_{s₁}(x,y) − Λ_{s₂}(x,y) = Σ_{v∈V} (s₁ v − s₂ v) · U^{x}_{s₂}(v) · U^{y}_{s₁}(v)`,
  with `U^{x}_{s} = harmS T s B δ_x`.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

namespace Shunt

open FTree

variable {b : TreeN}

/-! ## Elementary order facts -/

theorem sq_mono {x y : QStar} (h0 : 𝟘 ≤ x) (h : x ≤ y) : x * x ≤ y * y := mul_le_mul h0 h h0 h

theorem sq_sub_comm (a c : QStar) : (a + -c) * (a + -c) = (c + -a) * (c + -a) := by
  rw [← neg_sub' a c, neg_mul_neg']

/-- A monotone `1`-Lipschitz map does not increase squared differences. -/
theorem sq_lip_of_mono {F : QStar → QStar}
    (h : ∀ a c, c ≤ a → 𝟘 ≤ F a + -F c ∧ F a + -F c ≤ a + -c) :
    ∀ a c, (F a + -F c) * (F a + -F c) ≤ (a + -c) * (a + -c) := by
  intro a c
  cases le_total c a with
  | inl hca => exact sq_mono (h a c hca).1 (h a c hca).2
  | inr hac =>
    rw [sq_sub_comm (F a), sq_sub_comm a]
    exact sq_mono (h c a hac).1 (h c a hac).2

/-- Truncation from below at `0`. -/
def lowCut (a : QStar) : QStar := if 𝟘 ≤ a then a else 𝟘

/-- Truncation from above at `1`. -/
def highCut (a : QStar) : QStar := if a ≤ 𝟙 then a else 𝟙

theorem neg_nonneg_of_lt {c : QStar} (h : c < 𝟘) : 𝟘 ≤ -c := by
  have h2 := neg_le_neg (le_of_lt h)
  rw [neg_zero] at h2
  exact h2

theorem lowCut_lip : ∀ a c : QStar, c ≤ a →
    𝟘 ≤ lowCut a + -lowCut c ∧ lowCut a + -lowCut c ≤ a + -c := by
  intro a c hca
  unfold lowCut
  cases le_or_lt 𝟘 c with
  | inl hc =>
    rw [ite_eq_left hc, ite_eq_left (le_trans hc hca)]
    exact ⟨sub_nonneg_of_le hca, TOField.le_refl _⟩
  | inr hc =>
    rw [ite_eq_right hc, neg_zero, add_zero]
    cases le_or_lt 𝟘 a with
    | inl ha =>
      rw [ite_eq_left ha]
      exact ⟨ha, le_add_of_nonneg_right (neg_nonneg_of_lt hc)⟩
    | inr ha =>
      rw [ite_eq_right ha]
      exact ⟨TOField.le_refl _, sub_nonneg_of_le hca⟩

theorem lowCut_sq (a : QStar) : lowCut a * lowCut a ≤ a * a := by
  unfold lowCut
  cases le_or_lt 𝟘 a with
  | inl ha => rw [ite_eq_left ha]; exact TOField.le_refl _
  | inr ha => rw [ite_eq_right ha, zero_mul]; exact mul_self_nonneg a

theorem highCut_lip : ∀ a c : QStar, c ≤ a →
    𝟘 ≤ highCut a + -highCut c ∧ highCut a + -highCut c ≤ a + -c := by
  intro a c hca
  unfold highCut
  cases le_or_lt a 𝟙 with
  | inl ha =>
    rw [ite_eq_left ha, ite_eq_left (le_trans hca ha)]
    exact ⟨sub_nonneg_of_le hca, TOField.le_refl _⟩
  | inr ha =>
    rw [ite_eq_right ha]
    cases le_or_lt c 𝟙 with
    | inl hc =>
      rw [ite_eq_left hc]
      exact ⟨sub_nonneg_of_le hc, add_le_add_right (-c) (le_of_lt ha)⟩
    | inr hc =>
      rw [ite_eq_right hc, add_neg_cancel]
      exact ⟨TOField.le_refl _, sub_nonneg_of_le hca⟩

theorem highCut_sq (a : QStar) : highCut a * highCut a ≤ a * a := by
  unfold highCut
  cases le_or_lt a 𝟙 with
  | inl ha => rw [ite_eq_left ha]; exact TOField.le_refl _
  | inr ha => rw [ite_eq_right ha]; exact sq_mono zero_le_one (le_of_lt ha)

/-! ## Truncation principle and maximum principle -/

/-- **Truncation principle** for shunted harmonic extensions. -/
theorem harmS_trunc {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {B : Word (Child b) → Bool} (hB : BNonempty T B) {f U : Word (Child b) → QStar}
    (hU : IsHarmS T s B f U) (F : QStar → QStar)
    (hF1 : ∀ a c, (F a + -F c) * (F a + -F c) ≤ (a + -c) * (a + -c))
    (hF2 : ∀ a, F a * F a ≤ a * a) (hF3 : ∀ x, InL x T.verts → B x = true → F (f x) = f x) :
    ∀ x, InL x T.verts → F (U x) = U x := by
  have hW : ∀ x, InL x T.verts → B x = true → F (U x) = f x := fun x hx hb => by
    rw [hU.1 x hx hb, hF3 x hx hb]
  have hsplit := harmS_energy_split hU (fun y => F (U y)) hW
  have hle : energyS T s (fun y => F (U y)) ≤ energyS T s U := by
    unfold energyS ebilS ebilT
    refine add_le_add (sumL_le fun e _ => hF1 _ _) (sumL_le fun x hx => ?_)
    exact mul_le_mul_of_nonneg_left (hs x hx) (hF2 (U x))
  rw [hsplit] at hle
  have h0 : energyS T s (fun y => F (U y) + -U y) ≤ 𝟘 := by
    refine le_of_add_le_add_left (z := energyS T s U) ?_
    rw [add_zero]
    exact hle
  have hE : energyS T s (fun y => F (U y) + -U y) = 𝟘 :=
    TOField.le_antisymm h0 (energyS_nonneg hs _)
  have hT := (energyS_eq_zero hs hE).1
  obtain ⟨g, hg, hgB⟩ := hB
  intro x hx
  apply eq_of_add_neg_eq_zero
  have e := eq_of_energy_zero T hT hx hg
  have e' : F (U x) + -U x = F (U g) + -U g := e
  rw [e', hW g hg hgB, hU.1 g hg hgB, add_neg_cancel]

/-- **Maximum principle, lower bound.** -/
theorem harmS_nonneg {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {B : Word (Child b) → Bool} (hB : BNonempty T B) {f U : Word (Child b) → QStar}
    (hU : IsHarmS T s B f U) (hf : ∀ x, InL x T.verts → B x = true → 𝟘 ≤ f x) :
    ∀ x, InL x T.verts → 𝟘 ≤ U x := by
  intro x hx
  have h := harmS_trunc hs hB hU lowCut (sq_lip_of_mono lowCut_lip) lowCut_sq
    (fun y hy hb => by unfold lowCut; rw [ite_eq_left (hf y hy hb)]) x hx
  unfold lowCut at h
  cases le_or_lt 𝟘 (U x) with
  | inl h' => exact h'
  | inr h' =>
    rw [ite_eq_right h'] at h
    rw [← h]
    exact TOField.le_refl _

/-- **Maximum principle, upper bound.** -/
theorem harmS_le_one {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {B : Word (Child b) → Bool} (hB : BNonempty T B) {f U : Word (Child b) → QStar}
    (hU : IsHarmS T s B f U) (hf : ∀ x, InL x T.verts → B x = true → f x ≤ 𝟙) :
    ∀ x, InL x T.verts → U x ≤ 𝟙 := by
  intro x hx
  have h := harmS_trunc hs hB hU highCut (sq_lip_of_mono highCut_lip) highCut_sq
    (fun y hy hb => by unfold highCut; rw [ite_eq_left (hf y hy hb)]) x hx
  unfold highCut at h
  cases le_or_lt (U x) 𝟙 with
  | inl h' => exact h'
  | inr h' =>
    rw [ite_eq_right h'] at h
    rw [← h]
    exact TOField.le_refl _

theorem pt_le_one {α : Type} [DecidableEq α] (a x : α) : pt a x ≤ 𝟙 := by
  match decEq x a with
  | isTrue e => rw [e, pt_self]; exact TOField.le_refl _
  | isFalse ne => rw [pt_ne ne]; exact zero_le_one

/-- **Maximum principle for extended point data**: `0 ≤ U^{y}_{s} ≤ 1` on `V`. -/
theorem harmS_pt_bounds {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {B : Word (Child b) → Bool} (hB : BNonempty T B) (y : Word (Child b)) {x : Word (Child b)}
    (hx : InL x T.verts) : 𝟘 ≤ harmS T s B (pt y) x ∧ harmS T s B (pt y) x ≤ 𝟙 :=
  ⟨harmS_nonneg hs hB (harmS_spec hs hB (pt y)) (fun z _ _ => pt_nonneg y z) x hx,
    harmS_le_one hs hB (harmS_spec hs hB (pt y)) (fun z _ _ => pt_le_one y z) x hx⟩

/-! ## Shunt-variation formula -/

/-- **Shunt-variation formula** (exact, finite). -/
theorem dtnMatS_sub {T : FTree b} {s₁ s₂ : Word (Child b) → QStar} (hs₁ : ShuntNonneg T s₁)
    (hs₂ : ShuntNonneg T s₂) {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {x y : Word (Child b)} (hx : InL x T.verts) (hy : InL y T.verts) :
    dtnMatS T s₁ B x y + -dtnMatS T s₂ B x y =
      sumL T.verts (fun v => (s₁ v + -s₂ v) * (harmS T s₂ B (pt x) v * harmS T s₁ B (pt y) v)) := by
  have h1 : dtnMatS T s₁ B x y = ebilS T s₁ (harmS T s₂ B (pt x)) (harmS T s₁ B (pt y)) := by
    rw [← greenS, pair_harmS_pt hs₂ hB hx (harmS_spec hs₁ hB (pt y)).2]
    rfl
  have h2 : dtnMatS T s₂ B x y = ebilS T s₂ (harmS T s₂ B (pt x)) (harmS T s₁ B (pt y)) := by
    rw [dtnMatS_symm hs₂ hB, ebilS_comm, ← greenS, pair_harmS_pt hs₁ hB hy (harmS_spec hs₂ hB (pt x)).2]
    rfl
  rw [h1, h2]
  unfold ebilS
  rw [neg_add, add_add_add_comm, add_neg_cancel, zero_add, ← sumL_sub]
  exact sumL_congr fun v _ => by rw [right_distrib, neg_mul]

end Shunt

end LocalStar
end
