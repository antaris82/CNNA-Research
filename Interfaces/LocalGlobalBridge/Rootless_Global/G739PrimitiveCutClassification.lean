import Rootless_Global.G733GreenPrimitiveDifference
import LocalStar.Classification

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem r195CutCount_natCast (F : List (OmegaOrientedEdge TreeN.zero)) (e : OmegaOrientedEdge TreeN.zero) :
    advCount F e = natCast (countP (fun f => decide (f = e)) F) := by
  induction F with
  | nil => rfl
  | cons f F ih =>
    change (if f = e then (𝟙 : QStar) else 𝟘) + advCount F e =
      natCast (countP (fun g => decide (g = e)) (f :: F))
    by_cases h : f = e
    · have hb : decide (f = e) = true := decide_eq_true h
      rw [ite_eq_left h, countP, hb, ih] <;> rfl
    · have hb : decide (f = e) = false := by
        cases hh : decide (f = e) with
        | false => rfl
        | true => exact (h (of_decide_eq_true hh)).elim
      rw [ite_eq_right h, countP, hb, zero_add, ih]

theorem r195Cut_eq_iff_counts (a : OmegaNode TreeN.zero) (F G : List (OmegaOrientedEdge TreeN.zero)) :
    (∀ U, omegaFiniteCutTruncation a F U = omegaFiniteCutTruncation a G U) ↔
      ∀ e, advCount F e = advCount G e := by
  constructor
  · intro h e
    have he := congrArg (fun U => omegaEdgeDrop TreeN.zero U e) (h (r189GreenEdgeProbe a e))
    rw [r189GreenEdgeProbe_reads_count, r189GreenEdgeProbe_reads_count] at he
    exact he
  · intro h U
    apply omegaPotential_eq_of_anchor_and_drops _ _ a
    · rw [omegaFiniteCutTruncation_anchor, omegaFiniteCutTruncation_anchor]
    · intro e
      rw [adv_trunc_drop, adv_trunc_drop, h e]

private theorem r195Count_zero_iff (F : List (OmegaOrientedEdge TreeN.zero)) (e : OmegaOrientedEdge TreeN.zero) :
    advCount F e = 𝟘 ↔ ¬ InL e F := by
  have hnonneg : ∀ f : OmegaOrientedEdge TreeN.zero, InL f F → (𝟘 : QStar) ≤ (if f = e then 𝟙 else 𝟘) := by
    intro f _
    by_cases h : f = e
    · rw [ite_eq_left h]
      exact TOField.le_of_lt (TOField.zero_lt_one (K := QStar))
    · rw [ite_eq_right h]
      exact TOField.le_refl _
  constructor
  · intro h he
    have hh := sumL_eq_zero_nonneg hnonneg h e he
    rw [ite_eq_left rfl] at hh
    exact LocalStar.one_ne_zero' hh
  · intro h
    apply sumL_eq_zero
    intro f hf
    have hne : f ≠ e := fun hfe => h (hfe ▸ hf)
    rw [ite_eq_right hne]

private theorem r195Nodup_of_binary_count (F : List (OmegaOrientedEdge TreeN.zero))
    (h : ∀ e, advCount F e = 𝟘 ∨ advCount F e = 𝟙) : NodupL F := by
  induction F with
  | nil => exact trivial
  | cons f F ih =>
    have hn : InL f (f :: F) := Or.inl rfl
    have h1 : advCount (f :: F) f = 𝟙 := (h f).elim
      (fun hz => ((r195Count_zero_iff _ f).mp hz hn).elim) id
    change (if f = f then 𝟙 else 𝟘) + advCount F f = 𝟙 at h1
    rw [ite_eq_left rfl] at h1
    have hz : advCount F f = 𝟘 := by
      apply CRing.add_left_cancel (a := (𝟙 : QStar))
      rw [add_zero]
      exact h1
    refine ⟨(r195Count_zero_iff F f).mp hz, ih ?_⟩
    intro e
    by_cases he : f = e
    · subst e
      exact Or.inl hz
    · have hb := h e
      change ((if f = e then 𝟙 else 𝟘) + advCount F e = 𝟘) ∨
        ((if f = e then 𝟙 else 𝟘) + advCount F e = 𝟙) at hb
      rw [ite_eq_right he, zero_add] at hb
      exact hb

theorem r195Cut_idempotent_iff_nodup (a : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero)) :
    (∀ U, omegaFiniteCutTruncation a F (omegaFiniteCutTruncation a F U) =
      omegaFiniteCutTruncation a F U) ↔ NodupL F := by
  constructor
  · intro h
    apply r195Nodup_of_binary_count F
    intro e
    have he := congrArg (fun U => omegaEdgeDrop TreeN.zero U e) (h (r189GreenEdgeProbe a e))
    rw [adv_trunc_drop a F (omegaFiniteCutTruncation a F (r189GreenEdgeProbe a e)) e] at he
    simp only [r189GreenEdgeProbe_reads_count] at he
    letI : Decidable (advCount F e = 𝟘) := decEqK _ _
    by_cases hz : advCount F e = 𝟘
    · exact Or.inl hz
    · apply Or.inr
      apply mul_left_cancel' hz
      rw [mul_one]
      exact he
  · intro h U
    exact omegaCutProjection_idempotent a F h U

theorem r195Cut_cross_zero_iff_disjoint (a : OmegaNode TreeN.zero) (F G : List (OmegaOrientedEdge TreeN.zero)) :
    (∀ U V H, omegaFiniteCrossEnergy TreeN.zero H (omegaFiniteCutTruncation a F U)
      (omegaFiniteCutTruncation a G V) = 𝟘) ↔ ∀ e, InL e F → ¬ InL e G := by
  constructor
  · intro h e hf hg
    have he := h (r189GreenEdgeProbe a e) (r189GreenEdgeProbe a e) [e]
    unfold omegaFiniteCrossEnergy at he
    rw [sumL_cons, sumL_nil, add_zero, r189GreenEdgeProbe_reads_count, r189GreenEdgeProbe_reads_count] at he
    have hf' : advCount F e ≠ 𝟘 := fun hz => (r195Count_zero_iff F e).mp hz hf
    have hg' : advCount G e ≠ 𝟘 := fun hz => (r195Count_zero_iff G e).mp hz hg
    exact mul_ne_zero' hf' hg' he
  · intro h U V H
    unfold omegaFiniteCrossEnergy
    apply sumL_eq_zero
    intro e _
    letI : Decidable (InL e F) := decidable_of_iff _ (memB_iff e F)
    by_cases he : InL e F
    · rw [adv_trunc_drop a G V e, (r195Count_zero_iff G e).mpr (h e he), zero_mul, mul_zero]
    · rw [adv_trunc_drop a F U e, (r195Count_zero_iff F e).mpr he, zero_mul, zero_mul]

end Rootless
end LocalStar
