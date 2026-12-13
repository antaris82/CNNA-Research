import Rootless_Global.G294BalancedTailCompletion

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaSelectedAmplitude (b : TreeN) (amplitude : TreeN → QStar) (c : TreeN) : QStar :=
  if TreeN.PathLT c (TreeN.succ b) then amplitude c else 𝟘

theorem omegaSectorScan_first_outside (b : TreeN) :
    ∀ (c : TreeN) (w : Word TreeN),
      ¬ TreeN.PathLT (omegaSectorFirst (c :: w)) b →
      omegaSectorScan b (c :: w) = (false, TreeN.zero) := by
  intro c w
  induction w generalizing c with
  | nil =>
      intro h
      have hh : ¬ TreeN.PathLT c b := h
      rw [omegaSectorScan_exit b c [] hh]
      rfl
  | cons d w ih =>
      intro h
      have hh : ¬ TreeN.PathLT (omegaSectorFirst (d :: w)) b := h
      have ht := ih d hh
      have hf : (omegaSectorScan b (d :: w)).1 = false := by rw [ht]
      rw [omegaSectorScan_frozen b c (d :: w) hf, ht]

theorem omegaBalancedSidePotential_selectedAmplitude
    (b : TreeN) (z : TreeZ) (label : TreeN) (amplitude : TreeN → QStar) :
    omegaBalancedSidePotential b z label (omegaSelectedAmplitude b amplitude) =
      omegaBalancedSidePotential b z label amplitude := by
  funext v
  cases v with
  | spine y => rfl
  | side y d hd w =>
    cases w with
    | nil =>
      change (if y = z ∧ d = label then
        omegaNoteSectorProfile b TreeN.zero (omegaSelectedAmplitude b amplitude TreeN.zero) else 𝟘) =
        (if y = z ∧ d = label then
        omegaNoteSectorProfile b TreeN.zero (amplitude TreeN.zero) else 𝟘)
      rw [omegaNoteSectorProfile_zero, omegaNoteSectorProfile_zero]
    | cons c w =>
      change (if y = z ∧ d = label then
        omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) (c :: w)).2
          (omegaSelectedAmplitude b amplitude (omegaSectorFirst (c :: w))) else 𝟘) =
        (if y = z ∧ d = label then
        omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) (c :: w)).2
          (amplitude (omegaSectorFirst (c :: w))) else 𝟘)
      by_cases hs : TreeN.PathLT (omegaSectorFirst (c :: w)) (TreeN.succ b)
      · unfold omegaSelectedAmplitude
        rw [ite_eq_left hs]
      · rw [omegaSectorScan_first_outside _ c w hs]
        change (if y = z ∧ d = label then
          omegaNoteSectorProfile b TreeN.zero
            (omegaSelectedAmplitude b amplitude (omegaSectorFirst (c :: w))) else 𝟘) =
          (if y = z ∧ d = label then
          omegaNoteSectorProfile b TreeN.zero (amplitude (omegaSectorFirst (c :: w))) else 𝟘)
        rw [omegaNoteSectorProfile_zero, omegaNoteSectorProfile_zero]

theorem omegaSelectedAmplitude_square_bound
    (b : TreeN) (amplitude : TreeN → QStar) (B : QStar)
    (hBn : 𝟘 ≤ B)
    (hB : ∀ c, TreeN.PathLT c (TreeN.succ b) → amplitude c * amplitude c ≤ B) :
    ∀ c, omegaSelectedAmplitude b amplitude c * omegaSelectedAmplitude b amplitude c ≤ B := by
  intro c
  unfold omegaSelectedAmplitude
  by_cases h : TreeN.PathLT c (TreeN.succ b)
  · rw [ite_eq_left h]
    exact hB c h
  · rw [ite_eq_right h, zero_mul]
    exact hBn

theorem omegaBalancedSide_tail_selected_bound
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : TreeN → QStar) (B : QStar) (hBn : 𝟘 ≤ B)
    (hB : ∀ c, TreeN.PathLT c (TreeN.succ (TreeN.succ b)) →
      amplitude c * amplitude c ≤ B) :
    OmegaPrimitiveCutTailMod (omegaBalancedSidePotential (TreeN.succ b) z label amplitude)
      (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl [])
        (TreeN.succ (TreeN.succ b)))
      (omegaBalancedSideTailModulus b z label hl B) := by
  have ht := omegaBalancedSide_tail_modulus b z label hl
    (omegaSelectedAmplitude (TreeN.succ b) amplitude) B
    (omegaSelectedAmplitude_square_bound (TreeN.succ b) amplitude B hBn hB)
  rw [omegaBalancedSidePotential_selectedAmplitude] at ht
  exact ht

def omegaSelectedAmplitudeSquareSum (b : TreeN) (amplitude : TreeN → QStar) : QStar :=
  sumL (Child.enum (TreeN.succ b)) (fun c => amplitude c.idx * amplitude c.idx)

theorem omegaSelectedAmplitudeSquareSum_nonneg (b : TreeN) (amplitude : TreeN → QStar) :
    𝟘 ≤ omegaSelectedAmplitudeSquareSum b amplitude := by
  unfold omegaSelectedAmplitudeSquareSum
  apply sumL_nonneg
  intro c _
  exact mul_self_nonneg (amplitude c.idx)

theorem omegaNonnegativeSummand_le_sum {α : Type} (L : List α) (f : α → QStar)
    (hf : ∀ x, 𝟘 ≤ f x) (x : α) (hx : InL x L) : f x ≤ sumL L f := by
  induction L with
  | nil => cases hx
  | cons a L ih =>
      change f x ≤ f a + sumL L f
      cases hx with
      | inl he =>
          cases he
          exact le_add_of_nonneg_right (sumL_nonneg (fun q _ => hf q))
      | inr he =>
          exact le_trans (ih he) (by
            rw [add_comm]
            exact le_add_of_nonneg_right (hf a))

theorem omegaSelectedAmplitudeSquareSum_bound (b : TreeN) (amplitude : TreeN → QStar)
    (c : TreeN) (hc : TreeN.PathLT c (TreeN.succ b)) :
    amplitude c * amplitude c ≤ omegaSelectedAmplitudeSquareSum b amplitude := by
  let d : Child (TreeN.succ b) := ⟨c, hc⟩
  have h := omegaNonnegativeSummand_le_sum (Child.enum (TreeN.succ b))
    (fun i => amplitude i.idx * amplitude i.idx)
    (fun i => mul_self_nonneg (amplitude i.idx)) d (Child.mem_enum _ d)
  exact h

theorem omegaBalancedSide_tail_derived_bound
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : TreeN → QStar) :
    OmegaPrimitiveCutTailMod (omegaBalancedSidePotential (TreeN.succ b) z label amplitude)
      (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl [])
        (TreeN.succ (TreeN.succ b)))
      (omegaBalancedSideTailModulus b z label hl
        (omegaSelectedAmplitudeSquareSum (TreeN.succ b) amplitude)) := by
  exact omegaBalancedSide_tail_selected_bound b z label hl amplitude
    (omegaSelectedAmplitudeSquareSum (TreeN.succ b) amplitude)
    (omegaSelectedAmplitudeSquareSum_nonneg _ amplitude)
    (omegaSelectedAmplitudeSquareSum_bound _ amplitude)

def omegaBalancedSideDerivedCut (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar) :
    OmegaCertifiedCut (omegaBalancedSidePotential (TreeN.succ b) z label amplitude) where
  cuts := omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl [])
    (TreeN.succ (TreeN.succ b))
  nodup := omegaSectorEdgeCut_nodup _ _ _
  nested := omegaSectorEdgeCut_nested _ _ _
  modulus := omegaBalancedSideTailModulus b z label hl
    (omegaSelectedAmplitudeSquareSum (TreeN.succ b) amplitude)
  tail := omegaBalancedSide_tail_derived_bound b z label hl amplitude

end Rootless
end LocalStar
