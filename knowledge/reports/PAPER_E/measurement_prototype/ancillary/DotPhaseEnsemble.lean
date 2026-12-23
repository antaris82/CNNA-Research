import DotSameInstrumentMix

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEPrototype CNNA.PaperELag CNNA.PaperEPrototype.ReturnStep
open CNNA.DotSameInstrumentMix
namespace CNNA.DotPhaseEnsemble

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "C" => r173RotationCoord
local notation "num" => (TreeR.natR : TreeN → F)

theorem shift_average {f : TreeN → F} (h : Bdd f) (j n : TreeN) (hn : TreeN.PathLT o n) :
    Tiny (average (fun i => f (j+i)) n + -average f n) (ofQ (Wired.binv n)*num j) := by
  let d : F := ofQ (Wired.binv n)
  have hd : 𝟘 ≤ d := by
    unfold d
    rw [← ofQ_zero]
    exact ofQ_le_ofQ (Wired.binv_nonneg hn)
  have hb := boundary h j n
  unfold Tiny at hb ⊢
  rcases hb with ⟨hl,hu⟩
  have ha := TreeR.mul_le_mul_of_nonneg_left hd hl
  have hz := TreeR.mul_le_mul_of_nonneg_left hd hu
  rw [left_distrib,mul_neg,mul_neg] at ha
  rw [left_distrib,mul_neg] at hz
  exact ⟨ha,hz⟩

theorem capacity_turn (q : C) (n : TreeN) : capacity (turn q n) = capacity q := by
  unfold capacity
  rw [turn_norm]

theorem dim_turn {K : F} {q : C} (h : Dim K q) (n : TreeN) : Dim K (turn q n) := by
  unfold Dim at h ⊢
  rw [capacity_turn]
  exact h

theorem dim_phase_window {K : F} {q : C} (h : Dim K q) (read : C → F)
    (bounds : ∀ q', Dim K q' → 𝟘 ≤ read q' ∧ read q' ≤ 𝟙)
    (j n : TreeN) (hn : TreeN.PathLT o n) :
    (∀ i, Dim K (turn q i)) ∧
    Tiny (average (fun i => read (turn q (j+i))) n + -average (fun i => read (turn q i)) n)
      (ofQ (Wired.binv n)*num j) := by
  refine ⟨dim_turn h,?_⟩
  exact shift_average (f:=fun i => read (turn q i)) (fun i => bounds _ (dim_turn h i)) j n hn

end CNNA.DotPhaseEnsemble
