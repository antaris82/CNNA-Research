import Phase3_0267.WindowLossBridge

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperETemporal.GateLedger CNNA.PaperELimit.LossRatio
namespace CNNA.PaperELimit.WindowRiskBound

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "child" => Child (r248Arity o)
local notation "L" => TreeN.PathLE

private theorem tally_mono (f g : Gate → Bool) (gs : List Gate)
    (h : ∀ a, a ∈ gs → f a = true → g a = true) :
    L (tally f gs) (tally g gs) := by
  induction gs with
  | nil => exact TreeN.le_refl _
  | cons a gs ih =>
    rw [tally,tally]
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have hb : L (bit (f a)) (bit (g a)) := by
      cases hf : f a with
      | false => exact TreeN.zero_le _
      | true =>
        rw [h a (List.mem_cons_self ..) hf]
        exact TreeN.le_refl _
    exact TreeN.le_trans (TreeN.add_le_add_right _ hb) (TreeN.add_le_add_left _ ht)

theorem signal_risk (j : child) (t : TreeN → F) (gs : List Gate)
    (eA eB wA wB : F) (hw : ∀ g, g ∈ gs → InWindow g t eA eB wA wB)
    (risk : Gate → Bool) (hc : ∀ g, g ∈ gs → g.a ≠ g.b →
      Near (t g.a) (t g.b) ((eA+wA)+(eB+wB)) → risk g = true) :
    L (tally signals gs) (tally risk gs) := by
  apply tally_mono
  intro g hm hs
  have hp := tight_pair j g t eA eB wA wB (hw g hm) hs
  exact hc g hm hp.1 hp.2

theorem corrected_risk_bound (j : child) (t : TreeN → F) (gs : List Gate)
    (eA eB wA wB a b e f : F)
    (hw : ∀ g, g ∈ gs → InWindow g t eA eB wA wB)
    (risk : Gate → Bool) (hc : ∀ g, g ∈ gs → g.a ≠ g.b →
      Near (t g.a) (t g.b) ((eA+wA)+(eB+wB)) → risk g = true)
    (hk : 𝟘 ≤ slope a e * slope b f) :
    corrected a b e f gs ≤ (slope a e * slope b f) * asReal (tally risk gs) := by
  rw [pair_factor]
  exact TreeR.mul_le_mul_of_nonneg_left hk
    (TreeR.ofQ_le_ofQ (natCast_le (signal_risk j t gs eA eB wA wB hw risk hc)))

end CNNA.PaperELimit.WindowRiskBound
