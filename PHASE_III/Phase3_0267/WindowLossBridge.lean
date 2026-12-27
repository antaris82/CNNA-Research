import Phase3_0267.LossRatio

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperETemporal.GateLedger CNNA.PaperELimit.LossRatio
namespace CNNA.PaperELimit.WindowLossBridge

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "child" => Child (r248Arity o)

theorem window_loss_exclusion (j : child) (t : TreeN → F)
    (gs : List Gate) (eA eB wA wB a b e f : F)
    (ht : Separated t ((eA+wA)+(eB+wB)))
    (hw : ∀ g, g ∈ gs → InWindow g t eA eB wA wB) :
    corrected a b e f gs = 𝟘 := by
  rw [pair_factor, (gated_counts j t gs eA eB wA wB ht hw).1]
  change _ * ofQ (𝟘 : QStar) = 𝟘
  rw [ofQ_zero, mul_zero]

theorem calibrated_budget (j : child) (step : F) (gs : List Gate)
    (eA eB wA wB a b e f : F) (hp : 𝟘 < step)
    (hr : (eA+wA)+(eB+wB) < step)
    (hw : ∀ g, g ∈ gs →
      InWindow g (MemoryDuration.elapsed step) eA eB wA wB) :
    tally signals gs = o ∧
    TreeN.PathLE (tally observed gs) (tally background gs) ∧
    corrected a b e f gs = 𝟘 := by
  have ht := clock_separation step ((eA+wA)+(eB+wB)) hp hr
  exact ⟨(gated_counts j _ gs eA eB wA wB ht hw).1,
    (gated_counts j _ gs eA eB wA wB ht hw).2,
    window_loss_exclusion j _ gs eA eB wA wB a b e f ht hw⟩

def silentAdded : Gate :=
  ⟨o,o,false,false,false,false,true,true⟩

theorem added_without_signal :
    signals silentAdded = false ∧ observed silentAdded = true ∧
    added silentAdded = true ∧ background silentAdded = true := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end CNNA.PaperELimit.WindowLossBridge
