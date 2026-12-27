import Phase3_0271.D3CutoffRate

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELimit
open CNNA.PaperEWaiting CNNA.PaperEWaiting.ActualCode CNNA.PaperEWaiting.LampCutoff
open CNNA.PaperEWaiting.LampCutoffLimit CNNA.PaperEWaiting.ThresholdPartition
open CNNA.PaperEWaiting.ActualIntervals CNNA.PaperEWaiting.EarlyProfile
open CNNA.PaperEWaiting.ContactCross CNNA.PaperEWaiting.DoseProfile CNNA.PaperEWaiting.ActualCross
open CNNA.PaperELag

namespace CNNA.PaperEWaiting.WaitingBands

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxRecDepth 8192
set_option maxHeartbeats 50000

variable (p : N) (g : FFLateralSite)

theorem excess_cutoff (K G : Quad) (m : TreeN) (hk : 𝟙<eval K) (hg : 𝟙≤eval G)
    (i e : Bool) (k : TreeN) :
    let μ:=cutoff p g K G m hk hg
    ((𝟘<excess i e k ∧ excess i e k<μ) → waiting p g (eval K) (eval G) (excess i e) m k) ∧
    (waiting p g (eval K) (eval G) (excess i e) m k → 𝟘<excess i e k ∧ excess i e k≤μ) := by
  dsimp only
  constructor
  · intro h
    exact ⟨h.1,(lit_iff p g K G m _).1
      (below_cutoff_lit p g K G m hk hg (excessQ i e k) (TreeR.le_of_lt h.1) h.2)⟩
  · intro h
    exact ⟨h.1,lit_le_cutoff p g K G m hk hg (excessQ i e k)
      ((lit_iff p g K G m _).2 h.2)⟩

end CNNA.PaperEWaiting.WaitingBands
