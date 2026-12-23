import Herald12Trace

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperEActivation
open CNNA.PaperECompletion CNNA.PaperEService CNNA.PaperEPadding
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperFOutletLimit CNNA.PaperELimit CNNA.PaperETracking CNNA.PaperEEmpty
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperEAlgorithm
open CNNA.PaperEClock
namespace CNNA.PaperEHerald

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord
local notation "Q" => CNNA.PaperEPrototype.ideal
local notation "L" => TreeN.PathLE
local notation "U" => r173RotationOne
local notation "P" => CNNA.PaperEActivation.price
local notation "elapsed" => CNNA.PaperEPadding.clock
local notation "zN" => TreeZ.ofN
local notation "w" => CNNA.PaperESpace.stream
local notation "G" => ffDRPRecordGain apparatus u
local notation "D" => ffDRPRecordCoordinates

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {p : N} (r : Setup p) (n : TreeN) (d : TreeN → TreeN)

open CNNA.PaperETemporal.GateLedger

def band (y : F) := early < y+y ∧ y+y < P

def margin (e : F) := e+e < early ∧ early+(e+e) < late

private theorem floor {v e y : F} (h : v ≤ y+e) {x : F} (hx : x+(e+e) < v+v) :
    x < y+y := by
  have hh := TreeR.add_le_add h h
  rw [add_add_add_comm] at hh
  have g := TreeR.add_lt_add_right (-(e+e)) (TreeR.lt_of_lt_of_le hx hh)
  rwa [add_assoc,add_assoc (y+y),add_neg_cancel,add_zero,add_zero] at g

theorem classify {v e y : F} (h : v = 𝟘 ∨ v = early ∨ v = late)
    (he : margin e) (hy : Near y v e) : band y ↔ v = early := by
  constructor
  · intro hm
    rcases h with h|h|h
    · rw [h] at hy
      have hh := hy.1
      rw [zero_add] at hh
      exact False.elim (TreeR.lt_irrefl _ (TreeR.lt_trans hm.1
        (TreeR.lt_of_le_of_lt (TreeR.add_le_add hh hh) he.1)))
    · exact h
    · rw [h] at hy
      have hl := TreeR.add_lt_add_right late he.2
      rw [add_right_comm early,level_sum] at hl
      exact False.elim (TreeR.lt_irrefl _ (TreeR.lt_trans hm.2 (floor hy.2 hl)))
  · intro hh
    rw [hh] at hy
    have hu := TreeR.add_lt_add_right early he.1
    rw [add_comm (e+e)] at hu
    have hl := TreeR.add_lt_add_right early he.2
    rw [add_right_comm early,add_comm late,level_sum] at hl
    have ha := TreeR.add_le_add hy.1 hy.1
    rw [add_add_add_comm] at ha
    exact ⟨floor hy.2 hu,TreeR.lt_of_le_of_lt ha hl⟩

theorem robust {t : TreeN} (ht : L t (variableBudget r.a r.b n d))
    {e y : F} (he : margin e) (hy : Near y (level r (runAt r n d t)) e) :
    band y ↔ ∃ k, L (s k) n ∧ t = lead d k := by
  have v := trace r n d ht
  have h : level r (runAt r n d t) = 𝟘 ∨ level r (runAt r n d t) = early ∨
      level r (runAt r n d t) = late := by
    rcases v with h|⟨_,_,_,h⟩|⟨_,_,_,h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    exact Or.inr (Or.inr h)
  rw [classify h he hy]
  constructor
  · intro hh
    rcases v with hz|⟨k,hk,h,_⟩|⟨_,_,_,hl⟩
    · rw [hh] at hz
      have hp := early_pos
      rw [hz] at hp
      exact False.elim (TreeR.lt_irrefl _ hp)
    · exact ⟨k,hk,h⟩
    rw [hh] at hl
    have hp := early_late
    rw [hl] at hp
    exact False.elim (TreeR.lt_irrefl _ hp)
  · rintro ⟨k,hk,rfl⟩
    exact at_lead r n d hk

theorem exact_tag {t : TreeN} (ht : L t (variableBudget r.a r.b n d)) :
    band (level r (runAt r n d t)) ↔ ∃ k, L (s k) n ∧ t = lead d k := by
  have hm : margin 𝟘 := by
    rw [margin,zero_add,add_zero]
    exact ⟨early_pos,early_late⟩
  apply robust r n d ht hm
  rw [Near,add_zero]
  exact ⟨TreeR.le_refl _,TreeR.le_refl _⟩

end CNNA.PaperEHerald
