import Herald12Field
import Herald12Rows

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

theorem use_row {j : TreeN} (hj : L (s j) (tick n)) :
    sourceCell r (runAt r n d (elapsed d j)) = w p Q n (s j) := by
  have he : L (s (elapsed d j)) (elapsed d (tick n)) :=
    TreeN.le_trans (TreeN.le_add (s (elapsed d j)) (d j)) (clock_mono d hj)
  rw [reading r n d he,at_tick]

theorem at_lead {k : TreeN} (hk : L (s k) n) :
    level r (runAt r n d (lead d k)) = early := by
  have h : L (s (s (s (tick k)))) (tick n) :=
    TreeN.le_trans (TreeN.le_succ _) (CNNA.DotActiveDetector.tick_mono hk)
  change power (sourceCell r _) = _
  rw [lead,use_row r n d h]
  exact (split (p:=p) n hk).2.2.1

theorem at_tail {k : TreeN} (hk : L (s k) n) :
    level r (runAt r n d (tailAt d k)) = late := by
  have h : L (s (s (s (s (tick k))))) (tick n) :=
    CNNA.DotActiveDetector.tick_mono hk
  change power (sourceCell r _) = _
  rw [tailAt,use_row r n d h]
  exact (split (p:=p) n hk).2.2.2

theorem trace {t : TreeN} (ht : L t (variableBudget r.a r.b n d)) :
    level r (runAt r n d t) = 𝟘 ∨
    (∃ k, L (s k) n ∧ t = lead d k ∧ level r (runAt r n d t) = early) ∨
    (∃ k, L (s k) n ∧ t = tailAt d k ∧ level r (runAt r n d t) = late) := by
  rcases TreeN.le_or_lt (elapsed d (tick n)) t with he|he
  · exact Or.inl (after r n d ht he)
  have hc : level r (runAt r n d t) = power (paddedStream d (w p Q n) (s t)) :=
    congrArg power (reading r n d (TreeN.succ_le_of_lt he))
  rw [hc]
  have hh := pointer_time d t
  generalize hp : pointer d t = v at hh
  rcases v with ⟨j,_|⟨a,b⟩⟩
  ·
    change elapsed d j = t+o at hh
    rw [TreeN.add_zero] at hh
    have hj : L (s j) (tick n) := by
      rcases TreeN.le_or_lt (tick n) j with h|h
      · have ho := clock_mono d h
        rw [hh] at ho
        exact False.elim (TreeN.not_lt_of_le ho he)
      exact TreeN.succ_le_of_lt h
    rw [← hh,at_tick]
    rcases rows (p:=p) n hj with h|⟨k,hk,hj,e⟩|⟨k,hk,hj,e⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨k,hk,congrArg (elapsed d) hj,e⟩)
    exact Or.inr (Or.inr ⟨k,hk,congrArg (elapsed d) hj,e⟩)
  · left
    change power (paddedStream d (w p Q n) (UnitChild.only::t)) = _
    rw [paddedStream,hp]
    change dose 𝟘 + dose 𝟘 = 𝟘
    rw [dose,zero_mul,zero_mul,zero_add]

end CNNA.PaperEHerald
