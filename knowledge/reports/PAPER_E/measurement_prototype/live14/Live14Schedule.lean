import Live14Delay
import Link13Experiment
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront (travel)
open CNNA.PaperEWindow CNNA.PaperEPrototype CNNA.PaperESource CNNA.PaperETrigger
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperELimit
open CNNA.SixArm (inlet tape bank Site)
open CNNA.PaperESync (prior prior_succ)
open CNNA.PaperELagCoding (cut)
open CNNA.PaperELink
namespace CNNA.PaperELive
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "V" => ffDRPPhaseReady
local notation "R" => ffDRPPhaseRecord
local notation "L" => TreeN.PathLE
local notation "lt" => TreeN.PathLT
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "A" => omegaHaarCompletion_add
local notation "W" => omegaHaarCompletion_scale
local notation "X" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "Y" => ffRecordForeign apparatus u
local notation "U" => r173RotationOne
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 640000
set_option maxRecDepth 8192

open CNNA.PaperEPilot
open CNNA.PaperETrigger.Live (readFlag forced clean flagAt IsFlag bench identity_run)
open CNNA.PaperESync (Accepted)
open CNNA.PaperEClock (Setup period span span_eq paced adjust fixed_span coverage Scheduled)
open CNNA.PaperEHerald (lead distance ordinal aligned)
open CNNA.PaperEPadding (gaps)
local notation "four" => s (s (s u))
local notation "fiveN" => CNNA.PaperEPrototype.five
local notation "Mx" => TreeN.maxN
open CNNA.PaperEHerald (tailAt)
open CNNA.PaperEPadding (mode clock_mono)
open CNNA.PaperERadar (emitted emptySlots)
local notation "two" => TreeN.two
local notation "block" => CNNA.PaperETrain.tick
local notation "elapsed" => CNNA.PaperEPadding.clock
local notation "ZC" => ((𝟘,𝟘) : C)
local notation "wave" => CNNA.PaperESpace.stream

theorem tail_date (a : TreeN → TreeN) (b k : TreeN) :
    tailAt (plan a b) k = elapsed (plan a b) (block k)+s (s (s b)) := by
  have hh := CNNA.PaperEClock.last_only (CNNA.PaperEClock.slack (gaps b) (rate a b)) k
  have h : plan a b (s (s (block k))) = b := by
    rw [plan,paced,hh.2.2.1,(CNNA.PaperEPadding.pattern b k).2.2.1,TreeN.add_zero]
  change s (lead (plan a b) k) + plan a b (s (s (block k))) = _
  rw [h,leading]
  simp only [TreeN.add_succ,TreeN.succ_add]

theorem lead_date (a : TreeN → TreeN) (b k : TreeN) :
    lead (plan a b) k = elapsed (plan a b) (block k)+s u := by
  rw [leading,show u = s o from rfl,TreeN.add_succ,TreeN.add_succ,TreeN.add_zero]

theorem distinct (d : TreeN → TreeN) (k l : TreeN) : lead d k ≠ tailAt d l := by
  intro he
  have hh := CNNA.PaperEPadding.point_end d (s (s (block k)))
  rw [show elapsed d (s (s (block k))) = elapsed d (s (s (s (block l)))) from he,
    CNNA.PaperEPadding.point_end] at hh
  have hz : s (block l) = block k := (List.cons.inj (List.cons.inj (congrArg Prod.fst hh)).2).2
  rcases TreeN.le_or_lt k l with h|h
  · have hb := CNNA.DotActiveDetector.tick_mono h
    rw [← hz] at hb
    exact TreeN.lt_irrefl _ (TreeN.lt_of_succ_le hb)
  have hb := CNNA.DotActiveDetector.tick_mono (TreeN.succ_le_of_lt h)
  rw [← hz] at hb
  exact TreeN.lt_irrefl (s (block l)) (TreeN.lt_of_succ_le
    (TreeN.le_trans (TreeN.le_trans (TreeN.le_succ _) (TreeN.le_succ _)) hb))

structure Fires (a : TreeN → TreeN) (b n δ : TreeN) (f : TreeN → C) : Prop where
  rise : ∀ k, L (s k) n → f (δ+elapsed (plan a b) (block k)) = turn ideal k
  only : ∀ t, f t = ZC ∨ ∃ k, L (s k) n ∧ t = δ+elapsed (plan a b) (block k)

variable {a : TreeN → TreeN} {b n δ : TreeN} {f : TreeN → C} (h : Fires a b n δ f)
include h

theorem delayed {j : TreeN} (hj : L j (s (s b))) (t : TreeN) :
    line b f t j = ZC ∨ ∃ k, L (s k) n ∧ t = δ+(elapsed (plan a b) (block k)+s j) := by
  rcases past b f (t:=t) hj with he|⟨v,hv,he⟩
  · exact Or.inl he
  rcases h.only v with hn|⟨k,hk,hv'⟩
  · exact Or.inl (he.trans hn)
  exact Or.inr ⟨k,hk,by rw [hv,hv',TreeN.add_assoc]⟩

theorem startup_dark (p : N) (t : TreeN) (ht : lt t δ) : out p b f t = ZC := by
  have dark {j : TreeN} (hj : L j (s (s b))) : line b f t j = ZC := by
    rcases delayed h hj t with he|⟨k,_,he⟩
    · exact he
    exact False.elim (TreeN.not_lt_of_le (show L δ t from by rw [he];exact TreeN.le_add _ _) ht)
  exact dark_mix b p _ (dark (TreeN.PathLE.succ_le _ _ (TreeN.zero_le _))) (dark (TreeN.le_refl _))

theorem early_line (t : TreeN) : line b f (δ+t) u = ZC ∨
    ∃ k, L (s k) n ∧ t = lead (plan a b) k := by
  rcases delayed h (show L u (s (s b)) from TreeN.PathLE.succ_le _ _ (TreeN.zero_le _)) (δ+t)
      with he|⟨k,hk,he⟩
  · exact Or.inl he
  exact Or.inr ⟨k,hk,(TreeN.add_left_cancel he).trans (lead_date _ _ _).symm⟩

theorem late_line (t : TreeN) : line b f (δ+t) (s (s b)) = ZC ∨
    ∃ k, L (s k) n ∧ t = tailAt (plan a b) k := by
  rcases delayed h (TreeN.le_refl _) (δ+t) with he|⟨k,hk,he⟩
  · exact Or.inl he
  exact Or.inr ⟨k,hk,(TreeN.add_left_cancel he).trans (tail_date _ _ _).symm⟩

end CNNA.PaperELive
