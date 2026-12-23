import Herald12Core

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

theorem split {k : TreeN} (hk : L (s k) n) :
    let E := fun t => power (w p Q n t)
    E (s (tick k)) = 𝟘 ∧ E (s (s (tick k))) = 𝟘 ∧
    E (s (s (s (tick k)))) = early ∧ E (tick (s k)) = late := by
  have ha := contacts p Q hk false o
  have hb := contacts p Q hk true o
  dsimp only at ha hb
  simp only [TreeN.add_zero] at ha hb
  dsimp only [power,CNNA.PaperESpace.stream]
  rw [ha.1,ha.2.1,hb.1,hb.2.1,ha.2.2.1,hb.2.2.1,ha.2.2.2,hb.2.2.2]
  have z : dose 𝟘 = 𝟘 := by rw [dose,zero_mul,zero_mul]
  rw [z,zero_add]
  have added {x y a b : F} (h : x = a) (k : y = b) : x+y = a+b := by rw [h,k]
  refine ⟨rfl,rfl,?_,?_⟩
  · have e := added (prices p Q k true).2.2.1 (prices p Q k false).2.2.1
    dsimp only at e
    rw [← left_distrib,← left_distrib,add_comm (deposit true _),sum_deposit,ideal_unit,mul_one] at e
    exact e
  · have e := added (prices p Q k true).2.2.2 (prices p Q k false).2.2.2
    dsimp only at e
    rw [← left_distrib,← left_distrib,add_comm (deposit true _),sum_deposit,ideal_unit,mul_one] at e
    exact e

theorem rows {t : TreeN} (ht : L (s t) (tick n)) :
    power (w p Q n (s t)) = 𝟘 ∨
    (∃ k, L (s k) n ∧ t = s (s (tick k)) ∧ power (w p Q n (s t)) = early) ∨
    (∃ k, L (s k) n ∧ t = s (s (s (tick k))) ∧ power (w p Q n (s t)) = late) := by
  obtain ⟨k,hk⟩ := CNNA.DotActiveDetector.four_cases t
  have hu : L (tick k) t := by
    rcases hk with h|h|h|h
    · rw [h]; exact TreeN.le_refl _
    · rw [h]; exact TreeN.le_succ _
    · rw [h]; exact TreeN.le_trans (TreeN.le_succ _) (TreeN.le_succ _)
    · rw [h]; exact TreeN.le_trans (TreeN.le_succ _)
        (TreeN.le_trans (TreeN.le_succ _) (TreeN.le_succ _))
  have hl : L (s k) n := by
    rcases TreeN.le_or_lt n k with h|h
    · exact False.elim (TreeN.not_lt_of_le (TreeN.le_trans
        (CNNA.DotActiveDetector.tick_mono h) hu) (TreeN.lt_of_succ_le ht))
    exact TreeN.succ_le_of_lt h
  have e := split (p:=p) n hl
  rcases hk with h|h|h|h
  · left; rw [h]; exact e.1
  · left; rw [h]; exact e.2.1
  · right; left; refine ⟨k,hl,h,?_⟩; rw [h]; exact e.2.2.1
  · right; right; refine ⟨k,hl,h,?_⟩; rw [h]; exact e.2.2.2

theorem pointer_time (t : TreeN) :
    elapsed d (pointer d t).1 = t + (pointer d t).2 := by
  induction t with
  | nil => rfl
  | cons h t ih =>
    cases h
    change elapsed d (pointer d (s t)).1 = s t + (pointer d (s t)).2
    generalize hp : pointer d t = v at ih
    rcases v with ⟨j,_|⟨a,b⟩⟩
    · change elapsed d j = t+o at ih
      rw [TreeN.add_zero] at ih
      rw [point_next,hp]
      change s (elapsed d j)+d j = _
      rw [ih]
    · cases a
      change elapsed d j = t + s b at ih
      rw [point_next,hp]
      change elapsed d j = s t + b
      rw [ih,TreeN.succ_add,TreeN.add_succ]

end CNNA.PaperEHerald
