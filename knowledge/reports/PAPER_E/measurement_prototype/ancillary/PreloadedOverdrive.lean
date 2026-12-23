import PreloadedDRP

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperEActivation CNNA.DotActiveDetector
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperFOutletLimit CNNA.PaperELimit
open CNNA.PaperETracking CNNA.DotSameInstrumentMix
namespace CNNA.PaperEAncillary

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "two" => TreeN.two
local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => CNNA.PaperEActivation.price
local notation "L" => TreeN.PathLE
local notation "ideal" => CNNA.PaperEPrototype.ideal

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
local notation "Z" => TreeZ.ofN
local notation "U" => r173RotationOne
local notation "Y" => CNNA.PaperEActivation.drive
local notation "num" => (TreeR.natR : TreeN → F)

variable {p : N} {c : Site} {W T R : H p → H p}
  {q : C} {n a b : TreeN} {z j k : TreeZ} {i : Bool} (g : FFLateralSite) {K : F}
local notation "J" => c109Half
local notation "V" => recordStep p c T j k
local notation "four" => (((𝟙 : F)+𝟙)+(𝟙+𝟙))
variable {xs : Bool → List (H p)}

private theorem slots {hs : List (H p)} (hx : liveTape p g hs) (K : F)
    (y : TreeN → F) (t : TreeN) :
    mass p g (tape p g K y hs t) ≤ num t + mass p g hs := by
  induction t with
  | nil =>
    change mass p g hs ≤ (𝟘:F)+mass p g hs
    rw [zero_add]
    exact TreeR.le_refl _
  | cons d t ih =>
    cases d
    rw [show (UnitChild.only :: t : TreeN) = s t from rfl, tape_update g hx,
      CNNA.PaperELag.next_num,add_comm (num t),add_assoc]
    exact TreeR.add_le_add (yield_le_one _) ih

private theorem threshold (hq : four < J * capacity q) (offset : F) :
    ∃ h, ∀ n, L h n → num (tick n) + offset ≤ acc i q n := by
  have hp := TreeR.add_lt_add_right (-four) hq
  rw [add_neg_cancel] at hp
  let b := reciprocal*capacity q + reciprocal*capacity q
  obtain ⟨h,hh⟩ := CNNA.PaperELag.absorb hp (offset+b)
  refine ⟨h,fun n hn => ?_⟩
  have he : num (tick n) = num n * four := by
    rw [four_rounds,TreeR.natR_add,TreeR.natR_add,left_distrib,left_distrib,mul_one]
  have hl := hh n hn
  rw [left_distrib,mul_neg,← he] at hl
  have hm := TreeR.add_le_add_left (num (tick n)) hl
  rw [add_left_comm _ (num n * _),add_neg_cancel,add_zero] at hm
  let x := CNNA.PaperEPrototype.increment i q (turn q n)
  have hc : -x ≤ b := (potential_change i q n).2
  have hs := TreeR.le_trans (TreeR.add_le_add_left (num (tick n))
    (TreeR.add_le_add_left offset hc)) hm
  have hr := TreeR.add_le_add_right x hs
  rw [← add_assoc (num (tick n)) offset (-x),add_assoc _ (-x),neg_add_cancel,add_zero] at hr
  rw [CNNA.PaperEPrototype.endpoints,halfMeasure,mul_assoc]
  exact hr

def lastTick (b a : TreeN) := s (s (s (tick b))) + a

private theorem excess {l m x : F} (hm : m ≤ l) (hx : (l+𝟙)+𝟙 ≤ x)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) :
    𝟙 ≤ K*(P*x + -((m+𝟙)*P)) := by
  have hr := TreeR.le_trans (TreeR.add_le_add_right (𝟙:F)
    (TreeR.add_le_add_right (𝟙:F) hm)) hx
  have hp := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt price_pos) hr
  rw [left_distrib,mul_one,mul_comm P (m+𝟙)] at hp
  have h := TreeR.add_le_add_right (-((m+𝟙)*P)) hp
  rw [add_right_comm,add_neg_cancel,zero_add] at h
  exact TreeR.le_trans hg (TreeR.mul_le_mul_of_nonneg_left hk h)

theorem eventual_full (hh : Native p c U U T R) (hx : liveTape p g (xs i))
    (hq : four < J * capacity q) (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (a : TreeN) :
    ∃ h, ∀ b, L h b → ∀ {n z j k}, L (s b) n →
      Captures p c q n (recordStep p c T j k) z i a →
      ∀ r : TreeN, let v := observe p c g (recordStep p c T j k) K q n z xs (s (lastTick b a)) r
                   face p g v i = ffDRPPhaseRecord p g (s o) := by
  let m₀ := mass p g (xs i)
  obtain ⟨h,hth⟩ := threshold (i:=i) hq (num a + m₀ + 𝟙 + 𝟙)
  refine ⟨h,?_⟩
  intro b hb n z j k hl hc r
  let t := lastTick b a
  let W := recordStep p c T j k
  let y := Y p c W (launchAt p c q n z) i
  have hs : s t = tick (s b)+a := by rw [tick_step,TreeN.succ_add]; rfl
  have he : y (s t) = P * acc i q (s b) := by
    unfold y W CNNA.PaperEActivation.drive
    rw [hs,current_bank hc,CNNA.PaperETrain.delay,settled p q hl]
    rfl
  have hm : num t + m₀ + 𝟙 + 𝟙 ≤ acc i q (s b) := by
    have hu := hth (s b) (TreeN.le_trans hb (TreeN.le_succ b))
    rw [← add_assoc,← add_assoc,← add_assoc,← TreeR.natR_add,← hs] at hu
    have hn : num t ≤ num (s t) := ofQ_le_ofQ (TOField.natCast_le (TreeN.le_succ _))
    exact TreeR.le_trans (TreeR.add_le_add_right _ (TreeR.add_le_add_right _
      (TreeR.add_le_add_right _ hn))) hu
  rw [replay g hh]
  change fresh p g P K (y (s t)) (tape p g K y (xs i) t) = _
  rw [CNNA.PaperEActivation.fresh,he]
  exact contact_fire p g K _ (excess (slots g hx K y t) hm hk hg)

end CNNA.PaperEAncillary
