import Phase3_0271.DotTrainGain

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperEActivation CNNA.DotActiveDetector
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperFOutletLimit CNNA.PaperELimit
namespace CNNA.PaperETracking

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "two" => TreeN.two
local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "D" => ffDRPRecordCoordinates
local notation "g" => apparatus
local notation "P" => CNNA.PaperEActivation.price
local notation "L" => TreeN.PathLE
local notation "ideal" => CNNA.PaperEPrototype.ideal

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def ceiling (q : C) := P*(ofQ lateQ*capacity q)

theorem ceiling_nonneg (q : C) : 𝟘 ≤ ceiling q := by
  have hc := TreeR.le_trans (bounds false q o).1 (bounds false q o).2
  have hl := ofQ_lt_ofQ splitQ_pos.2
  rw [ofQ_zero] at hl
  exact prod_nonneg (TreeR.le_of_lt price_pos) (prod_nonneg (TreeR.le_of_lt hl) hc)

theorem ceiling_ideal : ceiling ideal = P*ofQ lateQ := by
  rw [ceiling,ideal_unit,mul_one]

theorem ceiling_lt : ceiling ideal < P := by
  have h := TreeR.mul_lt_mul_of_pos_left price_pos (split_bound false)
  rw [mul_one] at h
  rw [ceiling_ideal]
  exact h

theorem ceiling_limit {x : TreeN → C} (h : tends x ideal) :
    ConvergesTo (fun j => ceiling (x j)) (ceiling ideal) :=
  TreeR.converges_mul (omegaRealConverges_constant P)
    (TreeR.converges_mul (omegaRealConverges_constant (ofQ lateQ)) (cap_limit h))

theorem below_eventually {x : TreeN → F} {a b : F} (h : ConvergesTo x a) (hu : a < b) :
    ∃ j, ∀ k, L j k → x k < b := by
  have ht := TreeR.converges_add (omegaRealConverges_constant b) (TreeR.converges_neg h)
  have he := TreeR.add_lt_add_right (-a) hu
  rw [add_neg_cancel] at he
  obtain ⟨j,hj⟩ := positive_eventually ht he
  refine ⟨j,fun k hk => ?_⟩
  have hl := TreeR.add_lt_add_right (x k) (hj k hk)
  rw [zero_add,add_assoc,neg_add_cancel,add_zero] at hl
  exact hl

private theorem token_ceiling (p : N) (q : C) (k : TreeN) (i e : Bool) :
    dose (MemoryTrain.channel (token p q k (if e then two else s two)) i) ≤ ceiling q := by
  have hl := ofQ_lt_ofQ splitQ_pos.2
  rw [ofQ_zero] at hl
  have hq : ofQ earlyQ ≤ ofQ lateQ := by
    obtain ⟨hlow,hneg,_⟩ := site_bounds
    rw [site_c] at hlow hneg
    have hu := TreeR.neg_le_neg (TreeR.le_of_lt hlow)
    have hz := TreeR.neg_le_neg (TreeR.le_of_lt hneg)
    rw [neg_neg] at hu
    rw [neg_zero] at hz
    have sq {x : F} (h : 𝟘 ≤ x) (t : x ≤ 𝟙) : x*x ≤ 𝟙 := by
      have hh := TreeR.mul_le_mul_of_nonneg_left h t
      rw [mul_one] at hh
      exact TreeR.le_trans hh t
    have hb := sq hz hu
    rw [neg_mul,mul_neg,neg_neg] at hb
    have h := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hl) (sq (c109_mul_self_nonneg _) hb)
    rw [mul_one,mul_comm] at h
    rw [earlyQ,cFourth,ofQ_mul,ofQ_mul,ofQ_mul]
    exact h
  have hp := TreeR.le_of_lt price_pos
  have hd := bounds i q k
  have hb := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hl)
    (TreeR.mul_le_mul_of_nonneg_left hp hd.2)
  rw [mul_left_comm (ofQ lateQ) P (capacity q)] at hb
  have ht := prices p q k i
  dsimp only at ht
  cases e
  · change TrainLedger.price (token p q k (s two)) i ≤ ceiling q
    rw [ht.2.2.2]
    exact hb
  · change TrainLedger.price (token p q k two) i ≤ ceiling q
    rw [ht.2.2.1]
    have hr := TreeR.mul_le_mul_of_nonneg_left (prod_nonneg hp hd.1) hq
    rw [mul_comm _ (ofQ earlyQ),mul_comm _ (ofQ lateQ)] at hr
    exact TreeR.le_trans hr hb

private theorem head_ceiling (p : N) (q : C) (n t : TreeN) (i : Bool) :
    dose (D p g (state p q n (s t)) i o) ≤ ceiling q := by
  obtain ⟨k,h⟩ := four_cases t
  rcases TreeN.le_or_lt n k with hnk|hkn
  · have hl : L (tick n) t := by
      have hm := tick_mono hnk
      rcases h with h|h|h|h
      · rw [h]; exact hm
      · rw [h]; exact TreeN.le_trans hm (TreeN.le_succ _)
      · rw [h]; exact TreeN.le_trans hm (TreeN.le_trans (TreeN.le_succ _) (TreeN.le_succ _))
      · rw [h]; exact TreeN.le_trans hm (TreeN.le_trans (TreeN.le_succ _) (TreeN.le_trans (TreeN.le_succ _) (TreeN.le_succ _)))
    obtain ⟨a,ha⟩ := TreeN.exists_of_le hl
    rw [ha,after_zero,dose,zero_mul,zero_mul]
    exact ceiling_nonneg q
  · have hh := contacts p q (TreeN.succ_le_of_lt hkn) i o
    dsimp only at hh
    simp only [TreeN.add_zero] at hh
    rcases h with h|h|h|h
    · rw [h,hh.1,dose,zero_mul,zero_mul]
      exact ceiling_nonneg q
    · rw [h,hh.2.1,dose,zero_mul,zero_mul]
      exact ceiling_nonneg q
    · rw [h,hh.2.2.1]
      exact token_ceiling p q k i true
    · rw [h,← tick_step,hh.2.2.2]
      exact token_ceiling p q k i false

theorem drive_window {p : N} {c : Site} {q : C} {n a : TreeN} {W : H p → H p}
    {z : TreeZ} {i : Bool} (hc : Captures p c q n W z i a) :
    let Y := CNNA.PaperEActivation.drive p c W (launchAt p c q n z) i
    Y o = 𝟘 ∧ ∀ t, Y t ≤ Y (s t) ∧ Y (s t) ≤ Y t + ceiling q := by
  have he : CNNA.PaperEActivation.drive p c W (launchAt p c q n z) i = integrate p q n i a :=
    funext (current_bank hc)
  dsimp only
  rw [he]
  refine ⟨rfl,fun t => ?_⟩
  let d := dose (PacketAge.sample p g (state p q n (s t)) i a)
  have hl : 𝟘 ≤ d := prod_nonneg (c109_mul_self_nonneg _)
    (TreeR.le_of_lt (CNNA.Elastic.sum_pos TreeR.zero_lt_one TreeR.zero_lt_one))
  have hu : d ≤ ceiling q := by
    unfold d
    rcases TreeN.le_or_lt a t with h|h
    · obtain ⟨k,hk⟩ := TreeN.exists_of_le h
      rw [hk,TreeN.add_comm a,← TreeN.succ_add,CNNA.PaperETrain.delayed_value]
      exact head_ceiling p q n k i
    · obtain ⟨k,hk⟩ := TreeN.exists_of_le (TreeN.succ_le_of_lt h)
      rw [← packet_sample,hk,TreeN.add_comm,quiet,dose,zero_mul,zero_mul]
      exact ceiling_nonneg q
  let y := integrate p q n i a t
  change y ≤ d+y ∧ d+y ≤ y + ceiling q
  have h := TreeR.add_le_add_right y hl
  rw [zero_add] at h
  rw [add_comm y (ceiling q)]
  exact ⟨h,TreeR.add_le_add_right y hu⟩

end CNNA.PaperETracking
