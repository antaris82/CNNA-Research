import Phase3_0271.DotUnitGain
import Phase3_0271.UniformGain
import Phase3_0271.TrainTail
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperEActivation
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
namespace CNNA.DotActiveDetector
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "two" => TreeN.two
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "Z" => TreeZ.ofN
local notation "U" => r173RotationOne
local notation "D" => ffDRPRecordCoordinates
local notation "g" => apparatus
local notation "P" => CNNA.PaperEActivation.price
local notation "L" => TreeN.PathLE
local notation "ideal" => CNNA.PaperEPrototype.ideal

def unitK : F := ofQ (inv (qGain+qGain))

theorem unitK_valid : 𝟘 < unitK ∧ unitK*P = 𝟙 := by
  have hp := price_pos
  rw [price,site_gain.1,← ofQ_add,← ofQ_zero] at hp
  have hq := TreeR.lt_of_ofQ_lt hp
  constructor
  · rw [unitK,← ofQ_zero]
    exact TreeR.ofQ_lt_ofQ (TOField.inv_pos hq)
  · rw [unitK, price,site_gain.1,← ofQ_add,← ofQ_mul,mul_comm,
      TField.mul_inv_cancel _ (Ne.symm (TOField.ne_of_lt hq)),ofQ_one]

theorem four_cases (t : TreeN) :
    ∃ k, t = tick k ∨ t = s (tick k) ∨ t = s (s (tick k)) ∨ t = s (s (s (tick k))) := by
  induction t with
  | nil => exact ⟨o,Or.inl rfl⟩
  | cons d t ih =>
    cases d
    obtain ⟨k,h⟩ := ih
    rcases h with h|h|h|h
    · exact ⟨k,Or.inr (Or.inl (congrArg s h))⟩
    · exact ⟨k,Or.inr (Or.inr (Or.inl (congrArg s h)))⟩
    · exact ⟨k,Or.inr (Or.inr (Or.inr (congrArg s h)))⟩
    · exact ⟨s k,Or.inl (congrArg s h)⟩

theorem tick_mono {n k : TreeN} (h : L n k) : L (tick n) (tick k) := by
  have addmono {a b c d : TreeN} (ha : L a b) (hb : L c d) : L (a+c) (b+d) :=
    TreeN.le_trans (TreeN.add_le_add_right c ha) (TreeN.add_le_add_left b hb)
  rw [four_rounds,four_rounds]
  exact addmono (addmono h h) (addmono h h)

theorem split_bound (e : Bool) : (ofQ (if e then earlyQ else lateQ) : F) < 𝟙 := by
  rw [← ofQ_one]
  apply ofQ_lt_ofQ
  cases e
  · have h := TOField.lt_add_of_pos_right (x := lateQ) splitQ_pos.1
    rw [add_comm lateQ earlyQ] at h
    rw [splitQ] at h
    exact h
  · have h := TOField.lt_add_of_pos_right (x := earlyQ) splitQ_pos.2
    rw [splitQ] at h
    exact h

theorem token_bound (p : N) (k : TreeN) (i e : Bool) :
    dose (MemoryTrain.channel (token p ideal k (if e then two else s two)) i) < P := by
  have hd := (bounds i ideal k).2
  rw [ideal_unit] at hd
  have hp := TreeR.le_of_lt price_pos
  have h := TreeR.mul_le_mul_of_nonneg_left hp hd
  rw [mul_one] at h
  have hspos : 𝟘 ≤ (ofQ (if e then earlyQ else lateQ) : F) := by
    rw [← ofQ_zero]
    apply ofQ_le_ofQ
    cases e
    · exact TOField.le_of_lt splitQ_pos.2
    · exact TOField.le_of_lt splitQ_pos.1
  have hh := TreeR.mul_le_mul_of_nonneg_left hspos h
  have hs := TreeR.mul_lt_mul_of_pos_left price_pos (split_bound e)
  rw [mul_one,mul_comm P] at hs
  have bound := TreeR.lt_of_le_of_lt hh hs
  have hp' := prices p ideal k i
  dsimp only at hp'
  cases e
  · change TrainLedger.price (token p ideal k (s two)) i < P
    rw [hp'.2.2.2]
    exact bound
  · change TrainLedger.price (token p ideal k two) i < P
    rw [hp'.2.2.1]
    exact bound

theorem head_bound (p : N) (n t : TreeN) (i : Bool) :
    dose (D p g (state p ideal n (s t)) i o) < P := by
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
    exact price_pos
  · have hh := contacts p ideal (TreeN.succ_le_of_lt hkn) i o
    dsimp only at hh
    simp only [TreeN.add_zero] at hh
    rcases h with h|h|h|h
    · rw [h,hh.1,dose,zero_mul,zero_mul]
      exact price_pos
    · rw [h,hh.2.1,dose,zero_mul,zero_mul]
      exact price_pos
    · rw [h,hh.2.2.1]
      exact token_bound p k i true
    · rw [h,← tick_step,hh.2.2.2]
      exact token_bound p k i false

theorem input_bound (p : N) (n t : TreeN) (i : Bool) (a : TreeN) :
    𝟘 ≤ integrate p ideal n i a (s t) + -integrate p ideal n i a t ∧
      integrate p ideal n i a (s t) + -integrate p ideal n i a t < P := by
  change 𝟘 ≤ dose (PacketAge.sample p g (state p ideal n (s t)) i a) + integrate p ideal n i a t +
    -integrate p ideal n i a t ∧
    dose (PacketAge.sample p g (state p ideal n (s t)) i a) + integrate p ideal n i a t +
    -integrate p ideal n i a t < P
  simp only [add_assoc,add_neg_cancel,add_zero]
  constructor
  · apply prod_nonneg
    · exact c109_mul_self_nonneg _
    · exact TreeR.le_of_lt (CNNA.Elastic.sum_pos TreeR.zero_lt_one TreeR.zero_lt_one)
  · rcases TreeN.le_or_lt a t with h|h
    · obtain ⟨k,hk⟩ := TreeN.exists_of_le h
      rw [hk,TreeN.add_comm a,← TreeN.succ_add,CNNA.PaperETrain.delayed_value]
      exact head_bound p n k i
    · have hle := TreeN.succ_le_of_lt h
      obtain ⟨k,hk⟩ := TreeN.exists_of_le hle
      rw [← packet_sample,hk,TreeN.add_comm,quiet,dose,zero_mul,zero_mul]
      exact price_pos

end CNNA.DotActiveDetector
