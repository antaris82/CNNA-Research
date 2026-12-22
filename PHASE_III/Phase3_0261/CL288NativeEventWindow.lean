import Phase3_0261.CL288NativeBeatDenominator
import Phase3_0261.CL288NativeSiblingBeat
import Phase3_0250.CL160NativeOutletLimit
import Phase3_0261.CL288NativeBinaryPhaseCounter

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeSampling CNNA.PaperFNativeBinary CNNA.PaperFOutletLimit
open CNNA.PaperFSibling CNNA.PaperFBeatDenominator
namespace CNNA.PaperFEventWindow

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "U" => r173RotationOne
local notation "M" => r173RotationMul
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "R" => nativeOutletSurvival

theorem actual_denominator :
    CConverges (fun b => M (creal (scaleArity b))
      (momentDenominator (R b) (siblingPhase b))) limitD :=
  scaled_denominator_limit siblingPhase siblingPhase_limit siblingPhase_scaled

theorem actual_moment (N : TreeN → TreeN) (hn : LongWindow N) :
    CConverges (fun b => outletFiniteMoment (R b) (siblingPhase b) (N b)) limitMoment :=
  diagonal_moment_limit siblingPhase N siblingPhase_unit actual_denominator hn

def left (b : TreeN) := leftSum b U (siblingPhase b)
def right (b : TreeN) := rightSum b U (siblingPhase b)

theorem limit_coordinates :
    (𝟙 + limitMoment.2)*c109Half = ofQ (halfQ + fifthQ) ∧
    (𝟙 + -limitMoment.2)*c109Half = ofQ (quarterQ + quarterQ*fifthQ) := by
  have ht : ofQ twoQ*c109Half = 𝟙 := by
    rw [twoQ,ofQ_add,ofQ_one,right_distrib,one_mul,c109_half_double]
  have hq : quarterQ*fiveQ = 𝟙+quarterQ := by
    unfold fiveQ fourQ twoQ
    rw [left_distrib,mul_one,← mul_assoc,left_distrib quarterQ 𝟙 𝟙,mul_one,quarter_double,
      left_distrib,mul_one,half_double]
  have hs : quarterQ = fifthQ + quarterQ*fifthQ := by
    have hh := congrArg (fun x : QStar => x*fifthQ) hq
    rw [mul_assoc,fifth_inverse,mul_one,right_distrib,one_mul] at hh
    exact hh
  change (𝟙 + ofQ (twoQ*fifthQ))*c109Half = _ ∧ (𝟙 + -ofQ (twoQ*fifthQ))*c109Half = _
  rw [ofQ_mul,right_distrib,right_distrib,one_mul,neg_mul,mul_right_comm (ofQ twoQ),ht,one_mul]
  constructor
  · rw [ofQ_add,halfR_agree]
  · have hqf : halfQ + -fifthQ = quarterQ + quarterQ*fifthQ := by
      rw [← quarter_double,add_assoc]
      have hmove : quarterQ + -fifthQ = quarterQ*fifthQ := by
        calc
          _ = (fifthQ + quarterQ*fifthQ) + -fifthQ := congrArg (fun x => x + -fifthQ) hs
          _ = _ := by rw [add_comm fifthQ,add_assoc,add_neg_cancel,add_zero]
      rw [hmove]
    rw [← hqf,ofQ_add,ofQ_neg,halfR_agree]

theorem actual_register_limits (N : TreeN → TreeN) (hn : LongWindow N) :
    ConvergesTo (fun b => left b (N b)) (ofQ (halfQ + fifthQ)) ∧
    ConvergesTo (fun b => right b (N b)) (ofQ (quarterQ + quarterQ*fifthQ)) := by
  have hh := diagonal_register_limit siblingPhase N siblingPhase_unit actual_denominator hn
  rw [limit_coordinates.1,limit_coordinates.2] at hh
  exact hh

theorem sums_step (b : TreeN) (x z : C) (hx : r173RotationUnit x) (hz : r173RotationUnit z)
    (n : TreeN) :
    leftSum b x z n ≤ leftSum b x z (s n) ∧ rightSum b x z n ≤ rightSum b x z (s n) := by
  have hw := register_terms_nonneg b x z hx hz n
  have hl := TreeR.add_le_add_right (leftSum b x z n) hw.1
  have hr := TreeR.add_le_add_right (rightSum b x z n) hw.2
  rw [zero_add] at hl hr
  exact ⟨hl,hr⟩

theorem sums_mono (b : TreeN) (x z : C) (hx : r173RotationUnit x) (hz : r173RotationUnit z)
    (n m : TreeN) (hn : TreeN.PathLE n m) :
    leftSum b x z n ≤ leftSum b x z m ∧ rightSum b x z n ≤ rightSum b x z m := by
  obtain ⟨j,rfl⟩ := (TreeN.le_iff_exists_add n m).1 hn
  clear hn
  induction j with
  | nil =>
    change leftSum b x z n ≤ leftSum b x z (n+o) ∧ rightSum b x z n ≤ rightSum b x z (n+o)
    rw [TreeN.add_zero]
    exact ⟨TreeR.le_refl _,TreeR.le_refl _⟩
  | cons u j ih =>
    cases u
    change leftSum b x z n ≤ leftSum b x z (n+s j) ∧ rightSum b x z n ≤ rightSum b x z (n+s j)
    rw [TreeN.add_succ]
    have hs := sums_step b x z hx hz (n+j)
    exact ⟨TreeR.le_trans ih.1 hs.1,TreeR.le_trans ih.2 hs.2⟩

theorem mixed_time_budget (b : TreeN) (x z : C) (hx : r173RotationUnit x) (hz : r173RotationUnit z)
    (n m : TreeN) : leftSum b x z n + rightSum b x z m < 𝟙 := by
  let j := TreeN.maxN n m
  have hl := (sums_mono b x z hx hz n j (TreeN.le_maxN_left n m)).1
  have hr := (sums_mono b x z hx hz m j (TreeN.le_maxN_right n m)).2
  have htail : 𝟘 < cl104Pow (R b) j := by
    generalize j = t
    induction t with
    | nil => exact TreeR.zero_lt_one
    | cons u t ih =>
      cases u
      exact TreeR.mul_pos (native_outlet_survival_interval b).1 ih
  have hh := TreeR.add_lt_add_right (leftSum b x z j + rightSum b x z j) htail
  rw [zero_add,add_comm (cl104Pow (R b) j)] at hh
  have he : leftSum b x z j + rightSum b x z j + cl104Pow (R b) j = 𝟙 :=
    (outlet_register_prefix (R b) x z j).2.2
  rw [he] at hh
  exact TreeR.lt_of_le_of_lt (TreeR.add_le_add hl hr) hh

def Reached (f : TreeN → F) (t : F) : Prop := ∃ n, t ≤ f n

theorem no_double (b : TreeN) (x z : C) (hx : r173RotationUnit x) (hz : r173RotationUnit z)
    (t u : F) (hu : 𝟙 ≤ t + u) :
    ¬ (Reached (leftSum b x z) t ∧ Reached (rightSum b x z) u) := by
  rintro ⟨⟨n,hn⟩,⟨m,hm⟩⟩
  exact TreeR.not_lt_of_le (TreeR.le_trans hu (TreeR.add_le_add hn hm))
    (mixed_time_budget b x z hx hz n m)

private theorem eventual_margin {f : TreeN → F} (a d : QStar)
    (hd : 𝟘 < d) (hf : ConvergesTo f (ofQ (a+d))) :
    ∃ B, ∀ b, TreeN.PathLE B b → ofQ a < f b := by
  obtain ⟨k,hk⟩ := exists_eps_lt hd
  obtain ⟨B,hB⟩ := hf k
  refine ⟨B,?_⟩
  intro b hb
  have h₁ := ofQ_lt_ofQ (TOField.add_lt_add_right a hk)
  rw [add_comm (eps k),add_comm d,ofQ_add] at h₁
  have h₂ := TreeR.lt_of_lt_of_le h₁ (hB b hb).2
  have h₃ := TreeR.add_lt_add_right (-ofQ (eps k)) h₂
  rw [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at h₃
  exact h₃

theorem two_margins (N : TreeN → TreeN) (hn : LongWindow N) :
    ∃ B, ∀ b, TreeN.PathLE B b →
      c109Half < left b (N b) ∧ ofQ quarterQ < right b (N b) := by
  have hp : (𝟘 : QStar) < fifthQ := TOField.inv_pos five_pos
  obtain ⟨hl,hr⟩ := actual_register_limits N hn
  obtain ⟨A,hA⟩ := eventual_margin halfQ fifthQ hp hl
  obtain ⟨B,hB⟩ := eventual_margin quarterQ (quarterQ*fifthQ) (TOField.mul_pos quarter_pos hp) hr
  refine ⟨TreeN.maxN A B,?_⟩
  intro b hb
  rw [← halfR_agree]
  exact ⟨hA b (TreeN.le_of_maxN_le_left hb),hB b (TreeN.le_of_maxN_le_right hb)⟩

theorem three_threshold_regimes (N : TreeN → TreeN) (hn : LongWindow N) :
    ∃ B, ∀ b, TreeN.PathLE B b →
      (Reached (left b) (ofQ quarterQ) ∧ Reached (right b) (ofQ quarterQ)) ∧
      (Reached (left b) c109Half ∧ ¬ Reached (right b) c109Half) ∧
      (¬ Reached (left b) (ofQ threeQuarterQ) ∧ ¬ Reached (right b) (ofQ threeQuarterQ)) := by
  obtain ⟨B,hB⟩ := two_margins N hn
  refine ⟨B,?_⟩
  intro b hb
  obtain ⟨ha,hb'⟩ := hB b hb
  have hq : ofQ quarterQ ≤ c109Half := by
    rw [← halfR_agree]
    exact TreeR.le_of_lt (ofQ_lt_ofQ (eps_succ_lt TreeN.one))
  have hl : Reached (left b) c109Half := ⟨N b,TreeR.le_of_lt ha⟩
  have h₁ : Reached (left b) (ofQ quarterQ) := ⟨N b,TreeR.le_trans hq (TreeR.le_of_lt ha)⟩
  have h₂ : Reached (right b) (ofQ quarterQ) := ⟨N b,TreeR.le_of_lt hb'⟩
  have hno := no_double b U (siblingPhase b) r173Rotation_one_unit (siblingPhase_unit b)
  have he : ofQ quarterQ + ofQ threeQuarterQ = 𝟙 := by rw [← ofQ_add,quarter_complement,ofQ_one]
  refine ⟨⟨h₁,h₂⟩,⟨hl,?_⟩,?_,?_⟩
  · intro h
    exact hno _ _ (by rw [c109_half_double]; exact TreeR.le_refl _) ⟨hl,h⟩
  · intro h
    exact hno _ _ (by rw [add_comm,he]; exact TreeR.le_refl _) ⟨h,h₂⟩
  · intro h
    exact hno _ _ (by rw [he]; exact TreeR.le_refl _) ⟨h₁,h⟩

end CNNA.PaperFEventWindow
