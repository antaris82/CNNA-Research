import NativeOutletLimitDraft
import NativeSiblingBeatDraft
import NativeBeatDenominatorDraft

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.PaperFSibling CNNA.PaperFBeatDenominator
namespace CNNA.PaperFPhaseComparison

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "U" => r173RotationOne
local notation "J" => r173RotationInv
local notation "P" => r240Powers
local notation "s" => TreeN.succ
local notation "R" => nativeOutletSurvival

theorem conjugate_power (z : C) (k : TreeN) : P (J z) k = J (P z k) := by
  induction k with
  | nil =>
    change U = J U
    unfold r173RotationInv r173RotationOne
    rw [neg_zero]
  | cons d n ih =>
    cases d
    change P (J z) (s n) = J (P z (s n))
    rw [r240_power_succ,r240_power_succ,ih,c106_conj_mul]

theorem conjugate_outlet (initial z : C) (k : TreeN) :
    outletPhase (J initial) (J z) k = J (outletPhase initial z k) := by
  unfold outletPhase
  rw [conjugate_power,c106_conj_mul]

theorem conjugate_weights (z : C) :
    responseWeight (J z) = complementaryWeight z ∧
    complementaryWeight (J z) = responseWeight z := by
  unfold responseWeight complementaryWeight csq
  rw [← c106_conj_mul]
  change (𝟙 + -(M z z).2)*c109Half = _ ∧ (𝟙 + -(-(M z z).2))*c109Half = _
  rw [neg_neg]
  exact ⟨rfl,rfl⟩

theorem conjugate_prefix (b : TreeN) (initial z : C) (n : TreeN) :
    leftSum b (J initial) (J z) n = rightSum b initial z n ∧
    rightSum b (J initial) (J z) n = leftSum b initial z n := by
  constructor
  · apply sumRL_congr
    intro k _
    rw [conjugate_outlet,(conjugate_weights _).1]
  · apply sumRL_congr
    intro k _
    rw [conjugate_outlet,(conjugate_weights _).2]

theorem common_axis_reversal (b : TreeN) (z : C) (n : TreeN) :
    leftSum b U (J z) n = rightSum b U z n ∧
    rightSum b U (J z) n = leftSum b U z n := by
  have he : J U = U := by
    unfold r173RotationInv r173RotationOne
    rw [neg_zero]
  have hh := conjugate_prefix b U z n
  rwa [he] at hh

def leftEffect (initial v : C) : F := (𝟙 + (M (csq initial) v).2)*c109Half
def diagonal : C := (r84C_sqrtR c109Half,r84C_sqrtR c109Half)

private theorem half_positive : (𝟘 : F) < c109Half := by
  unfold c109Half
  rw [← ofQ_zero]
  exact ofQ_lt_ofQ (TOField.inv_pos c109_two_pos)

theorem diagonal_unit : r173RotationUnit diagonal := by
  change r84C_sqrtR c109Half * r84C_sqrtR c109Half +
    r84C_sqrtR c109Half * r84C_sqrtR c109Half = 𝟙
  rw [r84C_sqrtR_square _ (TreeR.le_of_lt half_positive),c109_half_double]

theorem diagonal_square : csq diagonal = (𝟘,𝟙) := by
  let d := r84C_sqrtR c109Half
  change (d*d + -(d*d),d*d + d*d) = _
  have he : d*d = c109Half := r84C_sqrtR_square _ (TreeR.le_of_lt half_positive)
  rw [add_neg_cancel,he,c109_half_double]

private theorem effect_cancel {x y : F} (he : (𝟙 + x)*c109Half = (𝟙 + y)*c109Half) : x = y := by
  rw [mul_comm _ c109Half,mul_comm (𝟙+y) c109Half] at he
  exact add_left_cancel (TreeR.mul_left_cancel_of_apart (Or.inr half_positive) he)

theorem universal_effect_iff (v : C) :
    (∀ a, r173RotationUnit a → leftEffect a v = responseWeight a) ↔ v = U := by
  constructor
  · intro hm
    have hu := effect_cancel (hm U r173Rotation_one_unit)
    have hd := effect_cancel (hm diagonal diagonal_unit)
    have hU : csq U = U := r173Rotation_mul_one U
    rw [hU,r173Rotation_mul_comm U,r173Rotation_mul_one] at hu
    rw [diagonal_square] at hd
    change (𝟙 : F)*v.1 + 𝟘*v.2 = 𝟙 at hd
    rw [one_mul,zero_mul,add_zero] at hd
    exact Prod.ext hd hu
  · intro hv a _
    rw [leftEffect,hv,r173Rotation_mul_one]
    rfl

theorem universal_limit_iff (b N : TreeN → TreeN) (phase : TreeN → C) (v : C)
    (ht : ConvergesTo (fun i => cl104Pow (R (b i)) (N i)) 𝟘)
    (hm : CConverges (fun i => outletFiniteMoment (R (b i)) (phase i) (N i)) v) :
    (∀ a, r173RotationUnit a → ConvergesTo (fun i => leftSum (b i) a (phase i) (N i))
      (responseWeight a)) ↔ v = U := by
  rw [← universal_effect_iff]
  constructor
  · intro hc a ha
    exact TreeR.limit_unique (register_limit b N a phase v ht hm).1 (hc a ha)
  · intro hv a ha
    rw [← hv a ha]
    exact (register_limit b N a phase v ht hm).1

theorem fixed_moment_one_iff (b : TreeN) (z v : C) (hz : r173RotationUnit z)
    (hv : MomentSpec (R b) z v) : v = U ↔ csq z = U := by
  obtain ⟨h0,h1⟩ := native_outlet_survival_interval b
  constructor
  · intro he
    unfold MomentSpec momentDenominator at hv
    rw [he,r173Rotation_mul_one,creal_scale] at hv
    have hx := congrArg Prod.fst hv
    have hy := congrArg Prod.snd hv
    change (𝟙 : F) + -(R b*(csq z).1) = 𝟙 + -R b at hx
    change (𝟘 : F) + -(R b*(csq z).2) = 𝟘 at hy
    have hx' := congrArg (fun x : F => -x) (add_left_cancel hx)
    have hy' := congrArg (fun x : F => -x) hy
    rw [neg_neg,neg_neg] at hx'
    rw [zero_add,neg_neg,neg_zero] at hy'
    apply Prod.ext
    · apply TreeR.mul_left_cancel_of_apart (Or.inr h0)
      change R b*(csq z).1 = R b*𝟙
      rw [mul_one,hx']
    · apply TreeR.mul_left_cancel_of_apart (Or.inr h0)
      change R b*(csq z).2 = R b*𝟘
      rw [mul_zero,hy']
  · intro he
    apply moment_unique _ _ _ _ (TreeR.le_of_lt h0) h1 hz hv
    unfold MomentSpec momentDenominator
    rw [r173Rotation_mul_one,he,r173Rotation_mul_one]
    apply Prod.ext
    · rfl
    · change (𝟘 : F) + -𝟘 = 𝟘
      rw [add_neg_cancel]

theorem fixed_all_inputs_iff (b : TreeN) (z : C) (hz : r173RotationUnit z) :
    (∀ a, r173RotationUnit a → ConvergesTo (leftSum b a z) (responseWeight a)) ↔ csq z = U := by
  obtain ⟨h0,h1⟩ := native_outlet_survival_interval b
  obtain ⟨v,hv⟩ := moment_exists _ _ (TreeR.le_of_lt h0) h1 hz
  exact (universal_limit_iff (fun _ => b) (fun n => n) (fun _ => z) v (fixed_tail_limit b)
    (fixed_moment_limit b z v hz hv)).trans (fixed_moment_one_iff b z v hz hv)

theorem axis_gap :
    leftEffect U limitMoment = responseWeight U + ofQ fifthQ ∧
    leftEffect U (J limitMoment) = responseWeight U + -ofQ fifthQ := by
  have hU : csq U = U := r173Rotation_mul_one U
  have he : ofQ (twoQ*fifthQ)*c109Half = ofQ fifthQ := by
    rw [twoQ,ofQ_mul,ofQ_add,ofQ_one,right_distrib,one_mul,right_distrib,← left_distrib,
      c109_half_double,mul_one]
  rw [leftEffect,leftEffect,hU,r173Rotation_mul_comm U limitMoment,r173Rotation_mul_one,
    r173Rotation_mul_comm U (J limitMoment),r173Rotation_mul_one,outletComparisonValue.1]
  change (𝟙 + ofQ (twoQ*fifthQ))*c109Half = _ ∧ (𝟙 + -ofQ (twoQ*fifthQ))*c109Half = _
  rw [right_distrib,one_mul,he,right_distrib,one_mul,neg_mul,he]
  exact ⟨rfl,rfl⟩

theorem axis_separation :
    leftEffect U (J limitMoment) < responseWeight U ∧
    responseWeight U < leftEffect U limitMoment := by
  have hp : (𝟘 : F) < ofQ fifthQ := by
    rw [← ofQ_zero]
    exact ofQ_lt_ofQ (TOField.inv_pos five_pos)
  rw [axis_gap.1,axis_gap.2]
  have h1 := TreeR.add_lt_add_right (responseWeight U) hp
  rw [zero_add,add_comm] at h1
  have h2 := TreeR.add_lt_add_right (responseWeight U + -ofQ fifthQ) hp
  rw [zero_add,add_left_comm,add_neg_cancel,add_zero] at h2
  exact ⟨h2,h1⟩

theorem diagonal_gap :
    responseWeight diagonal = 𝟙 ∧
    leftEffect diagonal limitMoment + ofQ fifthQ*c109Half = 𝟙 := by
  have he : ofQ (fourQ*fifthQ) + ofQ fifthQ = (𝟙 : F) := by
    rw [← ofQ_add,← ofQ_one]
    apply congrArg ofQ
    have hh := fifth_inverse
    rw [fiveQ,right_distrib,one_mul] at hh
    exact hh
  rw [responseWeight,leftEffect,diagonal_square]
  change (𝟙 + 𝟙)*c109Half = 𝟙 ∧
    (𝟙 + (𝟙 * ofQ (fourQ*fifthQ) + 𝟘 * ofQ (twoQ*fifthQ)))*c109Half +
      ofQ fifthQ*c109Half = 𝟙
  rw [one_mul,zero_mul,add_zero,← right_distrib,add_assoc,he,right_distrib,one_mul,c109_half_double]
  exact ⟨rfl,rfl⟩

theorem sibling_orientation_limits (N : TreeN → TreeN) (hn : LongWindow N) :
    ConvergesTo (fun b => leftSum b U (siblingPhase b) (N b)) (responseWeight U + ofQ fifthQ) ∧
    ConvergesTo (fun b => leftSum b U (J (siblingPhase b)) (N b)) (responseWeight U + -ofQ fifthQ) := by
  have hd := scaled_denominator_limit siblingPhase siblingPhase_limit siblingPhase_scaled
  obtain ⟨hl,hr⟩ := diagonal_register_limit siblingPhase N siblingPhase_unit hd hn
  have he : (fun b => leftSum b U (J (siblingPhase b)) (N b)) =
      (fun b => rightSum b U (siblingPhase b) (N b)) :=
    funext (fun b => (common_axis_reversal b (siblingPhase b) (N b)).1)
  have hU : csq U = U := r173Rotation_mul_one U
  rw [he,← axis_gap.1,← axis_gap.2,leftEffect,leftEffect,hU,r173Rotation_mul_comm U limitMoment,
    r173Rotation_mul_one,r173Rotation_mul_comm U (J limitMoment),r173Rotation_mul_one]
  exact ⟨hl,hr⟩

theorem sibling_axis_excludes_initial_limit (N : TreeN → TreeN) (hn : LongWindow N) :
    ¬ ConvergesTo (fun b => leftSum b U (siblingPhase b) (N b)) (responseWeight U) := by
  intro hc
  have he := TreeR.limit_unique hc (sibling_orientation_limits N hn).1
  rw [← axis_gap.1] at he
  have hp := axis_separation.2
  rw [he] at hp
  exact TreeR.lt_irrefl _ hp

theorem sibling_diagonal_limit (N : TreeN → TreeN) (hn : LongWindow N) :
    ConvergesTo (fun b => leftSum b diagonal (siblingPhase b) (N b))
      (𝟙 + -(ofQ fifthQ*c109Half)) := by
  have hd := scaled_denominator_limit siblingPhase siblingPhase_limit siblingPhase_scaled
  have hm := diagonal_moment_limit siblingPhase N siblingPhase_unit hd hn
  have hh := (register_limit (fun b => b) N diagonal siblingPhase limitMoment (diagonal_tail_limit N hn) hm).1
  have he := congrArg (fun x : F => x + -(ofQ fifthQ*c109Half)) diagonal_gap.2
  rw [add_assoc,add_neg_cancel,add_zero] at he
  rw [← he]
  exact hh

end CNNA.PaperFPhaseComparison
