import WindowWitness

/-! No asymptotic index or unknown time in this specimen.
Arity two, native sibling beat, equal onset 1/2, gain 2^9 on both copies.
An emitted pulse is used at the next contact. -/
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeSampling CNNA.PaperFNativeBinary CNNA.PaperFOutletLimit
open CNNA.PaperFSibling CNNA.PaperFEventWindow CNNA.OmegaTerminalDecision
open CNNA.JointStep
namespace CNNA.PaperEWindow.Binary
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "t1" => TreeN.one
local notation "t2" => s t1
local notation "t3" => s t2
local notation "J" => c109Half
local notation "Q" => ofQ quarterQ
local notation "N" => OmegaNode o
local notation "Ready" => ffDRPPhaseReady
local notation "Record" => ffDRPPhaseRecord
local notation "z" => siblingPhase o
local notation "U" => r173RotationOne

theorem left_initial : leftRead o o = 𝟘 ∧ leftRead o t1 = (𝟙 + -e)*J := by
  have f : outletPhase U z o = U := r173Rotation_mul_one U
  have h : responseWeight U = J := by
    change (𝟙 + (𝟘*𝟙+𝟙*𝟘))*J = _
    rw [zero_mul,mul_zero,zero_add,add_zero,one_mul]
  refine ⟨rfl,?_⟩
  rw [(read_model o t1).1]
  change outletMass (nativeOutletSurvival o) o * responseWeight (outletPhase U z o) + 𝟘 = _
  rw [add_zero,f,h,native_outlet_smallest_arity.1]
  rfl

theorem quarter_margin : 𝟙 ≤ steep*((𝟙 + -e)*J + -Q) := by
  have hq : Q ≤ J := by
    have hh := TreeR.add_le_add_right Q (TreeR.le_of_lt q_pos)
    rwa [zero_add,q_double] at hh
  have hj : J ≤ 𝟙 := by
    have hh := TreeR.add_le_add_right J (TreeR.le_of_lt c109_half_pos)
    rwa [zero_add,c109_half_double] at hh
  have hp := TreeR.mul_le_mul_of_nonneg_left e_nonneg (TreeR.le_trans hq hj)
  rw [mul_one] at hp
  have hb : e+e ≤ Q := by
    have hw := TreeR.add_le_add e_small e_small
    rw [← ofQ_add,eps_succ_add] at hw
    exact hw
  have hu := TreeR.le_trans (TreeR.add_le_add_right e hp) (TreeR.le_trans hb hq)
  have ht := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) hu
  rw [half_square,mul_comm,right_distrib] at ht
  have hh := TreeR.add_le_add_right (-(e*J)) ht
  rw [add_assoc,add_neg_cancel,add_zero] at hh
  have hl := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt steep_pos) hh
  rw [steep_unit] at hl
  have hk : J + -Q = Q := by rw [← q_double,add_assoc,add_neg_cancel,add_zero]
  rw [right_distrib,one_mul,neg_mul,add_right_comm,hk]
  exact hl

def low (g i : FFLateralSite) : Setting := ⟨g,i,Q,Q,steep,steep⟩

theorem double_release (p : N) (g i : FFLateralSite) :
    (drive p (low g i) o z t2).bankL = Record p g t1 ∧
    (drive p (low g i) o z t2).bankR = Record p i t1 := by
  have step₂ (j : FFLateralSite) (f : TreeN → F)
      (h0 : f o = 𝟘) (h1 : f t1 = (𝟙 + -e)*J) :
      series p j Q steep f t2 = Record p j t1 := by
    have hr : f o ≤ Q := by rw [h0]; exact TreeR.le_of_lt q_pos
    have h : series p j Q steep f t1 = Ready p j :=
      contact_ready _ _ _ _ (inactive (TreeR.le_of_lt steep_pos) hr)
    rw [series_step,h,h1,contact_fire p j _ _ quarter_margin]
    rfl
  obtain ⟨hl,hr⟩ := series_model p (low g i) o z t2
  exact ⟨hl.trans (step₂ g _ left_initial.1 left_initial.2),
    hr.trans (step₂ i _ book_initial.1 book_initial.2.1)⟩

end CNNA.PaperEWindow.Binary
