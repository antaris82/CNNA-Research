import Phase3_0271.WindowSpan
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
namespace CNNA.DotActiveDetector
open CNNA.PaperEWindow
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => omegaHaarCompletion_energy
local notation "Ready" => ffDRPPhaseReady
local notation "Armed" => ffDRPPhaseArmed
local notation "Rec" => ffDRPPhaseRecord
local notation "Roll" => ffDRPPhaseReleaseRound
local notation "Root" => r84C_sqrtR
local notation "J" => c109Half

def reserve (z : F) := 𝟙 + -response z
def amplitude (z : F) := Root (response z) * Root ((𝟙+𝟙) + -response z)

theorem second_nonneg (z : F) : 𝟘 ≤ (𝟙+𝟙) + -response z := by
  have h := TreeR.add_le_add (TreeR.le_of_lt (TreeR.zero_lt_one (K := QStar))) (response_hi z)
  rw [zero_add] at h
  have t := TreeR.add_le_add_right (-response z) h
  rw [add_neg_cancel] at t
  exact t

theorem gate_form (p : N) (g : FFLateralSite) (K x : F) :
    gate p g K x (Ready p g) =
      A p (S p (reserve (K*x)) (Ready p g)) (S p (amplitude (K*x)) (Armed p g)) := by
  have hw : B p (normal p g (K*x)) (Ready p g) = Root (response (K*x)) * (𝟙+𝟙) := by
    rw [normal,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_scale_left,ready_norm,(ff_drp_phase_release_gram p g).2.2.2.1,
      mul_zero,neg_zero,add_zero]
  have hj : J*(Root (response (K*x))*(𝟙+𝟙)) = Root (response (K*x)) := by
    rw [mul_left_comm,left_distrib,mul_one,c109_half_double,mul_one]
  rw [gate,ffOutletRankReflection,hw,hj,normal]
  apply omegaHaarCompletion_pair_ext
  intro t
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_add_right, reserve, amplitude]
  rw [left_distrib, mul_neg, ← mul_assoc, r84C_sqrtR_square _ (response_lo _),
      neg_add, neg_neg, right_distrib, one_mul, neg_mul, add_assoc, mul_assoc]
  exact (add_assoc _ _ _).symm

theorem contact_form (p : N) (g : FFLateralSite) (K x : F) :
    contact p g K x (Ready p g) =
      A p (S p (reserve (K*x)) (Ready p g)) (S p (amplitude (K*x)) (Rec p g (s o))) := by
  rw [contact,gate_form,round_add,round_scale,round_scale,
      ff_drp_phase_release_round_ready,ff_drp_phase_release_round_armed]

theorem lamp_fresh (p : N) (g : FFLateralSite) (K x : F) :
    lamp p g (contact p g K x (Ready p g)) = response (K*x) * ((𝟙+𝟙) + -response (K*x)) := by
  have hz : P p (lampCut g) (Ready p g) = omegaHaarCompletion_zero p := (ff_drp_phase_release_initial_dark p g).1
  rw [contact_form, lamp,omegaHaarCompletion_reminimize_add,
      omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
      hz,omegaHaarCompletion_scale_zeroVector,
      omegaHaarCompletion_zero_add,omegaHaarCompletion_energy_scale]
  change amplitude (K*x) * amplitude (K*x) * lamp p g (Rec p g (s o)) = _
  rw [lamp_record,mul_one,amplitude,mul_mul_mul_comm,r84C_sqrtR_square _ (response_lo _),
    r84C_sqrtR_square _ (second_nonneg _)]

theorem lamp_form (p : N) (g : FFLateralSite) (r b : F) (n : TreeN) :
    lamp p g (A p (S p r (Ready p g)) (S p b (Rec p g n))) = b*b := by
  have hz : P p (lampCut g) (Ready p g) = omegaHaarCompletion_zero p :=
    (ff_drp_phase_release_initial_dark p g).1
  rw [lamp,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
    omegaHaarCompletion_reminimize_scale,hz,omegaHaarCompletion_scale_zeroVector,
    omegaHaarCompletion_zero_add,omegaHaarCompletion_energy_scale]
  change b*b*lamp p g (Rec p g n) = _
  rw [lamp_record,mul_one]

theorem lamp_rotate (p : N) (g : FFLateralSite) (r b : F) (n : TreeN) :
    lamp p g (Roll p g (A p (S p r (Ready p g)) (S p b (Rec p g (s n))))) =
      lamp p g (A p (S p r (Ready p g)) (S p b (Rec p g (s n)))) := by
  rw [round_add,round_scale,round_scale,ff_drp_phase_release_round_ready,
    ff_drp_phase_release_round_old,lamp_form,lamp_form]

def fraction (z : F) := response z * ((𝟙+𝟙) + -response z)

theorem prod_nonneg {a b : F} (ha : 𝟘 ≤ a) (hb : 𝟘 ≤ b) : 𝟘 ≤ a*b := by
  have h := TreeR.mul_le_mul_of_nonneg_left ha hb
  rw [mul_zero] at h
  exact h

theorem fraction_lo (z : F) : 𝟘 ≤ fraction z :=
  prod_nonneg (response_lo z) (second_nonneg z)

theorem fraction_complement (z : F) : fraction z + reserve z * reserve z = 𝟙 := by
  let X := PE.var o
  let U := PE.one
  unfold fraction reserve
  exact polyCheck_sound (lookup [response z]) (show polyCheck
    (X*(U+U+ -X)+(U+ -X)*(U+ -X)) U = true from by decide +kernel)

theorem fraction_hi (z : F) : fraction z ≤ 𝟙 := by
  have h := TreeR.add_le_add_left (fraction z)
    (prod_nonneg (show 𝟘 ≤ reserve z from by
         have h := TreeR.add_le_add_right (-response z) (response_hi z)
         rw [add_neg_cancel] at h
         exact h)
      (show 𝟘 ≤ reserve z from by
         have h := TreeR.add_le_add_right (-response z) (response_hi z)
         rw [add_neg_cancel] at h
         exact h))
  rw [add_zero,fraction_complement] at h
  exact h

theorem fraction_zero {z : F} (h : z ≤ 𝟘) : fraction z = 𝟘 := by
  rw [fraction,response_zero h,zero_mul]
theorem fraction_one {z : F} (h : 𝟙 ≤ z) : fraction z = 𝟙 := by
  rw [fraction,response_one h,add_assoc,add_neg_cancel,add_zero,one_mul]

end CNNA.DotActiveDetector
