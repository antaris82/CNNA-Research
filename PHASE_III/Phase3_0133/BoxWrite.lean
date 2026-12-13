import Phase3_0122.WaveReadout
import Phase3_0108.TernaryProfiles
import Phase3_0131.DetectorWindow

set_option maxHeartbeats 1100000
set_option maxRecDepth 4500

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "B" => omegaHaarCompletion_pair g
local notation "E" => omegaHaarCompletion_energy g
local notation "Z" => omegaHaarCompletion_zero g
local notation "A" => omegaHaarCompletion_add g
local notation "S" => omegaHaarCompletion_scale g
local notation "R" => omegaHaarCompletion_reflection g
local notation "d" => r249Deep g TreeN.zero TreeN.one [cnnaBinaryOne]
local notation "e" => p3daBinaryMode g []
local notation "q" => P d e
local notation "T" => cnnaBinaryShell g []
local notation "F" => TreeR.ofQ (K := QStar)
local notation "tq" => ((𝟙 : QStar) + 𝟙)
local notation "hq" => (inv tq : QStar)
local notation "cq" => (hq*hq)
local notation "oq" => (hq*cq)

def p3dotBoxCoord (a b : QStar) : H := A (S (F a) e) (S (F b) q)

def p3dotBoxStep (x : H) : H := R d (r165ProjectorReflection g T x)

theorem p3dot_box_word (x : H) :
    p3dotBoxStep g x =
      R d (R (r249Deep g TreeN.zero TreeN.zero [])
        (R (r249Deep g TreeN.zero TreeN.zero [p3daBinaryChild])
          (R (r249Deep g TreeN.zero TreeN.zero [cnnaBinaryOne]) x))) := by
  unfold p3dotBoxStep
  rw [p3de_binary_shell_word]

theorem p3dot_box_overlap : B e q = F oq := by
  have h := r249_Q_ancestor g TreeN.zero TreeN.one (TreeN.zero_le _) []
    cnnaBinaryOne [] (r249Amplitude TreeN.zero p3daBinaryChild) (r249_amp_balanced _ _)
  rw [appL_nil] at h
  change q = _ at h
  have hp := omegaHaarCompletion_reminimize_selfAdjoint g d e q
  rw [omegaHaarCompletion_reminimize_idem] at hp
  rw [← hp, h, omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_right,
    r249_profile_self, ← ofQ_mul, ← ofQ_mul, p3df_ternCEnergy]
  apply congrArg F
  exact of_decide_eq_true (inst := decEqK _ _) rfl

theorem p3dot_box_all_arity_overlap (j : TreeN) :
    B e (P (r249Deep g TreeN.zero (TreeN.succ j) [cnnaBinaryOne]) e) =
      F (r244Lambda j) := by
  let a := r249Deep g TreeN.zero (TreeN.succ j) [cnnaBinaryOne]
  have h := r249_Q_ancestor g TreeN.zero (TreeN.succ j) (TreeN.zero_le _) []
    cnnaBinaryOne [] (r249Amplitude TreeN.zero p3daBinaryChild) (r249_amp_balanced _ _)
  rw [appL_nil] at h
  change P a e = _ at h
  have hp := omegaHaarCompletion_reminimize_selfAdjoint g a e (P a e)
  rw [omegaHaarCompletion_reminimize_idem] at hp
  change B e (P a e) = _
  rw [← hp, h, omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_right,
    r249_profile_self, ← ofQ_mul, ← ofQ_mul, r248C_energy_binary]
  have hc : r249Coeff TreeN.zero (r249Amplitude TreeN.zero p3daBinaryChild)
      cnnaBinaryOne [] = -𝟙 := of_decide_eq_true (inst := decEqK _ _) rfl
  rw [hc, neg_mul, neg_mul, one_mul, one_mul, neg_neg]

theorem p3dot_box_read (a b : QStar) :
    P d (p3dotBoxCoord g a b) = S (F (a+b)) q := by
  unfold p3dotBoxCoord
  rw [omegaHaarCompletion_reminimize_add, omegaHaarCompletion_reminimize_scale,
    omegaHaarCompletion_reminimize_scale, omegaHaarCompletion_reminimize_idem,
    ← omegaHaarCompletion_scale_add_scalar, ← ofQ_add]

theorem p3dot_box_core (a b : QStar) :
    T (p3dotBoxCoord g a b) = S (F (a+b*oq)) e := by
  unfold p3dotBoxCoord
  rw [cnna_binary_shell_rank_one, omegaHaarCompletion_pair_comm,
    omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right, p3da_binary_mode_unit, mul_one, p3dot_box_overlap,
    ← ofQ_mul, ← ofQ_add]

private theorem pairCoords (a b : QStar) (y : H) :
    B y (p3dotBoxCoord g a b) = F a * B y e + F b * B y q := by
  unfold p3dotBoxCoord
  rw [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right]

private theorem rationalTwo : (omegaRealTwo : TreeR QStar) = F tq := by
  rw [ofQ_add,ofQ_one]
  rfl

theorem p3dot_box_shell_step (a b : QStar) :
    r165ProjectorReflection g T (p3dotBoxCoord g a b) =
      p3dotBoxCoord g (tq*(a+b*oq)+ -a) (-b) := by
  apply omegaHaarCompletion_pair_ext g
  intro y
  rw [p3ds_reflection_read, p3dot_box_core, omegaHaarCompletion_pair_scale_right,
    pairCoords, pairCoords, rationalTwo, ← mul_assoc, neg_add, ← neg_mul, ← neg_mul,
    ← add_assoc, ← right_distrib, ← ofQ_mul, ← ofQ_neg, ← ofQ_add, ← ofQ_neg]

theorem p3dot_box_side_step (a b : QStar) :
    R d (p3dotBoxCoord g a b) = p3dotBoxCoord g (-a) (tq*(a+b)+ -b) := by
  apply omegaHaarCompletion_pair_ext g
  intro y
  change B y (r165ProjectorReflection g (P d) (p3dotBoxCoord g a b)) = _
  rw [p3ds_reflection_read, p3dot_box_read, omegaHaarCompletion_pair_scale_right,
    pairCoords, pairCoords, rationalTwo, ← mul_assoc, neg_add, ← neg_mul, ← neg_mul,
    add_left_comm, ← right_distrib, ← ofQ_mul, ← ofQ_neg]
  rw [ofQ_add, ofQ_neg, ofQ_neg]

def p3dotBoxBlank : H := p3dotBoxCoord g 𝟙 (-𝟙)

theorem p3dot_box_blank : P d (p3dotBoxBlank g) = Z := by
  unfold p3dotBoxBlank
  rw [p3dot_box_read, add_neg_cancel, ofQ_zero, omegaHaarCompletion_scale_zero]

local notation "v" => ((tq+𝟙)*cq : QStar)
local notation "u" => ((tq+tq+𝟙)*hq : QStar)

theorem p3dot_box_once :
    p3dotBoxStep g (p3dotBoxBlank g) = p3dotBoxCoord g (-v) u := by
  unfold p3dotBoxStep p3dotBoxBlank
  rw [p3dot_box_shell_step, p3dot_box_side_step]
  congr 1 <;> exact of_decide_eq_true (inst := decEqK _ _) rfl

private def writeA : QStar := tq*(-v+u*oq)+ -(-v)
private def writeB : QStar := tq*(writeA + -u)+ -(-u)

theorem p3dot_box_twice :
    p3dotBoxStep g (p3dotBoxStep g (p3dotBoxBlank g)) =
      p3dotBoxCoord g (-writeA) writeB := by
  rw [p3dot_box_once]
  unfold p3dotBoxStep writeA writeB
  rw [p3dot_box_shell_step, p3dot_box_side_step]
  rfl

theorem p3dot_box_ray_energy : E q = F oq := by
  rw [← omegaHaarCompletion_pair_self, omegaHaarCompletion_reminimize_selfAdjoint,
    omegaHaarCompletion_reminimize_idem, p3dot_box_overlap]

theorem p3dot_box_blank_energy : E (p3dotBoxBlank g) = F (𝟙 + -oq) := by
  unfold p3dotBoxBlank
  rw [← omegaHaarCompletion_pair_self, pairCoords]
  rw [omegaHaarCompletion_pair_comm g (p3dotBoxCoord g 𝟙 (-𝟙)) e,
    omegaHaarCompletion_pair_comm g (p3dotBoxCoord g 𝟙 (-𝟙)) q,
    pairCoords, pairCoords, p3da_binary_mode_unit, p3dot_box_overlap,
    omegaHaarCompletion_pair_comm g q e, p3dot_box_overlap,
    omegaHaarCompletion_pair_self, p3dot_box_ray_energy]
  simp only [← ofQ_one (K := QStar), ← ofQ_mul, ← ofQ_add]
  rw [one_mul, one_mul, neg_mul, one_mul, neg_mul, one_mul, add_neg_cancel, neg_zero, add_zero]

theorem p3dot_box_write_energy :
    E (P d (p3dotBoxStep g (p3dotBoxStep g (p3dotBoxBlank g)))) =
      F (((-writeA + writeB) * (-writeA + writeB)) * oq) := by
  rw [p3dot_box_twice, p3dot_box_read, omegaHaarCompletion_energy_scale, p3dot_box_ray_energy,
    ← ofQ_mul, ← ofQ_mul]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dot_box_word
#print axioms LocalStar.Rootless.p3dot_box_overlap
#print axioms LocalStar.Rootless.p3dot_box_read
#print axioms LocalStar.Rootless.p3dot_box_core
#print axioms LocalStar.Rootless.p3dot_box_shell_step
#print axioms LocalStar.Rootless.p3dot_box_side_step
#print axioms LocalStar.Rootless.p3dot_box_blank
#print axioms LocalStar.Rootless.p3dot_box_once
#print axioms LocalStar.Rootless.p3dot_box_twice
#print axioms LocalStar.Rootless.p3dot_box_ray_energy
#print axioms LocalStar.Rootless.p3dot_box_blank_energy
#print axioms LocalStar.Rootless.p3dot_box_write_energy

#print axioms LocalStar.Rootless.p3dot_box_all_arity_overlap
