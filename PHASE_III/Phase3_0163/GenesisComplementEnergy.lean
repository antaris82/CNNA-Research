import Phase3_0163.ComplementInteraction
import Phase3_0101.AnglePersistence

open CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "C" => omegaHaarCompletion_commutator
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "E" => omegaHaarCompletion_energy

theorem p3og_angle_sample (o : N) (a d : OmegaHaarAnchorIndex)
    (l : TreeR QStar) (v x : H o) (hv : OmegaHaarAngleMode o a d l v) :
    B o (C o a d v) (C o a d x) = ((𝟙 + -l)*l) * B o v x := by
  rw [omegaHaarCompletion_pair_comm o (C o a d v) (C o a d x),
    omegaHaarCompletion_commutator_skew o a d x (C o a d v),
    omegaHaarAngleMode_commutator_square o a d l v hv,
    omegaHaarCompletion_pair_scale_right,neg_mul,neg_neg,
    omegaHaarCompletion_pair_comm o x v]

theorem p3og_angle_energy (o : N) (a d : OmegaHaarAnchorIndex)
    (l : TreeR QStar) (v : H o) (hv : OmegaHaarAngleMode o a d l v) :
    E o (C o a d v) = ((𝟙 + -l)*l) * E o v := by
  rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
  exact p3og_angle_sample o a d l v v hv

theorem p3og_angle_unit_lower (o : N) (a d : OmegaHaarAnchorIndex)
    (l : TreeR QStar) (v x : H o) (hv : OmegaHaarAngleMode o a d l v)
    (hu : B o v v = 𝟙) :
    (((𝟙 + -l)*l) * B o v x) * B o v x ≤ B o (C o a d x) (C o a d x) := by
  let t := B o v x
  let g := (𝟙 + -l)*l
  let y := S o t (C o a d v)
  have hcv : B o (C o a d v) (C o a d v) = g := by
    rw [p3og_angle_sample o a d l v v hv,hu,mul_one]
  have hyx : B o y (C o a d x) = (g*t)*t := by
    unfold y
    rw [omegaHaarCompletion_pair_scale_left,p3og_angle_sample o a d l v x hv]
    change t*(g*t) = (g*t)*t
    exact mul_comm _ _
  have hyy : B o y y = (g*t)*t := by
    unfold y
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hcv]
    change t*(t*g) = (g*t)*t
    calc
      _ = t*(g*t) := congrArg (fun r : TreeR QStar => t*r) (mul_comm t g)
      _ = _ := mul_comm _ _
  have hz := omegaHaarCompletion_pair_nonneg o (D o (C o a d x) y)
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_comm o (C o a d x) y,
    hyx,hyy,add_neg_cancel,neg_zero,add_zero] at hz
  have hh := TreeR.add_le_add_right ((g*t)*t) hz
  rw [zero_add,add_assoc,neg_add_cancel,add_zero] at hh
  exact hh

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3og_angle_sample
#print axioms LocalStar.Rootless.p3og_angle_energy
#print axioms LocalStar.Rootless.p3og_angle_unit_lower
