import Unit15Product
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit.Transport
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => ffDRPPhaseReady
local notation "Q" => ffDRPPhaseRecord
local notation "V" => R180ComplexVector
local notation "C" => r173RotationCoord
local notation "L" => ffLateralLimit
local notation "I" => ffDRPRegisterSite
local notation "J" => c109Half
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable (p : N) (g : FFLateralSite)
local notation "M" => r169Frame

theorem frame_sum (c t : F) (x y z w : H p) :
    M p (A p x y) (A p z w) c t = A p (M p x z c t) (M p y w c t) := by
    apply omegaHaarCompletion_pair_ext p
    intro v
    simp only [r169Frame_pair_right,omegaHaarCompletion_pair_add_right,left_distrib]
    exact add_add_add_comm _ _ _ _

theorem frame_swap (c t a b : F) (x y z w : H p) :
    M p (M p x y a b) (M p z w a b) c t = M p (M p x z c t) (M p y w c t) a b := by
    apply omegaHaarCompletion_pair_ext p
    intro v
    simp only [r169Frame_pair_right,left_distrib]
    rw [add_add_add_comm,mul_left_comm c a,mul_left_comm t a,mul_left_comm c b,mul_left_comm t b]

theorem frame_undo (c t : F) (h : c*c+t*t=𝟙) (x y : H p) :
    M p (M p x y c t) (M p y x c (-t)) c (-t) = x := by
    apply omegaHaarCompletion_pair_ext p
    intro v
    simp only [r169Frame_pair_right,left_distrib,neg_mul,mul_neg,neg_neg]
    rw [add_assoc,← add_assoc (c*(t*_)),mul_left_comm c t,add_neg_cancel,zero_add,
        ← mul_assoc c,← mul_assoc t,← right_distrib,h,one_mul]

theorem reverse_angle (c t : F) (h : c*c+t*t=𝟙) : c*c+(-t)*(-t) = 𝟙 := by
    rw [neg_mul,mul_neg,neg_neg,h]

theorem frame_dual (c t : F) (x y z w : H p) :
    B p (M p x y c t) z + B p (M p y x c (-t)) w =
      B p x (M p z w c (-t)) + B p y (M p w z c t) := by
    simp only [r169Frame_pair_left,r169Frame_pair_right]
    rw [add_assoc,add_comm (c*B p y w),add_comm (t*B p y z),add_assoc,add_assoc]

theorem frame_form (c t : F) (h : c*c+t*t=𝟙) (x y z w : H p) :
    B p (M p x y c t) (M p z w c t) + B p (M p y x c (-t)) (M p w z c (-t)) =
      B p x z + B p y w := by
    have e := frame_undo p c (-t) (reverse_angle c t h) w z
    rw [neg_neg] at e
    rw [frame_dual,frame_undo p c t h,e]

theorem frame_arm (c t a b : F) (v : H p) :
    M p (S p a v) (S p b v) c t = S p (c*a+t*b) v := by
    rw [r169Frame,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,
        omegaHaarCompletion_scale_add_scalar]

end CNNA.PaperEUnit.Transport
