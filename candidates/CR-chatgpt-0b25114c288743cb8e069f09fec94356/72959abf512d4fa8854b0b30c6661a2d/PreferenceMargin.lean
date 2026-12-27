import WordTransport
import SignedResponseRead

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.Rootless.JoinedMean LocalStar.Rootless.JoinedStar
open LocalStar.Rootless.ContrastMemory LocalStar.Rootless.StrictChoice
open CNNA.RadiativeStability (dist dist_iso dist_nn read_positive read_negative)
open CNNA.SignedResponseRead

namespace CNNA.PreferenceMargin

local notation "o" => TreeN.zero
local notation "F" => TreeR QStar
variable (p : OmegaNode o) (i : Child (r248Arity o))
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "E" => omegaHaarCompletion_energy p
local notation "N" => r85D_energyNorm p
local notation "M" => keep p i
local notation "U" => W0 p
local notation "V" => W1 p i
local notation "abs" => SComplex.absR
local notation "run" => Alternate.execute p i
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

def value (x : H) := score p i (M x) (C p i x)

def bound (x y : H) := (N x + N y)*dist p x y

theorem norm_iso (f : H → H) (h : ∀ a b, B (f a) (f b) = B a b) (x : H) : N (f x) = N x := by
    unfold r85D_energyNorm
    rw [← omegaHaarCompletion_pair_self,h,omegaHaarCompletion_pair_self]

theorem bound_iso (f : H → H) (h : ∀ a b, B (f a) (f b) = B a b) (x y : H) :
    bound p (f x) (f y) = bound p x y := by
    rw [bound,bound,norm_iso p f h,norm_iso p f h,dist_iso p f h]

theorem contraction (x : H) : N (M x) ≤ N x := by
    apply r67C_le_of_sq_le _ _ (r85D_energyNorm_nonneg p x)
    rw [r85D_energyNorm_square,r85D_energyNorm_square]
    have h := TreeR.add_le_add_right (E (M x)) (omegaHaarCompletion_energy_nonneg p (C p i x))
    rw [zero_add,add_comm,split_energy] at h
    exact h

theorem part (z x y : H) : abs (B (M z) (D x y)) ≤ N z * dist p x y := by
    have g : abs (B (M z) (D x y)) ≤ N (M z) * N (D x y) := by
        apply r67C_le_of_sq_le _ _ (r84C_mul_nonneg (r85D_energyNorm_nonneg p _) (r85D_energyNorm_nonneg p _))
        rw [r85D_absR_square,← r84C_idP,r85D_energyNorm_square,r85D_energyNorm_square,
            ← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
        exact r61C_haarPair_cauchySchwarz p _ _
    apply TreeR.le_trans g
    rw [mul_comm,mul_comm (N z)]
    exact TreeR.mul_le_mul_of_nonneg_left (dist_nn p x y) (contraction p i z)

theorem identity (x y : H) :
    E (M x) + -E (M y) = B (M x) (D x y) + B (M y) (D x y) := by
    have hs (a b : H) : B (M a) b = B (M a) (M b) := by
        rw [M_self p i (M a) b,stops]
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        hs x x,hs x y,hs y x,hs y y,omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,
        omegaHaarCompletion_pair_comm p (M y) (M x),add_assoc,← add_assoc (-(B (M x) (M y))),
        neg_add_cancel,zero_add]

theorem mean_bound (x y : H) : abs (E (M x) + -E (M y)) ≤ bound p x y := by
    rw [identity,bound,right_distrib]
    exact TreeR.le_trans (SComplex.absR_add_le _ _) (TreeR.add_le_add (part p i x x y) (part p i y x y))

theorem error (x y : H) : abs (value p i x + -value p i y) ≤ bound p x y + bound p x y := by
    have h (z : H) : value p i z = E (M (U z)) + -E (M (V z)) := by
        rw [value,score,parent_read,child_read]
    have hu := mean_bound p i (U x) (U y)
    have hv := mean_bound p i (V x) (V y)
    rw [bound_iso p U (upper_pair p)] at hu
    rw [bound_iso p V (lower_pair p i)] at hv
    have he : value p i x + -value p i y =
        (E (M (U x)) + -E (M (U y))) + -(E (M (V x)) + -E (M (V y))) := by
        rw [h,h,neg_add,neg_neg,add_add_add_comm,neg_add,neg_neg]
    rw [he]
    have ht := SComplex.absR_add_le (E (M (U x)) + -E (M (U y))) (-(E (M (V x)) + -E (M (V y))))
    rw [SComplex.absR_neg] at ht
    exact TreeR.le_trans ht (TreeR.add_le_add hu hv)

end CNNA.PreferenceMargin
