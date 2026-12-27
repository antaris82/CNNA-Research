import JoinedTriangles
import Phase3_0251.CR270e0dabHaarScreen
import Phase3_0220.CL218NativeCompoundFrame
import Phase3_0236.CL234Alternate

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.Rootless.JoinedStar LocalStar.Rootless.SharedTicks
open LocalStar.Rootless.StarResonance LocalStar.Rootless.Interleave

namespace CNNA.StarTriangle

local notation "o" => TreeN.zero
local notation "k" => TreeN.one
local notation "F" => TreeR QStar
variable (p : OmegaNode o) (i : Child (r248Arity o))
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "G" => omegaHaarCompletion_neg p
local notation "Z" => omegaHaarCompletion_zero p
local notation "U" => W0 p
local notation "V" => W1 p i
local notation "J" => childMirror p o k
local notation "R" => lost p i
local notation "L" => reading p i
set_option maxHeartbeats 550000
set_option maxRecDepth 4096

local notation "X" => a p i
local notation "Y" => b p i
local notation "T" => c p i
local notation "A" => omegaHaarCompletion_add p
local notation "S" => omegaHaarCompletion_scale p
local notation "r" => HaarScreen.root

def phase (w : H → H) (x : H) := S r (D (w x) (w (w x)))

theorem rotation_square (w : H → H)
    (hd : ∀ x y, w (D x y) = D (w x) (w y))
    (hs : ∀ x, w (S r x) = S r (w x)) (x : H) (h : w (w (w x)) = x)
    (hc : ∀ z, B z (w (w x)) + B z (w x) = -B z x) :
    phase p w (phase p w x) = G x := by
    unfold phase
    rw [hs,hd,h,hs,hd]
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_neg_right,← mul_neg,← left_distrib,neg_add,neg_neg]
    have g : (B z (w (w x)) + -B z x) + (-B z x + B z (w x)) =
        HaarScreen.three * -(B z x) := by
        rw [add_comm (-B z x) (B z (w x)),add_add_add_comm,hc,
            HaarScreen.three_eq,right_distrib,right_distrib,one_mul,add_assoc]
    rw [h,g,← mul_assoc,← mul_assoc,HaarScreen.normalized,one_mul]

theorem parent_square : phase p U (phase p U X) = G X := by
    obtain ⟨h,g,j⟩ := rotate p i
    apply rotation_square p U (Alternate.w_diff p) (NativeCompoundFrame.turn_scale p o k r)
    · rw [h,g,j]
    · intro z
      rw [h,g,a,b,c,omegaHaarCompletion_pair_difference_right,
          omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
          add_add_add_comm,add_assoc]
      simp only [neg_add,neg_neg,add_assoc,add_comm]
      rw [← add_assoc,add_neg_cancel,zero_add]

theorem child_scale (x : H) : V (S r x) = S r (V x) := by
    unfold W1
    rw [omegaHaarCompletion_rebase_scale,NativeCompoundFrame.turn_scale,
        omegaHaarCompletion_rebase_scale]

theorem child_square : phase p V (phase p V (D X (V X))) = G (D X (V X)) := by
    apply rotation_square p V (Alternate.v_diff p i) (child_scale p i)
    · rw [Alternate.v_diff,Alternate.v_diff,Alternate.v_diff,child_cycle]
    · intro z
      rw [Alternate.v_diff,Alternate.v_diff,child_cycle,omegaHaarCompletion_pair_difference_right,
          omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
          add_add_add_comm]
      simp only [neg_add,neg_neg,add_assoc,add_comm,add_left_comm,add_neg_cancel,zero_add]

theorem oriented_child : J (phase p V X) = G (phase p V X) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [← child_self,phase,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_difference_right,child_self,child_self,(child_swap p i).1,
        (child_swap p i).2,omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_difference_right,← mul_neg,neg_add,neg_neg,add_comm (B z (V (V X)))]

theorem active_child : phase p V X ≠ Z := by
    intro h
    apply (child_distinct p i).2.2
    apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
    have hn : r ≠ 𝟘 := by
        intro he
        have g := HaarScreen.normalized
        rw [he,zero_mul,zero_mul] at g
        exact TreeR.lt_irrefl _ (g ▸ (TreeR.zero_lt_one (K := QStar)))
    apply omegaHaarCompletion_pair_ext p
    intro z
    have hh := congrArg (B z) h
    rw [phase,omegaHaarCompletion_pair_scale_right] at hh
    apply TreeR.mul_left_cancel_of_ne hn
    rw [hh,omegaHaarCompletion_pair_zero_right,mul_zero]

theorem phase_escape (u v w : F) : phase p V X ≠ A (S u X) (A (S v Y) (S w T)) := by
    intro h
    have hz : B R (phase p V X) = 𝟘 := by
        rw [phase,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,
            (child_zero p i).1,(child_zero p i).2,neg_zero,zero_add,mul_zero]
    have he := oriented_child p i
    rw [h] at hz he
    rw [zero_on_plane p i u v w hz,← h] at he
    apply active_child p i
    apply omegaHaarCompletion_pair_ext p
    intro z
    have hg := congrArg (B z) he
    rw [omegaHaarCompletion_pair_neg_right] at hg
    apply TreeR.mul_left_cancel_of_ne two_ne
    rw [omegaHaarCompletion_pair_zero_right,mul_zero,omegaRealTwo_mul_eq_add]
    exact (congrArg (fun y => B z (phase p V X) + y) hg).trans (add_neg_cancel _)

end CNNA.StarTriangle
