import StarTriangle
import Phase3_0239.CL237StrictChoice
import Phase3_0212.SiblingOrder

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

open StarCompression ListOps
local notation "P" => D0 p
local notation "Q" => D1 p i
local notation "X" => ffMCSibV p o i
local notation "W" => ReverseRead.witness p i
local notation "t" => omegaRealTwo
local notation "M" => E0 p
local notation "T" => a p i

theorem projected_turn (x : H) : P (U x) = P (J x) :=
    omegaHaarCompletion_reminimize_reflection p _ _

theorem dark_two : P (U (U R)) = Z := by
    have h := projected_turn p (U R)
    rw [mirror_one] at h
    apply omegaHaarCompletion_pair_ext p
    intro w
    have hh := congrArg (B w) h
    unfold D0 at hh ⊢
    rw [omegaHaarCompletion_reminimize_neg,omegaHaarCompletion_pair_neg_right] at hh
    rw [omegaHaarCompletion_pair_zero_right]
    apply TreeR.mul_left_cancel_of_ne two_ne
    rw [omegaRealTwo_mul_eq_add,mul_zero]
    exact (congrArg (fun y => B w (P (U (U R))) + y) hh).trans (add_neg_cancel _)

theorem root_pair (u v : H) (h : B u X = B v X) : B u (P R) = B v (P R) := by
    have hl := projected_turn p (U (U R))
    rw [cycle] at hl
    have ee (w : H) : B w (P R) = t * B w (P (M (U (U R)))) := by
        rw [hl]
        unfold D0 E0
        rw [← omegaHaarCompletion_reminimize_selfAdjoint,child_read,
            omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_selfAdjoint]
        have e : P (U (U R)) = Z := dark_two p i
        unfold D0 at e
        rw [e,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
    have hc : P (M (U (U R))) = visible p o (crossing_coeff p o k (U (U R))) :=
        crossing_exact p o k (TreeN.zero_lt_succ _) _ (dark_two p i)
    rw [ee,ee,hc]
    apply congrArg (fun y : F => t * y)
    unfold visible
    rw [p3b_finite_linear_sum_pair,p3b_finite_linear_sum_pair]
    apply SComplex.sumRL_congr
    intro j _
    by_cases hj : i = j
    · subst j
      rw [h]
    · rw [ff_ew_sibling_binary_visible_neg p i j hj,omegaHaarCompletion_pair_scale_right,
          omegaHaarCompletion_pair_scale_right,h]

theorem test_equal : B W X = B (Q X) X := by
    have hw : B X W = ofQ (r248CEnergy o k) := by
        rw [← ff_ew_sibling_eta_eval]
        exact StarOverlap.cross_old p o k (TreeN.zero_le _) i old (TreeN.zero_lt_succ _)
    have hx : P X = X := r249_eval_fixed p o [] i
    have hp : B (P (Q X)) X = B (Q X) (P X) :=
        omegaHaarCompletion_reminimize_selfAdjoint p _ _ _
    have hu : B X X = 𝟙 := r249_eval_unit p o [] i
    rw [picked,omegaHaarCompletion_pair_scale_left,hu,mul_one,hx] at hp
    rw [omegaHaarCompletion_pair_comm,hw,hp]

theorem witness_one : B W (U R) = out := by
    have hw : B W R = 𝟘 := by
        have h : B (Q W) R = B W (Q R) := omegaHaarCompletion_reminimize_selfAdjoint p _ _ _
        rwa [ReverseRead.picked,hidden_shared,omegaHaarCompletion_pair_zero_right] at h
    have hg : B (Q X) R = 𝟘 := by
        have h : B (Q X) R = B X (Q R) := omegaHaarCompletion_reminimize_selfAdjoint p _ _ _
        rwa [hidden_shared,omegaHaarCompletion_pair_zero_right] at h
    have e (w : H) : B w (U R) = t * -(B w (P R)) + -(-(B w R)) := by
        change B w (omegaHaarCompletion_reflection p (r249Base p o) (J R)) = _
        rw [mirror_lost,omegaHaarCompletion_pair_reflection_right,
            omegaHaarCompletion_reminimize_neg,omegaHaarCompletion_pair_neg_right,
            omegaHaarCompletion_pair_neg_right]
        rfl
    have hs : B (Q X) (U R) = L (U R) := omegaHaarCompletion_reminimize_selfAdjoint p _ _ _
    rw [← released p i,← hs,e,e,hw,hg,root_pair p i _ _ (test_equal p i)]

theorem shared_axis : M T = T := by
    have hh := (reflect p i).1
    apply omegaHaarCompletion_pair_ext p
    intro w
    have h := congrArg (B w) hh
    rw [child_read] at h
    apply TreeR.mul_left_cancel_of_ne two_ne
    unfold E0
    have he := congrArg (fun u => u + B w T) h
    rw [add_assoc,neg_add_cancel,add_zero] at he
    rw [omegaRealTwo_mul_eq_add (B w T)]
    exact he

theorem witness_axis : B T W = out + out := by
    have hf := shared_fixed p i _ (ReverseRead.picked p i)
    have hh : J W = W := by
        apply omegaHaarCompletion_pair_ext p
        intro w
        unfold E0 at hf
        rw [child_read,hf,omegaRealTwo_mul_eq_add,add_assoc,add_neg_cancel,add_zero]
    have hr := child_self p o k W (U (U R))
    rw [hh,mirror_two,omegaHaarCompletion_pair_neg_right,witness_one] at hr
    rw [omegaHaarCompletion_pair_comm,a,omegaHaarCompletion_pair_difference_right,hr,
        witness_one,neg_neg]

theorem transverse : V T ≠ T := by
    intro h
    have he := StrictChoice.lower_pair p i T W
    rw [h,ReverseRead.visible p i T (shared_axis p i),witness_axis] at he
    have hk : -ofQ r242HalfQ * (out+out) = -out := by
        rw [← omegaRealTwo_mul_eq_add,← mul_assoc,neg_mul,SimplexAngle.half_scalar,neg_mul,one_mul]
    exact split_read (he.symm.trans hk)

end CNNA.StarTriangle
