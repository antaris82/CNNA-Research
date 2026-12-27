import ChildEscape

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
set_option maxHeartbeats 130000
set_option maxRecDepth 4096

local notation "X" => a p i
local notation "Y" => b p i
local notation "T" => c p i
local notation "A" => omegaHaarCompletion_add p
local notation "S" => omegaHaarCompletion_scale p

theorem child_cycle : V (V (V X)) = X := by
    have e (x : H) : V (V (V x)) = second p i x := rfl
    rw [e]
    apply omegaHaarCompletion_pair_ext p
    intro w
    have ep (x y : H) : B (E0 p x) y = B x (E0 p y) :=
        StarCompression.star_pair p o k x y
    rw [second_self,← shared_axis p i,← ep,shared_static,ep]

theorem child_swap : J (V X) = V (V X) ∧ J (V (V X)) = V X := by
    have e (x : H) : V (J (V x)) = J x := RetainedClock.shared_reverse p i x
    have h := e (V (V X))
    rw [child_cycle,(reflect p i).1] at h
    have g := e (V X)
    rw [← h] at g
    exact ⟨g.symm,h.symm⟩

theorem child_distinct : X ≠ V X ∧ X ≠ V (V X) ∧ V X ≠ V (V X) := by
    have e : X ≠ V (V X) := by
        intro h
        have g := congrArg V h
        rw [child_cycle] at g
        exact transverse p i g
    refine ⟨Ne.symm (transverse p i),e,fun h => ?_⟩
    have g := congrArg V h
    rw [child_cycle] at g
    exact e g.symm

theorem overlap : B R (U (U R)) = B R (U R) := by
    have he := StrictChoice.upper_pair p (U (U R)) R
    rw [cycle,omegaHaarCompletion_pair_comm p (U (U R))] at he
    exact he.symm

theorem signed_axis : B R X = 𝟘 ∧ B R Y = -(B R T) ∧ B R T ≠ 𝟘 := by
    have hf : B R T ≠ 𝟘 := by
        intro h
        have g : B (U R) T = 𝟘 := by
            rw [c,omegaHaarCompletion_pair_difference_right,
                StrictChoice.upper_pair,omegaHaarCompletion_pair_comm p (U R)]
            rw [c,omegaHaarCompletion_pair_difference_right] at h
            have hh := congrArg Neg.neg h
            rw [neg_add,neg_neg,neg_zero,add_comm] at hh
            exact hh
        have hz : T = Z := (omegaHaarCompletion_pair_definite p _).mp (by
            change B (D R (U R)) T = _
            rw [omegaHaarCompletion_pair_difference_left,h,g,neg_zero,zero_add])
        have he : R = U R := (omegaHaarCompletion_difference_zero_iff p _ _).mp hz
        exact out_nonzero ((reads p i).2.1.symm.trans ((congrArg L he.symm).trans (reads p i).1))
    refine ⟨?_,?_,hf⟩
    · rw [a,omegaHaarCompletion_pair_difference_right,overlap,add_neg_cancel]
    · rw [b,c,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        overlap,neg_add,neg_neg,add_comm]

theorem child_zero : B R (V X) = 𝟘 ∧ B R (V (V X)) = 𝟘 := by
    have e (u : H) (hu : B R u = 𝟘) : B R (V u) = 𝟘 := by
        have g := StrictChoice.lower_pair p i R u
        rw [Interleave.flip,omegaHaarCompletion_pair_neg_left,hu] at g
        have h := congrArg Neg.neg g
        rwa [neg_neg,neg_zero] at h
    have h := e X (signed_axis p i).1
    exact ⟨h,e (V X) h⟩

theorem zero_on_plane (u v w : F)
    (h : B R (A (S u X) (A (S v Y) (S w T))) = 𝟘) :
    J (A (S u X) (A (S v Y) (S w T))) = A (S u X) (A (S v Y) (S w T)) := by
    obtain ⟨ha,hb,hc⟩ := signed_axis p i
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,ha,mul_zero,zero_add,hb,mul_neg,add_comm] at h
    have hw : w = v := by
        apply TreeR.mul_left_cancel_of_ne hc
        rw [mul_comm _ w,mul_comm _ v]
        exact add_right_cancel (h.trans (add_neg_cancel _).symm)
    rw [hw]
    apply omegaHaarCompletion_pair_ext p
    intro z
    obtain ⟨hx,hy,ht⟩ := reflect p i
    rw [← child_self]
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        child_self,hx,hy,ht]
    rw [add_comm (v * B z T)]

theorem escape (u v w : F) :
    V X ≠ A (S u X) (A (S v Y) (S w T)) ∧
    V (V X) ≠ A (S u X) (A (S v Y) (S w T)) := by
    have hh (q : H) (hq : B R q = 𝟘) (hn : J q ≠ q)
        (he : q = A (S u X) (A (S v Y) (S w T))) : False := by
        rw [he] at hq hn
        exact hn (zero_on_plane p i u v w hq)
    obtain ⟨h,g⟩ := child_zero p i
    obtain ⟨hr,hs⟩ := child_swap p i
    have hd := (child_distinct p i).2.2
    exact ⟨hh _ h (fun e => hd (e.symm.trans hr)),hh _ g (fun e => hd (hs.symm.trans e))⟩

theorem noncommuting : J (V X) ≠ V (J X) := by
    rw [(child_swap p i).1,(reflect p i).1]
    exact Ne.symm (child_distinct p i).2.2

end CNNA.StarTriangle
