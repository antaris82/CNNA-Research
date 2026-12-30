import Boundaries
import Phase3_0013.SpectralOrientation
import Phase3_0174.GenesisDtNOrientation

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.WordPolar

local notation "O" => TreeN.zero
local notation "N" => OmegaNode O
local notation "E" => OmegaOrientedEdge O

def next (e : E) (j : TreeN) : E := (omegaStep O e.1 e.2,j)
def previous (e : E) : E := (omegaParent O e.1,omegaIncoming O e.1)

theorem word_direction (v : N) (w : Word TreeN) (c : TreeN) :
        omegaParent O (omegaDescend O v (c::w)) = omegaDescend O v w ∧
        omegaIncoming O (omegaDescend O v (c::w)) = c :=
    ⟨omegaParent_step _ _ _,omegaIncoming_step _ _ _⟩

theorem recover_parent (e : E) (j : TreeN) : previous (next e j) = e :=
    Prod.ext (omegaParent_step _ _ _) (omegaIncoming_step _ _ _)

theorem recover_edge (e : E) : next (previous e) e.2 = e :=
    Prod.ext (omegaStep_parent _ _) rfl

theorem ordered_witness (p v : N) {b : TreeN} {i j : Child b}
        (h : TreeN.PathLT i.idx j.idx) :
        let e := r163EdgeUnit p (v,i.idx)
        let f := r163EdgeUnit p (v,j.idx)
        omegaHaarCompletion_pair p f (ffGenesisDtNJ p v i j e) = 𝟙 ∧
        omegaHaarCompletion_pair p f (ffGenesisDtNJ p v j i e) = -𝟙 :=
    (ff_dtn_order_retained_by_history p v h).2.2

section
variable {p : N} {l m : OmegaHaarAnchorIndex}
local notation "A" => omegaHaarCompletion_add p
local notation "S" => omegaHaarCompletion_scale p
local notation "V" => R174Vector p

def act (D : R252RankData p l m) (z : C) (X : V) : V :=
    A (S z.1 X) (S z.2 (r252J D X))

def frame (D : R252RankData p l m) (v : C) : V := r252Plane D v.1 v.2

theorem action (D : R252RankData p l m) (z v : C) :
        act D z (frame D v) = frame D (z*v) := by
    unfold act frame
    rw [r252_J_plane]
    change A (S z.1 (r252Plane D v.1 v.2)) (S z.2 (r252Plane D (-v.2) v.1)) =
        r252Plane D (z.1*v.1 + -(z.2*v.2)) (z.2*v.1+z.1*v.2)
    unfold r252Plane omegaHaarSpectralPlane
    rw [omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_add,
        omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,
        omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,mul_neg,
        omegaHaarCompletion_scale_add_scalar,omegaHaarCompletion_scale_add_scalar]
    apply omegaHaarCompletion_pair_ext p
    intro Y
    simp only [omegaHaarCompletion_pair_add_right]
    rw [add_add_add_comm]
    exact congrArg (fun t => _ + t) (add_comm _ _)

theorem faithful (D : R252RankData p l m) {z w : C}
        (h : act D z (frame D 𝟙) = act D w (frame D 𝟙)) : z = w := by
    rw [action,action,mul_one,mul_one] at h
    obtain ⟨h₁,h₂⟩ := r252_plane_injective D z.1 z.2 w.1 w.2 h
    exact Prod.ext h₁ h₂

theorem root_operator (D : R252RankData p l m) (d : R) (v : C) :
        act D (root d) (act D (root d) (frame D v)) = S d (frame D v) := by
    rw [action,action,← mul_assoc,real_square,← action]
    change A (S d (frame D v)) (S 𝟘 _) = _
    rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

theorem sector_factor (D : R252RankData p l m) (a b c u : R) (ha : a*u = 𝟙) (z v : C) :
        act D (eval₂ (real a) (real b) (real c) z) (frame D v) =
        S a (act D (z + -first a b c u) (act D (z + -second a b c u) (frame D v))) := by
    rw [(quadratic a b c u ha).2.2.2.2 z,action,action,action,mul_assoc,mul_assoc]
    rw [← action D (real a)]
    change A (S a _) (S 𝟘 _) = _
    rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

theorem reversed_action (D : R252RankData p l m) (z : C) (X : V) :
        A (S z.1 X) (S z.2 (p3mForwardSpectralJ D X)) = act D (r173RotationInv z) X := by
    unfold p3mForwardSpectralJ act r173RotationInv
    apply omegaHaarCompletion_pair_ext p
    intro Y
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_neg_right]
    change _ = _ + omegaHaarCompletion_pair p Y (S (-z.2) (r252J D X))
    rw [omegaHaarCompletion_pair_scale_right,
        mul_neg,neg_mul]

theorem forward_root (D : R252RankData p l m) (d : R) (v : C) :
        let w := r173RotationInv (root d)
        act D w (act D w (frame D v)) = S d (frame D v) := by
    dsimp only
    rw [action,action,← mul_assoc,← conj_mul,real_square,conj_real,← action]
    change A (S d (frame D v)) (S 𝟘 _) = _
    rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

end
end CNNA.WordPolar

namespace CNNA.WordPolar
open LocalStar.Rootless

theorem path_factor (p : OmegaNode TreeN.zero) (q r : TreeN) (hq : TreeN.PathLT q r)
        (x : Child (r248Arity q)) (ρ : R248Word q) (a b c : R) (h : ApartW a) (z v : C) :
        let D := r252PathData p q r hq x ρ
        let u := rinv a h
        act D (eval₂ (real a) (real b) (real c) z) (frame D v) =
        omegaHaarCompletion_scale p a
            (act D (z + -first a b c u) (act D (z + -second a b c u) (frame D v))) :=
    sector_factor (r252PathData p q r hq x ρ) a b c _ (TreeR.mul_rinv a h) z v

end CNNA.WordPolar
