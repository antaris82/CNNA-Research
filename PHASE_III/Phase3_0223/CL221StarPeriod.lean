import Phase3_0221.CL219StarSampling

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.StarPeriod
open StarCompression StarResonance StarStride StarSampling

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "t" => omegaRealTwo
local notation "Q" => r249Base
local notation "J" k => Child (r248Arity k)

def triple (p : N) (k m : TreeN) (x : H p) : H p := turn p k m (turn p k m (turn p k m x))

theorem turn_pair (p : N) (k m : TreeN) (x y : H p) :
    B p (turn p k m x) (turn p k m y) = B p x y := by
    change B p (R p (Q p k) (childMirror p k m x)) (R p (Q p k) (childMirror p k m y)) = _
    rw [omegaHaarCompletion_reflection_pair,child_orthogonal]

theorem triple_pair (p : N) (k m : TreeN) (x y : H p) :
    B p (triple p k m x) (triple p k m y) = B p x y := by
    unfold triple
    rw [turn_pair,turn_pair,turn_pair]

theorem reverse_pair (p : N) (k m : TreeN) (x y : H p) :
    B p x (triple p k m y) = B p (R p (Q p k) (triple p k m (R p (Q p k) x))) y := by
    let a := Q p k
    let M := childMirror p k m
    change B p x (R p a (M (R p a (M (R p a (M y)))))) =
        B p (R p a (R p a (M (R p a (M (R p a (M (R p a x)))))))) y
    unfold M
    rw [omegaHaarCompletion_reflection_involution,← omegaHaarCompletion_reflection_selfAdjoint,
        ← child_self,← omegaHaarCompletion_reflection_selfAdjoint,← child_self,
        ← omegaHaarCompletion_reflection_selfAdjoint,← child_self]

theorem triple_scale (p : N) (k m : TreeN) (c : F) (x : H p) :
    triple p k m (S p c x) = S p c (triple p k m x) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [reverse_pair,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,reverse_pair]

theorem triple_difference (p : N) (k m : TreeN) (x y : H p) :
    triple p k m (D p x y) = D p (triple p k m x) (triple p k m y) := by
    unfold triple
    rw [turn_difference,turn_difference,turn_difference]

theorem projected (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (hq : StarSampling.four (gain k m) = 𝟙) (x : H p) :
    P p (Q p k) (triple p k m x) = P p (Q p k) (triple p k m (P p (Q p k) x)) :=
    factor p k m hkm hq x

theorem projected_pair (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (hq : StarSampling.four (gain k m) = 𝟙) (x y : H p) :
    B p x (triple p k m (P p (Q p k) y)) = B p (P p (Q p k) (triple p k m x)) y := by
    rw [reverse_pair,← omegaHaarCompletion_reminimize_selfAdjoint,
        omegaHaarCompletion_reminimize_reflection,projected p k m hkm hq,
        omegaHaarCompletion_reminimize_reflection,← projected p k m hkm hq]

theorem triple_parent (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (hq : StarSampling.four (gain k m) = 𝟙) (x : H p) :
    P p (Q p k) (triple p k m x) = triple p k m (P p (Q p k) x) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [projected p k m hkm hq,← omegaHaarCompletion_reminimize_selfAdjoint,
        projected_pair p k m hkm hq,projected_pair p k m hkm hq,← projected p k m hkm hq]

theorem triple_reflection (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (hq : StarSampling.four (gain k m) = 𝟙) (x : H p) :
    triple p k m (R p (Q p k) x) = R p (Q p k) (triple p k m x) := by
    unfold omegaHaarCompletion_reflection
    rw [triple_difference,triple_scale,triple_parent p k m hkm hq]

theorem triple_self (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (hq : StarSampling.four (gain k m) = 𝟙) (x y : H p) :
    B p x (triple p k m y) = B p (triple p k m x) y := by
    rw [reverse_pair,triple_reflection p k m hkm hq,omegaHaarCompletion_reflection_involution]

theorem sixth (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (hq : StarSampling.four (gain k m) = 𝟙) (x : H p) :
    triple p k m (triple p k m x) = x := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [triple_self p k m hkm hq,triple_pair]

theorem visible_read (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (hq : StarSampling.four (gain k m) = 𝟙) (f : (J k) → F) (x : H p) :
    B p (visible p k f) (triple p k m x) = B p (visible p k f) x := by
    have hr := recurrence p k m (TreeN.le_of_lt hkm) f
    unfold triple
    rw [hr (turn p k m x),hr x,StarResonance.quarter k m hq,neg_mul,one_mul,
        neg_mul,one_mul,neg_add,neg_neg,neg_neg,add_comm,← add_assoc,neg_add_cancel,zero_add]

theorem triple_visible (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (hq : StarSampling.four (gain k m) = 𝟙) (f : (J k) → F) :
    triple p k m (visible p k f) = visible p k f := by
    apply omegaHaarCompletion_pair_ext p
    intro x
    rw [triple_self p k m hkm hq,omegaHaarCompletion_pair_comm,
      visible_read p k m hkm hq,omegaHaarCompletion_pair_comm]

theorem triple_child_reflection (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (hq : StarSampling.four (gain k m) = 𝟙) (x : H p) :
    triple p k m (childMirror p k m x) = childMirror p k m (triple p k m x) := by
    have h (y : H p) : childMirror p k m y = R p (Q p k) (turn p k m y) :=
        (omegaHaarCompletion_reflection_involution p (Q p k) (childMirror p k m y)).symm
    rw [h,h,triple_reflection p k m hkm hq]
    rfl

private theorem scale_two_injective (p : N) (x y : H p) (h : S p t x = S p t y) : x = y := by
    have hh : r242HalfQ + r242HalfQ = 𝟙 := (eps_succ_add (K := QStar) o).trans eps_zero
    have he : ofQ r242HalfQ * t = 𝟙 := by
        rw [mul_comm,omegaRealTwo_mul_eq_add,← ofQ_add,hh,ofQ_one]
    have hc := congrArg (S p (ofQ r242HalfQ)) h
    rw [omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,he,
        omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_one] at hc
    exact hc

theorem triple_children (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (hq : StarSampling.four (gain k m) = 𝟙) (x : H p) :
    triple p k m (star p k m x) = star p k m (triple p k m x) := by
    have h := triple_child_reflection p k m hkm hq x
    unfold childMirror at h
    rw [triple_difference,triple_scale] at h
    apply scale_two_injective p
    apply omegaHaarCompletion_pair_ext p
    intro z
    have he := congrArg (B p z) h
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right] at he
    exact add_right_cancel he

theorem triple_detail (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (hq : StarSampling.four (gain k m) = 𝟙) (f : (J k) → F) :
    triple p k m (detail p k m f) = detail p k m f := by
    unfold detail
    rw [triple_difference,triple_scale,triple_children p k m hkm hq,triple_visible p k m hkm hq]

theorem triple_transfer (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (hq : StarSampling.four (gain k m) = 𝟙) (f : (J k) → F) :
    triple p k m (transfer p k m f) = transfer p k m f := by
    unfold transfer
    rw [triple_scale,triple_detail p k m hkm hq]

end LocalStar.Rootless.StarPeriod
