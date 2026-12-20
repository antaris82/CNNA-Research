import Phase3_0221.CL219StarStride
import Phase3_0220.CL218CrossingSpan

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.StarResonance
open PolyId StarCompression StarStride VisibleStride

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

def childMirror (p : N) (k m : TreeN) (x : H p) : H p :=
    D p (S p t (star p k m x)) x

theorem child_read (p : N) (k m : TreeN) (x y : H p) :
    B p x (childMirror p k m y) = t*B p x (star p k m y) + -B p x y := by
    unfold childMirror
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]

theorem child_self (p : N) (k m : TreeN) (x y : H p) :
    B p (childMirror p k m x) y = B p x (childMirror p k m y) := by
    rw [child_read]
    unfold childMirror
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,star_pair]

theorem child_orthogonal (p : N) (k m : TreeN) (x y : H p) :
    B p (childMirror p k m x) (childMirror p k m y) = B p x y := by
    rw [child_read,omegaHaarCompletion_pair_comm _ _ (star p k m y),
      child_read,← star_pair,star_idem,omegaHaarCompletion_pair_comm p _ x,
      child_self,child_read,omegaRealTwo_mul_eq_add (B p x (star p k m y)),add_assoc,add_neg_cancel,add_zero,
      neg_add,neg_neg,← add_assoc,← omegaRealTwo_mul_eq_add,add_neg_cancel,zero_add]

theorem read_recurrence (p : N) (k m : TreeN) (x : H p) :
    P p (Q p k) (turn p k m (turn p k m x)) =
        D p (S p t (P p (Q p k) (turn p k m (P p (Q p k) (turn p k m x))))) (P p (Q p k) x) := by
    let a := Q p k
    let M := childMirror p k m
    change P p a (R p a (M (R p a (M x)))) =
        D p (S p t (P p a (R p a (M (P p a (R p a (M x))))))) (P p a x)
    rw [omegaHaarCompletion_reminimize_reflection,omegaHaarCompletion_reminimize_reflection,
        omegaHaarCompletion_reminimize_reflection]
    apply omegaHaarCompletion_pair_ext p
    intro u
    unfold M
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,← child_self,
        omegaHaarCompletion_pair_reflection_right,child_orthogonal,child_self,
        omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_selfAdjoint,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]

theorem turn_difference (p : N) (k m : TreeN) (x y : H p) :
    turn p k m (D p x y) = D p (turn p k m x) (turn p k m y) := by
    let a := Q p k
    let M := childMirror p k m
    change R p a (M (D p x y)) = D p (R p a (M x)) (R p a (M y))
    apply omegaHaarCompletion_pair_ext p
    intro u
    unfold M
    rw [← omegaHaarCompletion_reflection_selfAdjoint,← child_self,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        child_self,child_self,omegaHaarCompletion_reflection_selfAdjoint,
        omegaHaarCompletion_reflection_selfAdjoint]

theorem quarter (k m : TreeN) (hq : gain k m + gain k m + (gain k m + gain k m) = 𝟙) :
    t*slope (ofQ (gain k m)) = -𝟙 := by
    have h := congrArg (fun r : QStar => ofQ r) hq
    simp only [ofQ_add,ofQ_one] at h
    unfold slope
    rw [left_distrib,mul_neg,mul_one,omegaRealTwo_mul_eq_add,omegaRealTwo_mul_eq_add,h]
    change 𝟙 + -(𝟙+𝟙) = -𝟙
    rw [neg_add,← add_assoc,add_neg_cancel,zero_add]

theorem active (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (hq : gain k m + gain k m + (gain k m + gain k m) = 𝟙) (f : (J k) → F) (c : F) :
    S p t (P p (Q p k) (turn p k m (S p c (visible p k f)))) = S p (-c) (visible p k f) := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    unfold turn
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_reminimize_reflection,
        omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_reminimize_scale,visible_fixed,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_scale_right,← omegaHaarCompletion_reminimize_selfAdjoint,← star_pair,
        omegaHaarCompletion_pair_scale_right,star_pair,omegaHaarCompletion_reminimize_selfAdjoint,
        compression p k m (TreeN.le_of_lt hkm),omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right]
    let r := B p u (visible p k f)
    have h : t * (t * (c * (ofQ (gain k m) * r)) + -(c*r)) =
        (t*slope (ofQ (gain k m))) * (c*r) := by
        unfold slope
        rw [mul_left_comm c,mul_assoc t (t*ofQ (gain k m) + -𝟙),right_distrib,neg_mul,
            one_mul,mul_assoc]
    rw [h,quarter k m hq,neg_mul,one_mul,neg_mul]

private theorem diff_zero (p : N) (x : H p) : D p x (Z p) = x := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,
        neg_zero,add_zero]

theorem hidden_triple (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (hq : gain k m + gain k m + (gain k m + gain k m) = 𝟙)
    (x : H p) (hx : P p (Q p k) x = Z p) :
    P p (Q p k) (turn p k m (turn p k m (turn p k m x))) = Z p := by
    obtain ⟨f,hf⟩ := crossing_span p k m hkm x hx
    have h₁ : P p (Q p k) (turn p k m x) = S p t (visible p k f) := by
        unfold turn
        rw [omegaHaarCompletion_reminimize_reflection,omegaHaarCompletion_reminimize_difference,
            omegaHaarCompletion_reminimize_scale,hf,hx,diff_zero]
    have h₂ : P p (Q p k) (turn p k m (turn p k m x)) = S p (-t) (visible p k f) := by
        rw [read_recurrence,h₁,hx,diff_zero,active p k m hkm hq]
    rw [read_recurrence,h₂,active p k m hkm hq,neg_neg,h₁]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

theorem factor (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (hq : gain k m + gain k m + (gain k m + gain k m) = 𝟙) (x : H p) :
    P p (Q p k) (turn p k m (turn p k m (turn p k m x))) =
        P p (Q p k) (turn p k m (turn p k m (turn p k m (P p (Q p k) x)))) := by
    have hx : P p (Q p k) (D p x (P p (Q p k) x)) = Z p := by
        rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem]
        exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
    have h := hidden_triple p k m hkm hq _ hx
    rw [turn_difference,turn_difference,turn_difference,omegaHaarCompletion_reminimize_difference] at h
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mp h

theorem triple_factor (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (hq : gain k m + gain k m + (gain k m + gain k m) = 𝟙) (n : TreeN) (x : H p) :
    P p (Q p k) (orbit p k m ((s TreeN.two)*n) x) =
        P p (Q p k) (orbit p k m ((s TreeN.two)*n) (P p (Q p k) x)) := by
    let W := turn p k m
    induction n with
    | nil => exact (omegaHaarCompletion_reminimize_idem p _ _).symm
    | cons i n ih =>
      cases i
      change P p (Q p k) (orbit p k m ((s TreeN.two)*(s n)) x) =
          P p (Q p k) (orbit p k m ((s TreeN.two)*(s n)) (P p (Q p k) x))
      rw [TreeN.mul_succ]
      let a := (s TreeN.two)*n
      have ht (y : H p) : orbit p k m (s TreeN.two + a) y =
          W (W (W (orbit p k m a y))) := by
          change orbit p k m (s (s (s o)) + a) y = _
          rw [TreeN.succ_add,TreeN.succ_add,TreeN.succ_add,TreeN.zero_add]
          rfl
      rw [ht,ht]
      unfold W
      rw [factor p k m hkm hq (orbit p k m a x),factor p k m hkm hq (orbit p k m a (P p (Q p k) x))]
      change P p (Q p k) (orbit p k m a x) = P p (Q p k) (orbit p k m a (P p (Q p k) x)) at ih
      rw [ih]

theorem triples (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (hq : gain k m + gain k m + (gain k m + gain k m) = 𝟙) (n : TreeN) :
    ∃ L : H p → H p, ∀ x, P p (Q p k) (orbit p k m ((s TreeN.two)*n) x) = L (P p (Q p k) x) :=
    ⟨fun y => P p (Q p k) (orbit p k m ((s TreeN.two)*n) y),triple_factor p k m hkm hq n⟩

end LocalStar.Rootless.StarResonance
