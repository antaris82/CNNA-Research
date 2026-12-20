import Phase3_0223.CL221StarPeriod

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.StarSupport
open StarCompression StarResonance StarPeriod

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "t" => omegaRealTwo
local notation "Q" => r249Base

def residual (p : N) (k m : TreeN) (x : H p) : H p := D p (triple p k m x) x

theorem residual_zero (p : N) (k m : TreeN)
    (hD : ∀ x, P p (Q p k) (triple p k m x) = P p (Q p k) x) (x : H p) :
    P p (Q p k) (residual p k m x) = Z p := by
    unfold residual
    rw [omegaHaarCompletion_reminimize_difference,hD]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

theorem residual_turn (p : N) (k m : TreeN) (x : H p) :
    turn p k m (residual p k m x) = residual p k m (turn p k m x) := by
    unfold residual
    rw [turn_difference]
    rfl

theorem residual_read (p : N) (k m : TreeN)
    (hD : ∀ x, P p (Q p k) (triple p k m x) = P p (Q p k) x) (z x : H p) :
    B p z (turn p k m (residual p k m x)) = -B p (childMirror p k m z) (residual p k m x) := by
    have hz : P p (Q p k) (childMirror p k m (residual p k m x)) = Z p := by
        rw [← omegaHaarCompletion_reminimize_reflection]
        change P p (Q p k) (turn p k m (residual p k m x)) = Z p
        rw [residual_turn,residual_zero p k m hD]
    change B p z (R p (Q p k) (childMirror p k m (residual p k m x))) = _
    rw [omegaHaarCompletion_pair_reflection_right,hz,omegaHaarCompletion_pair_zero_right,
      mul_zero,zero_add,child_self]

theorem residual_square (p : N) (k m : TreeN)
    (hD : ∀ x, P p (Q p k) (triple p k m x) = P p (Q p k) x) (x : H p) :
    turn p k m (turn p k m (residual p k m x)) = residual p k m x := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [residual_turn,residual_read p k m hD,← residual_turn,residual_read p k m hD,
        neg_neg,child_self,child_orthogonal]

private theorem two_cancel (a b : F) (h : t*a = t*b) : a = b := by
    have hh : r242HalfQ + r242HalfQ = 𝟙 := (eps_succ_add (K := QStar) o).trans eps_zero
    have he : ofQ r242HalfQ * t = 𝟙 := by
        rw [mul_comm,omegaRealTwo_mul_eq_add,← ofQ_add,hh,ofQ_one]
    have hc := congrArg (fun y => ofQ r242HalfQ * y) h
    change ofQ r242HalfQ * (t*a) = ofQ r242HalfQ * (t*b) at hc
    rw [← mul_assoc,← mul_assoc,he,one_mul,one_mul] at hc
    exact hc

theorem support (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (hq : StarSampling.four (gain k m) = 𝟙)
    (hD : ∀ x, P p (Q p k) (triple p k m x) = P p (Q p k) x) (x : H p) :
    P p (Q p k) (residual p k m x) = Z p ∧ star p k m (residual p k m x) = residual p k m x := by
    refine ⟨residual_zero p k m hD x,?_⟩
    apply omegaHaarCompletion_pair_ext p
    intro z
    have hx : B p z (triple p k m (residual p k m x)) = -B p z (residual p k m x) := by
        unfold residual
        rw [triple_difference,sixth p k m hkm hq,omegaHaarCompletion_pair_difference_right,
            omegaHaarCompletion_pair_difference_right,neg_add,neg_neg,add_comm]
    have hy : B p z (turn p k m (residual p k m x)) = -B p z (residual p k m x) := by
        unfold triple at hx
        rw [residual_square p k m hD] at hx
        exact hx
    rw [residual_read p k m hD,child_self,child_read] at hy
    have hz := congrArg Neg.neg hy
    rw [neg_neg,neg_neg] at hz
    apply two_cancel
    exact (add_right_cancel (c := -B p z (residual p k m x)) (by
        rw [hz,omegaRealTwo_mul_eq_add,add_assoc,add_neg_cancel,add_zero]))

theorem fixes_kernel (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (hq : StarSampling.four (gain k m) = 𝟙)
    (hD : ∀ x, P p (Q p k) (triple p k m x) = P p (Q p k) x) (x : H p)
    (hx : star p k m x = Z p) : triple p k m x = x := by
    have hs := (support p k m hkm hq hD x).2
    apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
    change residual p k m x = Z p
    apply (omegaHaarCompletion_pair_definite p _).mp
    have h₁ : B p (residual p k m x) x = 𝟘 := by
        rw [← hs,star_pair,hx,omegaHaarCompletion_pair_zero_right]
    have h₂ : B p (residual p k m x) (triple p k m x) = 𝟘 := by
        rw [← hs,star_pair,← triple_children p k m hkm hq,hx,triple_self p k m hkm hq,
          omegaHaarCompletion_pair_zero_right]
    have h₃ (u : H p) : B p u (residual p k m x) = B p u (triple p k m x) + -B p u x :=
        omegaHaarCompletion_pair_difference_right p _ _ _
    rw [h₃,h₂,h₁,neg_zero,zero_add]

theorem adjacent_abstract (p : N) (E A C : H p → H p)
    (hE : ∀ x y, B p (E x) y = B p x (E y))
    (hA : ∀ x, A (A x) = x)
    (hAS : ∀ x y, B p x (A y) = B p (A x) y)
    (hAdj : ∀ x, E (D p (A x) x) = D p (A x) x)
    (hInv : ∀ x, C (C x) = x)
    (hPair : ∀ x y, B p (C x) (C y) = B p x y)
    (hFix : ∀ x, E (C x) = E x) (x : H p) :
    A (C x) = C (A x) ∧ A (C (A (C x))) = x := by
    have hc (z y : H p) : B p z (C y) = B p (C z) y := by
        rw [← hPair z (C y),hInv]
    have hb (z y : H p) : B p z (A (C y)) + -B p z (C y) = B p z (A y) + -B p z y := by
        rw [hAS,hAS,← omegaHaarCompletion_pair_difference_left,
            ← omegaHaarCompletion_pair_difference_left,← hAdj,hE,hE,hFix]
    have hCom (y : H p) : A (C y) = C (A y) := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        have h := hb y z
        rw [omegaHaarCompletion_pair_comm _ y (A (C z)),← hAS,
          ← hc,omegaHaarCompletion_pair_comm _ y (C z),← hc,
          omegaHaarCompletion_pair_comm _ y (A z),← hAS,
          omegaHaarCompletion_pair_comm _ y z] at h
        exact add_right_cancel ((hb z y).trans h.symm)
    exact ⟨hCom x, by rw [hCom x,hInv,hA]⟩

theorem adjacent (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (hq : StarSampling.four (gain k m) = 𝟙)
    (hD : ∀ x, P p (Q p k) (triple p k m x) = P p (Q p k) x)
    (C : H p → H p) (hInv : ∀ x, C (C x) = x)
    (hPair : ∀ x y, B p (C x) (C y) = B p x y)
    (hE : ∀ x, star p k m (C x) = star p k m x) (x : H p) :
    triple p k m (C x) = C (triple p k m x) ∧ triple p k m (C (triple p k m (C x))) = x :=
    adjacent_abstract p (star p k m) (triple p k m) C (star_pair p k m)
        (sixth p k m hkm hq) (triple_self p k m hkm hq)
        (fun y => (support p k m hkm hq hD y).2) hInv hPair hE x

end LocalStar.Rootless.StarSupport
