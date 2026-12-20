import Phase3_0089.NamedEdgeMask
import Phase3_0227.CL225StarTail
import Phase3_0228.CL226LateWords

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.SignMask

local notation "N" => OmegaNode TreeN.zero
local notation "J" => OmegaOrientedEdge TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "D" => r73HaarSqDist
local notation "F" => TreeR QStar
local notation "U" => r163EdgeUnit
local notation "G" => omegaHaarCompletion_neg
local notation "C" => r164EdgeCoord

def sign (b : Bool) (x : F) : F := if b then -x else x

def row (a : N) (u : N) : Bool := decide (a = u)

def mask (p : N) (f : N → Bool) := p3cmEdgeMask p (fun e => !(f e.1))

def flip (p : N) (f : N → Bool) (x : H p) :=
  omegaHaarCompletion_difference p (omegaHaarCompletion_scale p omegaRealTwo (mask p f x)) x

theorem coord (p : N) (f : N → Bool) (x : H p) (e : J) :
    C p (flip p f x) e = sign (f e.1) (C p x e) := by
  unfold flip mask
  change B p _ (U p e) = _
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left]
  change omegaRealTwo * C p (p3cmEdgeMask p _ x) e + -(C p x e) = _
  rw [p3cm_edge_mask_coord]
  cases h : f e.1 with
  | true =>
    change omegaRealTwo * (𝟘 : F) + -(C p x e) = -(C p x e)
    rw [mul_zero,zero_add]
  | false =>
    change omegaRealTwo * C p x e + -(C p x e) = C p x e
    rw [omegaRealTwo_mul_eq_add,add_assoc,add_neg_cancel,add_zero]

theorem square (p : N) (f : N → Bool) (x : H p) : flip p f (flip p f x) = x := by
  apply r164EdgeCoord_ext p
  intro e
  rw [coord,coord]
  cases f e.1 with
  | true => exact neg_neg _
  | false => rfl

theorem self (p : N) (f : N → Bool) (x y : H p) : B p (flip p f x) y = B p x (flip p f y) := by
  unfold flip mask
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
    p3cm_edge_mask_selfAdjoint p _ x y]

theorem pair (p : N) (f : N → Bool) (x y : H p) : B p (flip p f x) (flip p f y) = B p x y := by
  rw [self,square]

theorem edge (p : N) (f : N → Bool) (e : J) :
    flip p f (U p e) = if f e.1 then G p (U p e) else U p e := by
  apply r164EdgeCoord_ext p
  intro d
  rw [coord]
  by_cases he : d = e
  · subst d
    cases f e.1 with
    | true => exact (omegaHaarCompletion_pair_neg_left p _ _).symm
    | false => rfl
  · have h : C p (U p e) d = 𝟘 := r163EdgeUnit_pair_distinct p e d he
    have hg : C p (G p (U p e)) d = 𝟘 := by
      unfold r164EdgeCoord at *
      rw [omegaHaarCompletion_pair_neg_left,h,neg_zero]
    rw [h]
    have hz (b : Bool) : sign b 𝟘 = 𝟘 := by cases b; exact rfl; exact neg_zero
    rw [hz]
    cases f e.1 with
    | true => exact hg.symm
    | false => exact h.symm

theorem combine (p : N) (f g : N → Bool) (x : H p) :
    flip p f (flip p g x) = flip p (fun a => xor (f a) (g a)) x := by
  apply r164EdgeCoord_ext p
  intro e
  rw [coord,coord,coord]
  cases f e.1 <;> cases g e.1
  · rfl
  · rfl
  · rfl
  · exact neg_neg _

theorem commute (p : N) (f g : N → Bool) (x : H p) :
    flip p f (flip p g x) = flip p g (flip p f x) := by
  rw [combine,combine]
  have h : (fun a => xor (f a) (g a)) = (fun a => xor (g a) (f a)) := by
    funext a
    cases f a <;> cases g a <;> rfl
  rw [h]

theorem none (p : N) (x : H p) : flip p (fun _ => false) x = x := by
  apply r164EdgeCoord_ext p
  intro e
  rw [coord]
  rfl

theorem unit_gap (p : N) (e : J) :
    D p (U p e) (G p (U p e)) = (𝟙 + 𝟙) + (𝟙 + 𝟙) := by
  unfold r73HaarSqDist
  rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_neg_left,neg_neg,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_neg_right,neg_neg,r163EdgeUnit_pair_self]

theorem sq_symm (p : N) (x y : H p) : D p x y = D p y x := by
  rw [← r86C_haarDist_square,← r86C_haarDist_square,r87C_haarDist_comm]

theorem iso (p : N) (L : H p → H p) (h : ∀ x y, B p (L x) (L y) = B p x y) (x y : H p) :
    D p (L x) (L y) = D p x y := by
  unfold r73HaarSqDist
  rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
  simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,h]

end LocalStar.Rootless.SignMask
