import NativeMixEntry

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.NativeMixTurn
open PolyId

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "M" => ffOutletRankReflection
local notation "t" => omegaRealTwo
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

def z (p : N) (b f : H p) (beta : F) : H p := D p b (S p beta f)
def plane (p : N) (b f : H p) (beta x y : F) : H p :=
    A p (S p x (z p b f beta)) (S p y f)

def mass (beta : F) : F := 𝟙 + -(beta*beta)
def a (beta : F) : F := t*(beta*beta) + -𝟙
def k (beta : F) : F := t*beta
def aa (beta : F) : F := t*(a beta*a beta) + -𝟙
def kk (beta : F) : F := t*(a beta*k beta)

theorem z_pair_b (p : N) (b f : H p) (beta : F)
    (hb : B p b b = 𝟙) (hbf : B p b f = beta) :
    B p b (z p b f beta) = mass beta := by
    unfold z mass
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,hb,hbf]

theorem z_pair_f (p : N) (b f : H p) (beta : F)
    (hf : B p f f = 𝟙) (hbf : B p b f = beta) :
    B p f (z p b f beta) = 𝟘 := by
    unfold z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_comm p f b,hbf,hf,mul_one,add_neg_cancel]

theorem f_flip (p : N) (b f : H p) (beta x y : F)
    (hf : B p f f = 𝟙) (hbf : B p b f = beta) :
    M p t f (plane p b f beta x y) = plane p b f beta x (-y) := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    unfold ffOutletRankReflection plane
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
      z_pair_f p b f beta hf hbf,hf,mul_zero,mul_one,zero_add,
      omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,omegaRealTwo_mul_eq_add,
      right_distrib,neg_add,add_assoc,← add_assoc (y * B p w f),add_neg_cancel,zero_add,neg_mul]

theorem b_flip (p : N) (b f : H p) (beta x y : F)
    (hb : B p b b = 𝟙) (hbf : B p b f = beta) :
    M p t b (plane p b f beta x y) =
      plane p b f beta (a beta*x + -(k beta*y)) (-(mass beta*k beta*x) + -(a beta*y)) := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    unfold ffOutletRankReflection plane
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
      z_pair_b p b f beta hb hbf,hbf,
      omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right]
    unfold z mass a k
    repeat first | rw [omegaHaarCompletion_pair_difference_right] | rw [omegaHaarCompletion_pair_scale_right]
    rw [omegaRealTwo_mul_eq_add (beta*beta),omegaRealTwo_mul_eq_add beta,omegaRealTwo_mul_eq_add]
    let V := PE.var o
    let W := PE.var (s o)
    let X := PE.var (s (s o))
    let Y := PE.var (s (s (s o)))
    let E := PE.var (s (s (s (s o))))
    let Z := V + -(E*W)
    let C := (E*E+E*E) + -PE.one
    let K := E+E
    let T := PE.one + -(E*E)
    let I := X*T + Y*E
    have hc : polyCheck (X*Z+Y*W + -((I+I)*V))
      ((C*X + -(K*Y))*Z + (-(T*K*X)+ -(C*Y))*W) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [B p w b,B p w f,x,y,beta]) hc

def turn (p : N) (b f : H p) (x : H p) : H p := M p t f (M p t b x)

theorem turn_plane (p : N) (b f : H p) (beta x y : F)
    (hb : B p b b = 𝟙) (hf : B p f f = 𝟙) (hbf : B p b f = beta) :
    turn p b f (plane p b f beta x y) =
      plane p b f beta (a beta*x + -(k beta*y)) (mass beta*k beta*x + a beta*y) := by
    unfold turn
    rw [b_flip p b f beta x y hb hbf, f_flip p b f beta _ _ hf hbf,neg_add,neg_neg,neg_neg]

theorem double_coords (beta x y : F) :
    (a beta*(a beta*x + -(k beta*y)) + -(k beta*(mass beta*k beta*x + a beta*y))) =
      aa beta*x + -(kk beta*y) ∧
    (mass beta*k beta*(a beta*x + -(k beta*y)) + a beta*(mass beta*k beta*x + a beta*y)) =
      mass beta*kk beta*x + aa beta*y := by
    unfold a k aa kk mass
    have ht : (t : F) = 𝟙+𝟙 := rfl
    rw [ht]
    let E := PE.var o
    let X := PE.var (s o)
    let Y := PE.var (s (s o))
    let W := PE.one+PE.one
    let T := PE.one + -(E*E)
    let C := W*(E*E)+ -PE.one
    let K := W*E
    let L := W*(C*C)+ -PE.one
    let K2 := W*(C*K)
    constructor
    · have h : polyCheck (C*(C*X + -(K*Y)) + -(K*(T*K*X+C*Y)))
        (L*X + -(K2*Y)) = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [beta,x,y]) h
    · have h : polyCheck (T*K*(C*X + -(K*Y)) + C*(T*K*X+C*Y))
        (T*K2*X + L*Y) = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [beta,x,y]) h

theorem double_plane (p : N) (b f : H p) (beta x y : F)
    (hb : B p b b = 𝟙) (hf : B p f f = 𝟙) (hbf : B p b f = beta) :
    turn p b f (turn p b f (plane p b f beta x y)) =
      plane p b f beta (aa beta*x + -(kk beta*y)) (mass beta*kk beta*x + aa beta*y) := by
    rw [turn_plane p b f beta x y hb hf hbf,turn_plane p b f beta _ _ hb hf hbf,
      (double_coords beta x y).1,(double_coords beta x y).2]

theorem double_defect (beta : F) :
    𝟙 + -(aa beta*aa beta) = mass beta*(kk beta*kk beta) := by
    unfold aa kk mass a k
    have ht : (t : F) = 𝟙+𝟙 := rfl
    rw [ht]
    let E := PE.var o
    let W := PE.one+PE.one
    let T := PE.one + -(E*E)
    let C := W*(E*E)+ -PE.one
    let K := W*E
    let L := W*(C*C)+ -PE.one
    let K2 := W*(C*K)
    have h : polyCheck (PE.one + -(L*L)) (T*(K2*K2)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [beta]) h

end LocalStar.Rootless.NativeMixTurn
