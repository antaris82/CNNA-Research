import Phase3_0263.FixedEdgeReturn

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.FixedEdgeMatrix
open EdgeReturn StarCompression StarResonance PolyId SComplex

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "t" => omegaRealTwo
local notation "J" k => Child (r248Arity k)

variable (p : N) (k m : TreeN) (i j : J k)
local notation "X" => root p k j
local notation "W" => turn p k m
local notation "T" => block p k m
local notation "a" => signal p k i
local notation "g" => mode p k i
local notation "d" => shift p k m i
local notation "v" => jump p k m i
local notation "r" => trace k m

theorem initial_mode :
    g X = ofQ ((𝟙 + -inv (r249P k)) * (pt i.idx j.idx + -inv (r249P k))) := by
  unfold mode root
  rw [omegaHaarCompletion_pair_comm,r183RootProjectorEntry p p k j i]

theorem first_mode : g (W X) = -g X := by
  have hz : star p k m X = omegaHaarCompletion_zero p :=
    RootLayer.star_root p k m j.idx
  rw [mode_turn,child_read,hz,omegaHaarCompletion_pair_zero_right,mul_zero,zero_add]
  rfl

theorem first_jump (hk : TreeN.PathLE k m) :
    v X = -(t*(t*(t*(ofQ (gain k m)*g X)))) := by
  rw [split,EdgeReturn.step,EdgeReturn.step,mode_recurrence p k m i hk,first_mode]
  let z := PE.var o
  let b := PE.var TreeN.one
  let u := PE.one + PE.one
  have hp : polyCheck (u*((u*(u*z + -PE.one))*(-b) + -b) + u*(-b))
      (-(u*(u*(u*(z*b))))) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [ofQ (gain k m),g X]) hp

theorem odd_jump (hk : TreeN.PathLE k m) : v (W X) = r * v X := by
  rw [split,split,shift_recurrence p k m i hk,EdgeReturn.step,EdgeReturn.step,mode_recurrence p k m i hk,
    first_mode]
  let z := PE.var o
  let b := PE.var TreeN.one
  let u := PE.one + PE.one
  have hp : polyCheck ((z*(u*(z*(-b) + -b)) + -(u*(-b))) + u*(z*(-b) + -b))
      (z*(u*(z*(-b) + -b) + u*(-b))) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [r,g X]) hp

theorem second_jump (hk : TreeN.PathLE k m) :
    v (T X) = (r*r + -𝟙) * v X := by
  unfold block
  rw [jump_recurrence p k m i hk,odd_jump p k m i j hk,← mul_assoc,right_distrib,
    neg_mul,one_mul]

def shape (c : F) : TreeN → F × F × F
  | .nil => (𝟘,𝟙,c*c + -𝟙)
  | .cons ⟨⟩ n =>
    let z := shape c n
    (z.1+z.2.1,z.2.2,(c*c + -t)*z.2.2 + -z.2.1)

theorem entries (hk : TreeN.PathLE k m) (n : TreeN) :
    let y := UnaryPath.iterate T n X
    let z := shape r n
    a y = a X + z.1 * v X ∧
    v y = z.2.1 * v X ∧ v (T y) = z.2.2 * v X := by
  induction n with
  | nil =>
    change a X = a X + 𝟘 * v X ∧ v X = 𝟙 * v X ∧
      v (T X) = (r*r + -𝟙) * v X
    rw [zero_mul,add_zero,one_mul]
    exact ⟨rfl,rfl,second_jump p k m i j hk⟩
  | cons h n ih =>
    cases h
    let y := UnaryPath.iterate T n X
    let z := shape r n
    change a (T y) = a X + (z.1+z.2.1)*v X ∧
      v (T y) = z.2.2 * v X ∧
      v (T (T y)) = ((r*r + -t)*z.2.2 + -z.2.1)*v X
    have h₀ : a y = a X + z.1*v X := ih.1
    have h₁ : v y = z.2.1*v X := ih.2.1
    have h₂ : v (T y) = z.2.2*v X := ih.2.2
    refine ⟨?_,h₂,?_⟩
    · have h₃ : a (T y) = a y + v y := by
        unfold jump
        rw [← add_assoc,add_comm (a y) (a (T y)),add_assoc,add_neg_cancel,add_zero]
      rw [h₃,h₀,h₁,right_distrib,add_assoc]
    · rw [even_recurrence p k m i hk,h₂,h₁,right_distrib ((r*r + -t)*z.2.2),
        neg_mul,← mul_assoc]

theorem exact_edge_entry (hk : TreeN.PathLE k m) (n : TreeN) :
    a (UnaryPath.iterate T n X) =
    a X + (shape r n).1 *
      (-(t*(t*(t*(ofQ (gain k m) *
        ofQ ((𝟙 + -inv (r249P k)) * (pt i.idx j.idx + -inv (r249P k)))))))) := by
  rw [(entries p k m i j hk n).1,first_jump p k m i j hk,initial_mode p k i j]

end LocalStar.Rootless.FixedEdgeMatrix
