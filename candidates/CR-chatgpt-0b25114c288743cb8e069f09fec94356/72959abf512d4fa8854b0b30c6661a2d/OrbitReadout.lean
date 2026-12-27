import SiblingProbes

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

open StarCompression
variable (j : Child (r248Arity o))
local notation "W" => ReverseRead.witness p i
local notation "W'" => ReverseRead.witness p j
local notation "R'" => lost p j
local notation "t" => omegaRealTwo
local notation "I" => ffMCSibV p o i
local notation "I'" => ffMCSibV p o j
local notation "m" => StarSampling.seven
local notation "proj" => omegaHaarCompletion_reminimize p

local notation "P" => oddParent p i
local notation "P'" => second p i (oddParent p i)
local notation "Q" => oddChild p i
local notation "E" => evenChild p i

theorem witness_odd : B W' P = 𝟘 := by
    have e := child_self p o k W' Y
    rw [fixed_witness,(reflect p i).2.1] at e
    rw [oddParent,omegaHaarCompletion_pair_difference_right,e,add_neg_cancel]

theorem witness_shift : B W' P' = 𝟘 := by
    have g (y : H) : B W' y = B W' (E0 p y) := by
        have h : B (E0 p W') y = B W' (E0 p y) := star_pair p o k _ _
        rwa [shared_fixed p j _ (ReverseRead.picked p j)] at h
    rw [g P',shared_static,← g P,witness_odd]

theorem witness_child : B W (V X) = -out ∧ B W (V (V X)) = -out := by
    have he := StrictChoice.lower_pair p i W (V (V X))
    rw [child_cycle,omegaHaarCompletion_pair_comm p (V W),ReverseRead.visible p i X (shared_axis p i),
        witness_axis,← omegaRealTwo_mul_eq_add,← mul_assoc,neg_mul,SimplexAngle.half_scalar,
        neg_mul,one_mul] at he
    have hg := child_self p o k W (V X)
    rw [fixed_witness,(child_swap p i).1] at hg
    exact ⟨hg.trans he.symm,he.symm⟩

theorem witness_silent : B W E = 𝟘 ∧ B W Q = 𝟘 := by
    constructor
    · rw [evenChild,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
          omegaHaarCompletion_pair_comm p W X,witness_axis,(witness_child p i).1,
          (witness_child p i).2,← neg_add,add_neg_cancel]
    · rw [oddChild,omegaHaarCompletion_pair_difference_right,(witness_child p i).1,
          (witness_child p i).2,add_neg_cancel]

theorem triple_active {x : F} (h : x ≠ 𝟘) : x + (x + x) ≠ 𝟘 := by
    have g : HaarScreen.three ≠ 𝟘 := by
        intro he
        have e := HaarScreen.normalized
        rw [he,mul_zero] at e
        exact TreeR.lt_irrefl _ (e ▸ (TreeR.zero_lt_one (K := QStar)))
    have e := product_active g h
    rwa [HaarScreen.three_eq,right_distrib,right_distrib,one_mul,add_assoc] at e

theorem sibling_even (hji : j ≠ i) : B W' E ≠ 𝟘 ∧ B W' Q = 𝟘 := by
    constructor
    · rw [evenChild,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
          other_visible p i j hji,other_visible p i j hji,other_visible p i j hji,
          sibling_axis p i j hji]
      exact triple_active (negative_active (twice_active out_nonzero))
    · rw [oddChild,omegaHaarCompletion_pair_difference_right,other_visible p i j hji,
          other_visible p i j hji,other_visible p i j hji,add_neg_cancel]

theorem hidden_even : B R E = 𝟘 ∧ B R Q = 𝟘 := by
    constructor
    · rw [evenChild,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
          (signed_axis p i).1,(child_zero p i).1,(child_zero p i).2,zero_add,zero_add]
    · rw [oddChild,omegaHaarCompletion_pair_difference_right,(child_zero p i).1,
          (child_zero p i).2,add_neg_cancel]

theorem other_even (hji : j ≠ i) : B R' E = 𝟘 ∧ B R' Q = 𝟘 := by
    have hx : B R' X = 𝟘 := by
        have e : B (E0 p R') X = B R' (E0 p X) := star_pair p o k _ _
        rw [Interleave.hidden,shared_axis,omegaHaarCompletion_pair_zero_left] at e
        exact e.symm
    constructor
    · rw [evenChild,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
          other_hidden p i j hji,other_hidden p i j hji,other_hidden p i j hji,hx,zero_add,zero_add]
    · rw [oddChild,omegaHaarCompletion_pair_difference_right,other_hidden p i j hji,
          other_hidden p i j hji,other_hidden p i j hji,add_neg_cancel]

theorem hidden_shift : B R P ≠ 𝟘 ∧ B R P' = -(B R P) := by
    constructor
    · rw [oddParent,omegaHaarCompletion_pair_difference_right,(signed_axis p i).2.1]
      exact twice_active (negative_active (signed_axis p i).2.2)
    · rw [second_self,flip_three,omegaHaarCompletion_pair_neg_left]

theorem other_shift (hji : j ≠ i) : B R' P ≠ 𝟘 ∧ B R' P' = B R' P := by
    constructor
    · rw [opposite_parent p i j hji]
      exact negative_active (hidden_shift p i).1
    · rw [second,triple]
      rw [other_hidden p i j hji,other_hidden p i j hji,other_hidden p i j hji]

end CNNA.StarTriangle
