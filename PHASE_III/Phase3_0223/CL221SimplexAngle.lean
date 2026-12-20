import Phase3_0223.CL221StarPeriod

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.SimplexAngle
open StarPeriod StarCompression StarResonance SComplex

local notation "o" => TreeN.zero
local notation "k₃" => TreeN.one
local notation "m₉" => StarSampling.seven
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
local notation "J" => Child (r248Arity k₃)
local notation "V" => ffMCSibV
local notation "W" => turn
local notation "h₂" => ofQ r242HalfQ
local notation "h₄" => ofQ r242QuarterQ

theorem arity_gap : TreeN.PathLT k₃ m₉ := by decide +kernel

theorem unit (p : N) (i : J) : B p (V p k₃ i) (V p k₃ i) = 𝟙 := r249_eval_unit p k₃ [] i

theorem fixed (p : N) (i : J) : P p (Q p k₃) (V p k₃ i) = V p k₃ i := r249_eval_fixed p k₃ [] i

theorem turned_unit (p : N) (i : J) : B p (W p k₃ m₉ (V p k₃ i)) (W p k₃ m₉ (V p k₃ i)) = 𝟙 := by
    rw [turn_pair,unit]

theorem half_scalar : h₂ * t = 𝟙 := by
    rw [mul_comm,omegaRealTwo_mul_eq_add,← ofQ_add,r242_half_twice,ofQ_one]

theorem quarter_scalar : -h₂ * -h₂ = h₄ := by
    rw [neg_mul_neg,← ofQ_mul,r242_half_sq]

theorem sibling_angle (p : N) (i j : J) (h : i ≠ j) : B p (V p k₃ i) (V p k₃ j) = -h₂ := by
    have hh : inv (r249M k₃) = r242HalfQ := by
        apply mul_left_cancel' (TField.natCast_succ_ne_zero (K := QStar) k₃)
        change r249M k₃ * inv (r249M k₃) = r249M k₃ * r242HalfQ
        rw [mul_inv_cancel' (TField.natCast_succ_ne_zero (K := QStar) k₃)]
        change 𝟙 = (𝟙 + (𝟙 + 𝟘)) * r242HalfQ
        rw [add_zero,right_distrib,one_mul,r242_half_twice]
    rw [ff_ew_sibling_visible_gram p k₃ i j h,hh,ofQ_neg]

theorem column (p : N) (i : J) :
    visible p k₃ (fun j => ofQ (pt i j)) = V p k₃ i := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    unfold visible
    rw [p3b_finite_linear_sum_pair,sumRL_pt_mem (Child.nodup_enum _) (Child.mem_enum _ i)]

theorem projection (p : N) (i : J) :
    P p (Q p k₃) (W p k₃ m₉ (V p k₃ i)) = S p (-h₂) (V p k₃ i) := by
    have he := active p k₃ m₉ arity_gap StarSampling.ternary_nine (fun j => ofQ (pt i j)) 𝟙
    rw [column,omegaHaarCompletion_scale_one] at he
    have hg := congrArg (S p h₂) he
    rw [omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,half_scalar,
        omegaHaarCompletion_scale_one,mul_neg,mul_one] at hg
    exact hg

theorem turn_pairing (p : N) (i : J) (x : H p) (hx : P p (Q p k₃) x = x) :
    B p x (W p k₃ m₉ (V p k₃ i)) = -h₂ * B p x (V p k₃ i) := by
    have h := omegaHaarCompletion_reminimize_selfAdjoint p (Q p k₃) x (W p k₃ m₉ (V p k₃ i))
    rw [hx,projection,omegaHaarCompletion_pair_scale_right] at h
    exact h

theorem temporal_angle (p : N) (i : J) : B p (V p k₃ i) (W p k₃ m₉ (V p k₃ i)) = -h₂ := by
    rw [turn_pairing p i _ (fixed p i),unit,mul_one]

theorem other_pairing (p : N) (i j : J) (h : i ≠ j) :
    B p (V p k₃ j) (W p k₃ m₉ (V p k₃ i)) = h₄ := by
    rw [turn_pairing p i _ (fixed p j),sibling_angle p j i (Ne.symm h),quarter_scalar]

theorem visible_energy (p : N) (i : J) :
    B p (P p (Q p k₃) (W p k₃ m₉ (V p k₃ i))) (P p (Q p k₃) (W p k₃ m₉ (V p k₃ i))) = h₄ := by
    rw [projection,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        unit,mul_one,quarter_scalar]

theorem hidden_energy (p : N) (i : J) :
    let x := W p k₃ m₉ (V p k₃ i)
    let y := D p x (P p (Q p k₃) x)
    B p y y = 𝟙 + -h₄ := by
    let x := W p k₃ m₉ (V p k₃ i)
    have h : B p (P p (Q p k₃) x) x = h₄ := by
        have hg := omegaHaarCompletion_reminimize_selfAdjoint p (Q p k₃) (P p (Q p k₃) x) x
        rw [omegaHaarCompletion_reminimize_idem,visible_energy] at hg
        exact hg
    change B p (D p x (P p (Q p k₃) x)) (D p x (P p (Q p k₃) x)) = _
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,← omegaHaarCompletion_reminimize_selfAdjoint p (Q p k₃) x x,
        h,visible_energy,add_neg_cancel,neg_zero,add_zero,turned_unit]

theorem quarter_ne_one : h₄ ≠ 𝟙 := by
    have hh : r242HalfQ < (𝟙 : QStar) := by
        have h := TOField.lt_add_of_pos_right (x := r242HalfQ) (eps_pos (K := QStar) k₃)
        change r242HalfQ < r242HalfQ + r242HalfQ at h
        rw [r242_half_twice] at h
        exact h
    have h := TOField.mul_lt_mul_of_pos_left (eps_pos (K := QStar) k₃) hh
    change r242HalfQ*r242HalfQ < r242HalfQ*𝟙 at h
    rw [r242_half_sq,mul_one] at h
    intro he
    exact TOField.ne_of_lt (TOField.lt_trans h hh) (ofQ_injective (he.trans ofQ_one.symm))

theorem not_visible (p : N) (i : J) (x : H p) (hx : P p (Q p k₃) x = x) :
    W p k₃ m₉ (V p k₃ i) ≠ x := by
    intro he
    have h := visible_energy p i
    rw [he,hx,← he,turned_unit] at h
    exact quarter_ne_one h.symm

theorem not_permutation (p : N) (i j : J) :
    W p k₃ m₉ (V p k₃ i) ≠ V p k₃ j := not_visible p i _ (fixed p j)

theorem third (p : N) (i : J) : triple p k₃ m₉ (V p k₃ i) = V p k₃ i := by
    rw [← column p i,triple_visible p k₃ m₉ arity_gap StarSampling.ternary_nine]

theorem second (p : N) (i : J) :
    W p k₃ m₉ (W p k₃ m₉ (V p k₃ i)) = R p (Q p k₃) (W p k₃ m₉ (V p k₃ i)) := by
    have hr : R p (Q p k₃) (V p k₃ i) = V p k₃ i := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_reflection_right,fixed,omegaRealTwo_mul_eq_add,
          add_assoc,add_neg_cancel,add_zero]
    have h (x : H p) : W p k₃ m₉ (R p (Q p k₃) (W p k₃ m₉ x)) = R p (Q p k₃) x := by
        let a := Q p k₃
        let M := childMirror p k₃ m₉
        change R p a (M (R p a (R p a (M x)))) = R p a x
        rw [omegaHaarCompletion_reflection_involution]
        have he : M (M x) = x := by
            apply omegaHaarCompletion_pair_ext p
            intro z
            unfold M
            rw [← child_self,child_orthogonal]
        rw [he]
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [← turn_pair p k₃ m₉ z (W p k₃ m₉ (W p k₃ m₉ (V p k₃ i))),
        ← turn_pair p k₃ m₉ z (R p (Q p k₃) (W p k₃ m₉ (V p k₃ i))),h,hr]
    exact congrArg (B p (W p k₃ m₉ z)) (third p i)

theorem same_read (p : N) (i : J) :
    P p (Q p k₃) (W p k₃ m₉ (W p k₃ m₉ (V p k₃ i))) =
        P p (Q p k₃) (W p k₃ m₉ (V p k₃ i)) := by
    rw [second,omegaHaarCompletion_reminimize_reflection]

theorem distinct_phases (p : N) (i : J) :
    W p k₃ m₉ (W p k₃ m₉ (V p k₃ i)) ≠ W p k₃ m₉ (V p k₃ i) := by
    intro he
    have ht := third p i
    unfold triple at ht
    rw [he,he] at ht
    exact not_permutation p i i ht

theorem temporal_triangle (p : N) (i : J) :
    let a := V p k₃ i
    let b := W p k₃ m₉ a
    let c := W p k₃ m₉ b
    B p a a = 𝟙 ∧ B p b b = 𝟙 ∧ B p c c = 𝟙 ∧
      B p a b = -h₂ ∧ B p b c = -h₂ ∧ B p c a = -h₂ := by
    refine ⟨unit p i,turned_unit p i,?_,temporal_angle p i,?_,?_⟩
    · rw [turn_pair,turned_unit]
    · rw [turn_pair,temporal_angle]
    · rw [← turn_pair p k₃ m₉]
      change B p (triple p k₃ m₉ (V p k₃ i)) (W p k₃ m₉ (V p k₃ i)) = -h₂
      rw [third,temporal_angle]

theorem same_angle_distinct_target (p : N) (i j : J) (h : i ≠ j) :
    B p (V p k₃ i) (V p k₃ j) = B p (V p k₃ i) (W p k₃ m₉ (V p k₃ i)) ∧
        W p k₃ m₉ (V p k₃ i) ≠ V p k₃ j :=
    ⟨(sibling_angle p i j h).trans (temporal_angle p i).symm,not_permutation p i j⟩

theorem second_not_visible (p : N) (i : J) (y : H p) (hy : P p (Q p k₃) y = y) :
    W p k₃ m₉ (W p k₃ m₉ (V p k₃ i)) ≠ y := by
    intro he
    have hu := visible_energy p i
    rw [← same_read,he,hy,← he,turn_pair,turned_unit] at hu
    exact quarter_ne_one hu.symm

theorem opposite_hidden (p : N) (i : J) :
    let b := W p k₃ m₉ (V p k₃ i)
    let c := W p k₃ m₉ b
    D p c (P p (Q p k₃) c) = D p (P p (Q p k₃) b) b := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [same_read,second,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_reflection_right,
        omegaRealTwo_mul_eq_add,add_comm _ (-B p z (W p k₃ m₉ (V p k₃ i))),
        ← add_assoc,add_assoc,add_neg_cancel,add_zero,add_comm]
end LocalStar.Rootless.SimplexAngle
