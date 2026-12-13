import Phase3_0182.GenesisPrimitiveHistoryCapacity
import Phase3_0152.PrimitiveSeedTotality

open CSR CRing TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "G" => omegaHaarCompletion_neg
local notation "Cut" => OmegaHaarAnchorIndex

def ffEndpointCutSum (p : N) : List Cut → H p → H p
    | [], _ => Z p
    | a :: w, x => A p (P p a x) (ffEndpointCutSum p w x)

def ffEndpointDisjoint : List Cut → Prop
    | [] => True
    | a :: w => (∀ b, b ∈ w → R251EdgeDisjoint b a) ∧ ffEndpointDisjoint w

theorem ff_endpoint_sum_reflection (p : N) (a : Cut) (w : List Cut) (x : H p)
    (hh : ∀ b, b ∈ w → R251EdgeDisjoint b a) :
    ffEndpointCutSum p w (R p a x) = G p (ffEndpointCutSum p w x) := by
  induction w with
  | nil =>
      change Z p = G p (Z p)
      apply omegaHaarCompletion_pair_ext p
      intro u
      rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_zero_right,neg_zero]
  | cons b w ih =>
      change A p (P p b (R p a x)) (ffEndpointCutSum p w (R p a x)) =
        G p (A p (P p b x) (ffEndpointCutSum p w x))
      rw [ff_primitive_disjoint_reflect_read p b a (hh b (List.mem_cons_self ..)),
        ih (fun c hc => hh c (List.mem_cons_of_mem _ hc))]
      apply omegaHaarCompletion_pair_ext p
      intro u
      simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right,neg_add]

theorem ff_endpoint_disjoint_formula (p : N) (w : List Cut) (x : H p)
    (hh : ffEndpointDisjoint w) :
    p3psWord p w x = ffPrimitiveAlternating p w
      (D p x (S p omegaRealTwo (ffEndpointCutSum p w x))) := by
  induction w generalizing x with
  | nil =>
      change x = D p x (S p omegaRealTwo (Z p))
      rw [omegaHaarCompletion_scale_zeroVector]
      apply omegaHaarCompletion_pair_ext p
      intro u
      rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
  | cons a w ih =>
      change (∀ b, b ∈ w → R251EdgeDisjoint b a) ∧ ffEndpointDisjoint w at hh
      change p3psWord p w (R p a x) = ffPrimitiveAlternating p w
        (G p (D p x (S p omegaRealTwo (A p (P p a x) (ffEndpointCutSum p w x)))))
      rw [ih (R p a x) hh.2,ff_endpoint_sum_reflection p a w x hh.1]
      apply congrArg (ffPrimitiveAlternating p w)
      unfold omegaHaarCompletion_reflection
      apply omegaHaarCompletion_pair_ext p
      intro u
      simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_add_right]
      rw [mul_neg,neg_neg,neg_add,neg_neg,CSR.left_distrib,
        add_comm (omegaRealTwo * B p u (P p a x)) (-(B p u x)),add_assoc]

theorem ff_endpoint_disjoint_region (p : N) (a : Cut) (w : List Cut) (x : H p)
    (hh : ffEndpointDisjoint w) :
    P p a (p3psWord p w x) = ffPrimitiveAlternating p w
      (D p (P p a x) (S p omegaRealTwo (P p a (ffEndpointCutSum p w x)))) := by
  rw [ff_endpoint_disjoint_formula p w x hh,ff_primitive_alternating_project,
    omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale]

private theorem ff_endpoint_reflect_difference (p : N) (a : Cut) (x y : H p) :
    R p a (D p x y) = D p (R p a x) (R p a y) := by
  apply omegaHaarCompletion_pair_ext p
  intro u
  rw [← omegaHaarCompletion_reflection_selfAdjoint p a u (D p x y),
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_reflection_selfAdjoint p a u x,
    omegaHaarCompletion_reflection_selfAdjoint p a u y]

theorem ff_endpoint_word_difference (p : N) (w : List Cut) (x y : H p) :
    p3psWord p w (D p x y) = D p (p3psWord p w x) (p3psWord p w y) := by
  induction w generalizing x y with
  | nil => rfl
  | cons a w ih =>
      change p3psWord p w (R p a (D p x y)) = D p (p3psWord p w (R p a x)) (p3psWord p w (R p a y))
      rw [ff_endpoint_reflect_difference p a x y,ih]

theorem ff_endpoint_all_words_identify (o : N) (x y : H o)
    (hh : ∀ w : List Cut,
      P o (r249Base o TreeN.zero) (p3psWord o w x) = P o (r249Base o TreeN.zero) (p3psWord o w y)) : x = y := by
  apply (omegaHaarCompletion_difference_zero_iff o x y).mp
  apply p3st_primitive_seed_total o (D o x y)
  intro w
  have he : P o (r249Base o TreeN.zero) (p3psWord o w (D o x y)) = Z o := by
      rw [ff_endpoint_word_difference,omegaHaarCompletion_reminimize_difference,hh w]
      exact (omegaHaarCompletion_difference_zero_iff o _ _).mpr rfl
  calc
    B o (p3psWord o w (D o x y)) (p3daBinaryMode o []) =
      B o (p3psWord o w (D o x y)) (P o (r249Base o TreeN.zero) (p3daBinaryMode o [])) :=
        congrArg (B o (p3psWord o w (D o x y))) (p3da_binary_mode_fixed o []).symm
    _ = B o (P o (r249Base o TreeN.zero) (p3psWord o w (D o x y))) (p3daBinaryMode o []) :=
        (omegaHaarCompletion_reminimize_selfAdjoint o (r249Base o TreeN.zero)
          (p3psWord o w (D o x y)) (p3daBinaryMode o [])).symm
    _ = 𝟘 := by rw [he,omegaHaarCompletion_pair_zero_left]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ffEndpointCutSum
#print axioms LocalStar.Rootless.ffEndpointDisjoint
#print axioms LocalStar.Rootless.ff_endpoint_sum_reflection
#print axioms LocalStar.Rootless.ff_endpoint_disjoint_formula
#print axioms LocalStar.Rootless.ff_endpoint_disjoint_region
#print axioms LocalStar.Rootless.ff_endpoint_word_difference
#print axioms LocalStar.Rootless.ff_endpoint_all_words_identify
