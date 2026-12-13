import Phase3_0104.BinaryAtoms
import RESEARCH_R234_RESPONSE_STEP.R234_ResponseStepCore
import RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251_SectorGeometry

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "W" => R248Word TreeN.zero
local notation "P" => omegaHaarCompletion_reminimize o
local notation "B" => omegaHaarCompletion_pair o
local notation "R" => omegaHaarCompletion_reflection o
local notation "sub" => omegaHaarCompletion_difference o
local notation "d" => r249Deep o TreeN.zero TreeN.zero

private theorem p3de_word_scalar (a b c x : TreeR QStar) :
    -(omegaRealTwo*b) + (-(omegaRealTwo*c) + (omegaRealTwo*a + -x)) =
      omegaRealTwo*(a + -b + -c) + -x := by
  rw [left_distrib,left_distrib,mul_neg,mul_neg]
  rw [add_left_comm (-(omegaRealTwo*c)) (omegaRealTwo*a) (-x),
    add_left_comm (-(omegaRealTwo*b)) (omegaRealTwo*a) (-(omegaRealTwo*c) + -x),
    add_assoc (omegaRealTwo*a + -(omegaRealTwo*b)),
    add_assoc (omegaRealTwo*a)]

theorem p3de_three_reflections (a b c : OmegaHaarAnchorIndex)
    (hb : OmegaHaarAnchorLE b a) (hc : OmegaHaarAnchorLE c a) (hbc : R251EdgeDisjoint b c) (X : H) :
    R a (R b (R c X)) = r165ProjectorReflection o (fun Y => sub (sub (P a Y) (P b Y)) (P c Y)) X := by
  apply omegaHaarCompletion_pair_ext o
  intro Y
  change B Y (R a (omegaHaarCompletion_responseStep o b c X)) = _
  rw [← omegaHaarCompletion_reflection_selfAdjoint o a Y (omegaHaarCompletion_responseStep o b c X),
    omegaHaarCompletion_responseStep_pair_expand,
    omegaHaarCompletion_reminimize_disjoint_zero o b c X hbc,
    omegaHaarCompletion_pair_zero_right,mul_zero,zero_add,
    omegaHaarCompletion_reflection_selfAdjoint o a Y (P b X),
    omegaHaarCompletion_reflection_selfAdjoint o a Y (P c X),
    omegaHaarCompletion_reflection_selfAdjoint o a Y X,
    r234_reflection_fixed o a (P b X) (omegaHaarCompletion_reminimize_nested_up o b a hb X),
    r234_reflection_fixed o a (P c X) (omegaHaarCompletion_reminimize_nested_up o c a hc X),
    omegaHaarCompletion_pair_reflection_right]
  unfold r165ProjectorReflection
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right]
  exact p3de_word_scalar _ _ _ _

private theorem p3de_child_nested (w : W) (c : Child (r248Arity TreeN.zero)) :
    OmegaHaarAnchorLE (d (c::w)) (d w) := by
  refine ⟨TreeN.le_refl _, ?_⟩
  apply (omegaSelectedWordReach_iff_image _ _ _ _).mpr
  exact ⟨[c], (omegaSelectedWordNode_appL _ _ [c] w).symm⟩

private theorem p3de_children_disjoint (w : W) :
    R251EdgeDisjoint (d (p3daBinaryChild::w)) (d (cnnaBinaryOne::w)) := by
  let a := d (p3daBinaryChild::w)
  let b := d (cnnaBinaryOne::w)
  have hne : p3daBinaryChild ≠ cnnaBinaryOne := by
    intro h
    cases congrArg Child.idx h
  intro e
  rcases r251_reach_or_not a.root e.1 (r248Arity a.b) with ha | ha
  · right
    intro n hn
    obtain ⟨u,hu⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp ha
    obtain ⟨v,hv⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp (r251_edge_source_reach b e n hn)
    exact r249C_sibling_disjoint o TreeN.zero p3daBinaryChild cnnaBinaryOne w hne e.1
      ⟨ArityEmbedding.wordOmega u,hu⟩ ⟨ArityEmbedding.wordOmega v,hv⟩
  · exact Or.inl (fun n hn => ha (r251_edge_source_reach a e n hn))

theorem p3de_binary_shell_word (w : W) (X : H) :
    R (d w) (R (d (p3daBinaryChild::w)) (R (d (cnnaBinaryOne::w)) X)) =
      r165ProjectorReflection o (cnnaBinaryShell o w) X :=
  p3de_three_reflections o _ _ _ (p3de_child_nested o w p3daBinaryChild)
    (p3de_child_nested o w cnnaBinaryOne) (p3de_children_disjoint o w) X

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3de_three_reflections
#print axioms LocalStar.Rootless.p3de_binary_shell_word
