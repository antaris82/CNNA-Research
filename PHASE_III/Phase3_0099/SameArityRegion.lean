import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors
import Rootless_Global.G705HaarRegionalAlgebraNet

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN)
local notation "V" => R174Vector o
local notation "P" => omegaHaarCompletion_reminimize o
local notation "B" => r249Base o b
local notation "D" => r249Deep o b b
local notation "Z" => omegaHaarCompletion_zero o
local notation "E" => omegaHaarCompletion_pair o
local notation "W" => R248Word b

theorem p3cw_same_arity_below (w : W) : OmegaHaarAnchorLE (D w) B :=
  ⟨TreeN.le_refl _,(omegaSelectedWordReach_iff_image TreeN.zero o (r248Arity b) _).mpr ⟨w,rfl⟩⟩

theorem p3cw_same_arity_block_action (π w : W) (A : TreeN → QStar)
    (hA : FinSum.sumC (r248Arity b) (fun c => A c.idx) = 𝟘) :
    P (D π) (r249Block o b w A) = r249Block o b w A ∨ P (D π) (r249Block o b w A) = Z := by
  rcases r249_trichotomy o b π w with ⟨u,hu⟩ | ⟨s,c,hs⟩ | hd
  · left
    rw [hu]
    exact r249_block_below_fixed o b b (TreeN.le_refl b) π u A hA
  · right
    have h := r249C_ancestor_action_diag o b s c w A hA
    unfold omegaHaarAngle at h
    rw [omegaHaarCompletion_reminimize_nested_up o _ _ (p3cw_same_arity_below o b (appL (appL s [c]) w)),r249C_block_fixed] at h
    rw [hs]
    exact h
  · exact Or.inr (r249_block_disjoint_zero o b b π w A hA hd)

theorem p3cw_same_arity_block_commute (π τ w : W) (A : TreeN → QStar)
    (hA : FinSum.sumC (r248Arity b) (fun c => A c.idx) = 𝟘) :
    P (D π) (P (D τ) (r249Block o b w A)) = P (D τ) (P (D π) (r249Block o b w A)) := by
  rcases p3cw_same_arity_block_action o b π w A hA with hp | hp <;>
    rcases p3cw_same_arity_block_action o b τ w A hA with ht | ht
  · simp only [hp,ht]
  · simp only [hp,ht,omegaHaarCompletion_reminimize_zero]
  · simp only [ht,hp,omegaHaarCompletion_reminimize_zero]
  · simp only [hp,ht,omegaHaarCompletion_reminimize_zero]

theorem p3cw_same_arity_commute (π τ : W) (U : V) : P (D π) (P (D τ) U) = P (D τ) (P (D π) U) := by
  let X := P (D π) (P (D τ) U)
  let Y := P (D τ) (P (D π) U)
  let R := omegaHaarCompletion_difference o X Y
  apply (omegaHaarCompletion_difference_zero_iff o X Y).mp
  change R = Z
  apply r249_zero_of_block_orth o b R
  · change P B (omegaHaarCompletion_difference o X Y) = _
    rw [omegaHaarCompletion_reminimize_difference]
    change omegaHaarCompletion_difference o (P B (P (D π) (P (D τ) U))) (P B (P (D τ) (P (D π) U))) = R
    rw [omegaHaarCompletion_reminimize_nested_up o _ _ (p3cw_same_arity_below o b π),
      omegaHaarCompletion_reminimize_nested_up o _ _ (p3cw_same_arity_below o b τ)]
  · intro w A hA
    change E (omegaHaarCompletion_difference o (P (D π) (P (D τ) U)) (P (D τ) (P (D π) U))) (r249Block o b w A) = 𝟘
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_reminimize_selfAdjoint,
      omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_selfAdjoint,
      omegaHaarCompletion_reminimize_selfAdjoint,p3cw_same_arity_block_commute o b τ π w A hA,add_neg_cancel]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cw_same_arity_below
#print axioms LocalStar.Rootless.p3cw_same_arity_block_action
#print axioms LocalStar.Rootless.p3cw_same_arity_block_commute
#print axioms LocalStar.Rootless.p3cw_same_arity_commute
