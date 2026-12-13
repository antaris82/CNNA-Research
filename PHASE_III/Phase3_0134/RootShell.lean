import Phase3_0133.DirectedCapture
import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN)
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "W" => R248Word b
local notation "P" => omegaHaarCompletion_reminimize o
local notation "B" => omegaHaarCompletion_pair o
local notation "Z" => omegaHaarCompletion_zero o
local notation "C" => Child (r248Arity b)
local notation "d" => (fun w : W => r249Deep o b b w)
local notation "root" => r249Base o b
local notation "block" => r249Block o b
local notation "bal" => (fun (A : TreeN → QStar) => FinSum.sumC (r248Arity b) (fun c => A (Child.idx c)) = 𝟘)

private theorem childNested (c : C) : OmegaHaarAnchorLE (d [c]) root :=
  ⟨TreeN.le_refl _, (omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨[c],rfl⟩⟩

theorem p3dot_root_block_child_zero (c : C) (A : TreeN → QStar) (hA : bal A) :
    P (d [c]) (block [] A) = Z := by
  have h := r249C_ancestor_action_diag o b [] c [] A hA
  rw [appL_nil] at h
  change P root (P (d [c]) (P root (block [] A))) = Z at h
  rw [r228_block_fixed o root [] A,
    omegaHaarCompletion_reminimize_nested_up o _ _ (childNested o b c)] at h
  exact h

theorem p3dot_child_contains_rooted_blocks (c : C) (w : W) (A : TreeN → QStar)
    (ha : bal A) : P (d [c]) (block (appL w [c]) A) = block (appL w [c]) A :=
  r249_block_below_fixed o b b (TreeN.le_refl _) [c] w A ha

theorem p3dot_root_shell_separating (x : H) (hx : P root x = x)
    (hchild : ∀ c : C, P (d [c]) x = Z)
    (hroot : ∀ (A : TreeN → QStar), bal A → B x (block [] A) = 𝟘) : x = Z := by
  apply r249_zero_of_block_orth o b x hx
  intro w A hA
  change B x (block w A) = 𝟘
  rcases r228_word_empty_or_suffix w with h | ⟨u,c,hu⟩
  · rw [h]; exact hroot A hA
  · rw [hu]
    calc
      _ = B x (P (d [c]) (block (appL u [c]) A)) :=
        congrArg (B x) (p3dot_child_contains_rooted_blocks o b c u A hA).symm
      _ = B (P (d [c]) x) (block (appL u [c]) A) :=
        (omegaHaarCompletion_reminimize_selfAdjoint o _ _ _).symm
      _ = 𝟘 := by rw [hchild c, omegaHaarCompletion_pair_zero_left]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dot_root_block_child_zero
#print axioms LocalStar.Rootless.p3dot_child_contains_rooted_blocks
#print axioms LocalStar.Rootless.p3dot_root_shell_separating
