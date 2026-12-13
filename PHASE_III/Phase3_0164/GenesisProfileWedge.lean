import Phase3_0154.ExteriorCrossTransfer
import Phase3_0163.ComplementInteraction

open CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference

theorem ff_cross_profile_wedge (o : N) (b f : TreeN) (h : TreeN.PathLE b f)
    (π : R248Word b) (x : H o) :
    omegaHaarCompletion_commutator o (r249Base o b) (r249Deep o b f π) x =
      D o (S o (B o x (r249Profile o b f h π)) (r249Eta o b π))
        (S o (B o (r249Eta o b π) x) (r249Profile o b f h π)) := by
  have hp := ff_cross_project_on_base o b f h π (P o (r249Base o b) x)
    (omegaHaarCompletion_reminimize_idem o (r249Base o b) x)
  rw [omegaHaarCompletion_reminimize_nested_down o _ _ (ff_cross_same_arity_subanchor o b π),
    ← omegaHaarCompletion_reminimize_selfAdjoint o (r249Base o b) (r249Eta o b π) x,
    r249_eta_fixed] at hp
  unfold omegaHaarCompletion_commutator
  rw [ff_cross_adjoint o b f h π x,hp]
  apply omegaHaarCompletion_pair_ext o
  intro y
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right]
  rw [neg_add,add_add_add_comm,add_neg_cancel,zero_add]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_cross_profile_wedge
