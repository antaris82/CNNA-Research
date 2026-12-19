import StarOverlapDraft
import SuccessorSupport
import ConsolidatedR61.HaarCauchySchwarz

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.SuccessorEdgeGeometry

set_option maxHeartbeats 600000

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "E" => OmegaOrientedEdge TreeN.zero
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_rebase
local notation "S" => omegaHaarCompletion_scale
local notation "Q" => omegaHaarCompletion_residual
local notation "Z" => omegaHaarCompletion_zero
local notation "en" => omegaHaarCompletion_energy
local notation "u" => r163EdgeUnit

theorem rebase_unit (p t : N) (e : E) : R p t (u p e) = u t e := by
  apply omegaHaarCompletion_pair_ext t
  intro z
  have hh := r252_rebase_pair p t (R t p z) (u p e)
  rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id,
    r163EdgeUnit_pair,omegaHaarCompletion_rebase_pinned,omegaPinnedRealRebase_edgeDrop] at hh
  rw [hh,r163EdgeUnit_pair]

theorem local_proj_energy (p v : N) (b : TreeN) (c : Child (r248Arity b)) :
    en p (P p (r249Base v b) (u p (v,c.idx))) =
      ofQ ((𝟙 + -inv (r249P b))*(𝟙 + -inv (r249P b))) := by
  rw [← rebase_unit v p,← omegaHaarCompletion_reminimize_rebase,
    omegaHaarCompletion_energy_rebase,StarOverlap.edge_projection,omegaHaarCompletion_energy_scale,
    ← omegaHaarCompletion_pair_self,r249_eval_unit,mul_one,neg_mul_neg,← ofQ_mul]

theorem anchor_of_edge_membership (a : OmegaHaarAnchorIndex) (e : E) (n : TreeN)
    (h : InL e (omegaSectorEdgeCut TreeN.zero a.root (r248Arity a.b) n)) :
    TreeN.PathLT e.2 (r248Arity a.b) ∧ OmegaHaarAnchorLE (r249Base e.1 a.b) a := by
  obtain ⟨w,c,_,he⟩ := omegaSectorEdgeCut_member TreeN.zero a.root (r248Arity a.b) n e h
  subst e
  exact ⟨c.lt,TreeN.le_refl _,(omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨w,rfl⟩⟩

theorem residual_energy_eq (p : N) (a : OmegaHaarAnchorIndex) (e : E) :
    en p (Q p a (u p e)) = 𝟙 + -en p (P p a (u p e)) := by
  have hu : en p (u p e) = 𝟙 := by rw [← omegaHaarCompletion_pair_self,r163EdgeUnit_pair_self]
  rw [← hu,omegaHaarCompletion_reminimize_pythagoras p a (u p e),add_comm
    (en p (P p a (u p e))),add_assoc,add_neg_cancel,add_zero]

theorem projection_rest_bound (p : N) (a : OmegaHaarAnchorIndex) (e : E) (n : TreeN)
    (h : InL e (omegaSectorEdgeCut TreeN.zero a.root (r248Arity a.b) n)) :
    en p (Q p a (u p e)) ≤ ofQ (r249P a.b |> inv) + ofQ (r249P a.b |> inv) := by
  obtain ⟨hc,hn⟩ := anchor_of_edge_membership a e n h
  have hsub := omegaHaarCompletion_reminimize_energy_le p (r249Base e.1 a.b) (P p a (u p e))
  rw [omegaHaarCompletion_reminimize_nested_down p _ _ hn] at hsub
  have hl := local_proj_energy p e.1 a.b ⟨e.2,hc⟩
  have hl' : en p (P p (r249Base e.1 a.b) (u p e)) = _ := hl
  rw [hl'] at hsub
  rw [residual_energy_eq]
  let k := inv (r249P a.b)
  have he : (𝟙 : QStar) + -((𝟙 + -k)*(𝟙 + -k)) = (k+k) + -(k*k) := by
    rw [left_distrib,mul_one,right_distrib,one_mul,neg_mul,mul_neg,
      neg_neg,neg_add,neg_add,neg_add,neg_neg,
      ← add_assoc 𝟙, ← add_assoc 𝟙,add_neg_cancel,zero_add,← add_assoc]
  have hq : (𝟙 : QStar) + -((𝟙 + -k)*(𝟙 + -k)) ≤ k+k := by
    rw [he]
    have hk : (𝟘 : QStar) ≤ k := TOField.le_of_lt (r249C_iP_pos _)
    have hneg := TOField.neg_le_neg (TOField.mul_nonneg hk hk)
    rw [neg_zero] at hneg
    have hh := TOField.add_le_add_left (k+k) hneg
    rw [add_zero] at hh
    exact hh
  apply TreeR.le_trans (TreeR.add_le_add_left 𝟙 (TreeR.neg_le_neg hsub))
  rw [← ofQ_one,← ofQ_neg,← ofQ_add,← ofQ_add]
  exact ofQ_le_ofQ hq

end LocalStar.Rootless.SuccessorEdgeGeometry
