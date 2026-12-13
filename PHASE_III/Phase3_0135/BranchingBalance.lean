import Phase3_0135.EdgeBranching
import Phase3_0082.SectorFlowCharacterization
import Rootless_Global.G593HaarFiniteEdgeProjection

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "P" => omegaHaarCompletion_reminimize p a
local notation "C" => r164EdgeCoord p

private theorem p3en_input_coord (X : H) (e : p3emEdge) :
    omegaRealEdgeDrop (r241SectorInput p a X) e = C X e := by
  unfold r241SectorInput
  rw [omegaPinnedRealRebase_edgeDrop, ← r164EdgeCoord_drop]

theorem p3en_projected_branch_balance (X : H) (e : p3emEdge) :
    C (P X) e = SComplex.sumRL (omegaSelectedChildIndices (TreeN.succ a.b))
      (fun c => C (P X) (p3emChildEdge c e)) := by
  have h := p3cf_reminimize_kirchhoff p a X (omegaStep TreeN.zero e.1 e.2)
  unfold omegaRealSelectedNodeKirchhoff at h
  rw [omegaParent_step, omegaIncoming_step] at h
  calc
    C (P X) e = omegaRealEdgeDrop (r241SectorInput p a (P X)) e :=
      (p3en_input_coord p a (P X) e).symm
    _ = _ := h
    _ = _ := SComplex.sumRL_congr _ (fun c _ => p3en_input_coord p a (P X) (p3emChildEdge c e))
end

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "eta" => r163EdgeUnit p

def p3enFiniteChildSum (c : TreeN) : List p3emEdge → (p3emEdge → TreeR QStar) → H
  | [], _ => omegaHaarCompletion_zero p
  | e :: F, a => omegaHaarCompletion_add p
      (omegaHaarCompletion_scale p (a e) (eta (p3emChildEdge c e)))
      (p3enFiniteChildSum c F a)

theorem p3en_child_sum_unit (c : TreeN) (F : List p3emEdge) (a : p3emEdge → TreeR QStar)
    (e : p3emEdge) :
    B (p3enFiniteChildSum p c F a) (eta (p3emChildEdge c e)) = B (r164EdgeSum p F a) (eta e) := by
  induction F with
  | nil =>
    change B (omegaHaarCompletion_zero p) _ = B (omegaHaarCompletion_zero p) _
    rw [omegaHaarCompletion_pair_zero_left, omegaHaarCompletion_pair_zero_left]
  | cons f F ih =>
    change B (omegaHaarCompletion_add p _ _) _ = B (omegaHaarCompletion_add p _ _) _
    rw [omegaHaarCompletion_pair_add_left, omegaHaarCompletion_pair_add_left,
      omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_left,
      p3em_child_pair, ih]

theorem p3en_child_sum_pair (c : TreeN) (F G : List p3emEdge)
    (a b : p3emEdge → TreeR QStar) :
    B (p3enFiniteChildSum p c F a) (p3enFiniteChildSum p c G b) =
      B (r164EdgeSum p F a) (r164EdgeSum p G b) := by
  induction G with
  | nil =>
    change B _ (omegaHaarCompletion_zero p) = B _ (omegaHaarCompletion_zero p)
    rw [omegaHaarCompletion_pair_zero_right, omegaHaarCompletion_pair_zero_right]
  | cons e G ih =>
    change B _ (omegaHaarCompletion_add p _ _) = B _ (omegaHaarCompletion_add p _ _)
    rw [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_scale_right,
      p3en_child_sum_unit, ih]
end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3en_projected_branch_balance
#print axioms LocalStar.Rootless.p3en_child_sum_unit
#print axioms LocalStar.Rootless.p3en_child_sum_pair
