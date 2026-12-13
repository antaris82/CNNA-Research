import Phase3_0136.BranchingAdjoint
import Rootless_Global.G520HaarNestedSectorTransfer

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "C" => r164EdgeCoord p

theorem p3ep_finite_back_coord (c : TreeN) (F : List p3emEdge)
    (a : p3emEdge → TreeR QStar) (e : p3emEdge) :
    C (p3eoFiniteBack p c F a) e = C (r164EdgeSum p F a) (p3emChildEdge c e) := by
  have h := p3eo_finite_adjoint p c [e] F (fun _ => 𝟙) a
  change omegaHaarCompletion_pair p
    (omegaHaarCompletion_add p (omegaHaarCompletion_scale p 𝟙 (r163EdgeUnit p (p3emChildEdge c e)))
      (omegaHaarCompletion_zero p)) (r164EdgeSum p F a) =
    omegaHaarCompletion_pair p
      (omegaHaarCompletion_add p (omegaHaarCompletion_scale p 𝟙 (r163EdgeUnit p e))
        (omegaHaarCompletion_zero p)) (p3eoFiniteBack p c F a) at h
  simp only [omegaHaarCompletion_scale_one, omegaHaarCompletion_add_zero] at h
  unfold r164EdgeCoord
  rw [omegaHaarCompletion_pair_comm p (p3eoFiniteBack p c F a),
      omegaHaarCompletion_pair_comm p (r164EdgeSum p F a)]
  exact h.symm

theorem p3ep_label_resolution (X : H) (L : List TreeN) (hL : NodupL L)
    (e : p3emEdge) (he : InL e.2 L) :
    SComplex.sumRL L (fun c => TreeR.ofQ (pt e.2 c) *
      C X (p3emChildEdge c (p3emParentEdge e))) = C X e := by
  rw [SComplex.sumRL_pt_mem hL he, p3em_child_parent]

theorem p3ep_selected_label_resolution (X : H) (b : TreeN) (e : p3emEdge)
    (he : TreeN.PathLT e.2 (TreeN.succ b)) :
    SComplex.sumRL (omegaSelectedChildIndices b) (fun c => TreeR.ofQ (pt e.2 c) *
      C X (p3emChildEdge c (p3emParentEdge e))) = C X e :=
  p3ep_label_resolution p X _ (omegaSelectedChildIndices_nodup b) e
    ((omegaSelectedChildIndices_mem_iff b e.2).mpr he)

theorem p3ep_omitted_label_resolution (X : H) (L : List TreeN) (e : p3emEdge)
    (he : ¬ InL e.2 L) :
    SComplex.sumRL L (fun c => TreeR.ofQ (pt e.2 c) *
      C X (p3emChildEdge c (p3emParentEdge e))) = 𝟘 := by
  apply SComplex.sumRL_eq_zero
  intro c hc
  have hn : c ≠ e.2 := fun h => he (h ▸ hc)
  rw [pt_ne hn, TreeR.ofQ_zero, zero_mul]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ep_label_resolution
#print axioms LocalStar.Rootless.p3ep_selected_label_resolution
#print axioms LocalStar.Rootless.p3ep_omitted_label_resolution

#print axioms LocalStar.Rootless.p3ep_finite_back_coord
