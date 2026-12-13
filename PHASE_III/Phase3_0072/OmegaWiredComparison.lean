import Phase3_0072.WiredGreenBridge
import Phase3_0071.FullOmegaWiring
import Phase3_0064.GlobalPinResponse
import Rootless_Global.G432RadialCapacitySharpness
import Rootless_Global.G220FullForwardLayerPinning

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless
open LocalStar.Wired

theorem p3bv_selected_wired_capacity (root : OmegaNode TreeN.zero) (b : TreeN) :
    let q := TreeN.succ (TreeN.succ b)
    let S := fun E : QStar => ∃ V : OmegaNode TreeN.zero → QStar,
      OmegaFiniteSelectedVariation root (omegaSelectedChildIndices (TreeN.succ b)) V ∧
      OmegaExactPrimitiveEnergy TreeN.zero (fun x => omegaRootConeIndicator root x + -V x) E
    (∀ E, S E → inv (𝟙 + Rinf q) ≤ E) ∧
      ∀ L : QStar, (∀ E, S E → L ≤ E) → L ≤ inv (𝟙 + Rinf q) := by
  have hb : TreeN.PathLT TreeN.one (TreeN.succ (TreeN.succ b)) :=
    TreeN.lt_succ_of_le (TreeN.succ_le_of_lt (TreeN.zero_lt_succ b))
  dsimp only
  rw [p3bv_branch_inf_conductance hb]
  exact omegaCanonicalConeCapacity_least root b

theorem p3bv_full_layer_incompatible (root : OmegaNode TreeN.zero) (n : TreeN)
    (U : OmegaNode TreeN.zero → QStar) (c E : QStar)
    (hroot : U root ≠ c) (hpin : ∀ x, omegaFullForwardLayer root n x → U x = c) :
    ¬ omegaEnergyBound TreeN.zero U E := by
  intro hE
  exact hroot (omegaFullForwardLayer_forces_root n root U c E hE hpin)

theorem p3bv_cofinite_response_constant_trace (vs F : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar) (c E : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E) (hF : ∀ v, ¬ InL v F → U v = c) :
    ∀ v, InL v vs → g v = c := by
  intro v hv
  exact (hU.1 v hv).symm.trans (p3bu_finite_vertex_constant F U c E hF hU.2.1 v)

theorem p3bv_nonconstant_trace_no_cofinite_response (vs F : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar) (c E : QStar)
    (v w : OmegaNode TreeN.zero) (hv : InL v vs) (hw : InL w vs) (hneq : g v ≠ g w)
    (hU : OmegaFiniteFreeResponse vs g U E) : ¬ (∀ x, ¬ InL x F → U x = c) := by
  intro hF
  have h := p3bv_cofinite_response_constant_trace vs F g U c E hU hF
  exact hneq ((h v hv).trans (h w hw).symm)

theorem p3bv_comoving_not_cofinite (v : OmegaNode TreeN.zero) (cs : List TreeN) (hc : NodupL cs)
    (F : List (OmegaNode TreeN.zero)) (t c : QStar) (ht : t ≠ 𝟘) :
    ¬ (∀ w, ¬ InL w F → omegaCoMovingPotential v cs t w = c) := by
  intro hF
  have hE := (omegaCoMovingPotential_exactGlobalEnergy v cs hc t).1
  have hC := p3bu_finite_vertex_constant F (omegaCoMovingPotential v cs t) c _ hF hE
  have hd := omegaCoMovingPotential_incoming_drop v cs hc t
  change omegaCoMovingPotential v cs t (omegaParent TreeN.zero v) +
    -omegaCoMovingPotential v cs t (omegaStep TreeN.zero (omegaParent TreeN.zero v) (omegaIncoming TreeN.zero v)) = -t at hd
  rw [hC (omegaParent TreeN.zero v),hC (omegaStep TreeN.zero (omegaParent TreeN.zero v) (omegaIncoming TreeN.zero v)),add_neg_cancel] at hd
  have hh := congrArg (fun z : QStar => -z) hd
  rw [neg_zero,neg_neg] at hh
  exact ht hh.symm

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bv_selected_wired_capacity
#print axioms LocalStar.Rootless.p3bv_full_layer_incompatible
#print axioms LocalStar.Rootless.p3bv_cofinite_response_constant_trace
#print axioms LocalStar.Rootless.p3bv_nonconstant_trace_no_cofinite_response
#print axioms LocalStar.Rootless.p3bv_comoving_not_cofinite
