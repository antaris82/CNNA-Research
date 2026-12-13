import Phase3_0003.LimitGeometry
import Phase3_0001.CompletionContracts

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem p3c_arity_limit_local_contracts (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) :
    let L := p3cArityLimit o b π
    let U := omegaHaarNamedEnergyCompletion_pinned o L
    r62EnergyConverges U.potential (TreeR.ofQ (p3cTailQ b (Word.depth π) b)) ∧
      r26HaarRepresentable o U ∧ r26EdgeNaming (omegaRealEdgeDrop U.potential) ∧
      OmegaHaarGlobalGaugeApprox o U ∧ OmegaRealTailTight U.potential := by
  dsimp only
  let L := p3cArityLimit o b π
  have he := p3_named_energy_converges o L
  change r62EnergyConverges (omegaHaarNamedEnergyCompletion_pinned o L).potential (omegaHaarCompletion_energy o L) at he
  change r62EnergyConverges (omegaHaarNamedEnergyCompletion_pinned o (p3cArityLimit o b π)).potential
    (omegaHaarCompletion_energy o (p3cArityLimit o b π)) at he
  rw [p3c_arity_limit_energy o b π] at he
  exact ⟨he,p3_named_representable o L,p3_named_edge_naming o L,p3_named_gauge_approx o L,omegaHaarCompletion_tailTight o L⟩

theorem p3c_arity_limit_empty (o : OmegaNode TreeN.zero) (b : TreeN) :
    p3cArityLimit o b [] = omegaHaarCompletion_zero o := by
  apply omegaHaarCompletion_limit_unique o (fun n => p3bPathProjection o b (b+n) []) _ _
    (p3c_arity_limit_converges o b [])
  apply p3c_eventual_constant_converges o _ _ TreeN.zero
  intro n _
  unfold p3bPathProjection
  change omegaHaarCompletion_reminimize o _ (omegaHaarCompletion_zero o) = _
  exact omegaHaarCompletion_reminimize_zero o _

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3c_arity_limit_local_contracts
#print axioms LocalStar.Rootless.p3c_arity_limit_empty
