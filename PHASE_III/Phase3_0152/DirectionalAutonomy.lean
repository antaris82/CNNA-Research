import Phase3_0151.ReducedAutonomy
open CSR CRing TreeR
namespace LocalStar.Rootless
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => OmegaHaarAnchorIndex.mk
local notation "Z" => omegaHaarCompletion_zero
theorem p3na_create_factor (u : N) (b f c : TreeN) (hc : ¬ TreeN.PathLT c (r248Arity b)) :
    ∃ T : H u → H u, ∀ v : H u,
      P u (A u b) (p3slCreate u u f c v) = T (P u (A u b) v) := by
  refine ⟨fun _ => Z u, fun v => ?_⟩
  have ht : P u (A (omegaStep TreeN.zero u c) f) (p3slCreate u u f c v) = p3slCreate u u f c v :=
    p3sl_move_target u u (omegaStep TreeN.zero u c) f v
  change P u (A u b) (p3slCreate u u f c v) = Z u
  rw [← ht]
  exact omegaHaarCompletion_reminimize_disjoint_zero u _ _ _ (p3sh_unadmitted_disjoint u b f c hc)
end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3na_create_factor
