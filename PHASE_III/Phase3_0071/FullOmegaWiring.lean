import Rootless_Global.G230CofiniteSiblingPinning

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless

theorem p3bu_finite_vertex_constant (F : List (OmegaNode TreeN.zero))
    (U : OmegaNode TreeN.zero → QStar) (c M : QStar)
    (hU : ∀ v, ¬ InL v F → U v = c)
    (hM : omegaEnergyBound TreeN.zero U M) : ∀ v, U v = c := by
  intro v
  apply omegaCofiniteChildrenEqual_forces_parent v (mapL (omegaIncoming TreeN.zero) F) U c M _ hM
  intro k hk
  apply hU
  intro hm
  apply hk
  have he := inL_mapL (omegaIncoming TreeN.zero) hm
  rw [omegaIncoming_step] at he
  exact he

theorem p3bu_finite_vertex_zero (F : List (OmegaNode TreeN.zero))
    (U : OmegaNode TreeN.zero → QStar) (M : QStar)
    (hU : ∀ v, ¬ InL v F → U v = 𝟘)
    (hM : omegaEnergyBound TreeN.zero U M) : U = fun _ => 𝟘 := by
  funext v
  exact p3bu_finite_vertex_constant F U 𝟘 M hU hM v

theorem p3bu_full_ground_obstruction (F : List (OmegaNode TreeN.zero))
    (U : OmegaNode TreeN.zero → QStar) (v : OmegaNode TreeN.zero) (c M : QStar)
    (hU : ∀ w, ¬ InL w F → U w = c)
    (hne : U v ≠ c) : ¬ omegaEnergyBound TreeN.zero U M := by
  intro hM
  exact hne (p3bu_finite_vertex_constant F U c M hU hM v)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bu_finite_vertex_constant
#print axioms LocalStar.Rootless.p3bu_finite_vertex_zero
#print axioms LocalStar.Rootless.p3bu_full_ground_obstruction
