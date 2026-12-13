import Phase3_0134.RegionalDynamics

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "Z" => omegaHaarCompletion_zero g
local notation "E" => omegaHaarCompletion_energy g
local notation "B" => omegaHaarCompletion_pair g
local notation "U" => p3selTransport (-TreeZ.oneZ) g
local notation "ω" => r185VectorState g
local notation "Alg" => R181ResponseAlgebra g

theorem p3el_dark_states_equal (a : OmegaHaarAnchorIndex) (x y : H)
    (hx : E x = 𝟙) (hy : E y = 𝟙) (hpx : P a x = Z) (hpy : P a y = Z)
    (A : Alg) (hA : r185RegionAlgebra g (r185ConeRegion a) A) :
    ω x A = ω y A := by
  obtain ⟨k,hk⟩ := p3cw_cone_algebra_outside g a A hA
  unfold r185VectorState
  rw [hk x hpx,hk y hpy,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_self,
    omegaHaarCompletion_pair_self,hx,hy]

theorem p3el_regional_state_nonfactor (z : TreeZ) (b : TreeN) :
    let a : OmegaHaarAnchorIndex := ⟨.spine (z+TreeZ.oneZ),b⟩
    ∃ x y : H, E x = 𝟙 ∧ E y = 𝟙 ∧
      (∀ A : Alg, r185RegionAlgebra g (r185ConeRegion a) A → ω x A = ω y A) ∧
      ω (U x) (p3cxResponseLast g a a) = 𝟙 ∧
      ω (U y) (p3cxResponseLast g a a) = 𝟘 := by
  dsimp only
  obtain ⟨x,y,hx,hy,hpx,hpy,hux,huy⟩ := p3el_spine_detector_nonfactor g z b
  exact ⟨x,y,hx,hy,fun A hA => p3el_dark_states_equal g _ x y hx hy hpx hpy A hA,hux,huy⟩

theorem p3el_orbit_adjoint (x : H) (A : Alg) (v w : R185StateOrbit g x) :
    B (r185OrbitRep g x (r185OrbitAct g x A v)) (r185OrbitRep g x w) =
      B (r185OrbitRep g x v) (r185OrbitRep g x (r185OrbitAct g x (r181AlgebraStar g A) w)) := by
  rw [r185OrbitAct_rep,r185OrbitAct_rep,r181AlgebraStar_adjoint]

theorem p3el_orbit_state_pair (x : H) (A C : Alg) :
    B (r185OrbitRep g x (r185OrbitClass g x A)) (r185OrbitRep g x (r185OrbitClass g x C)) =
      ω x (r181AlgebraMul g (r181AlgebraStar g A) C) :=
  (r185VectorState_pair g x A C).symm

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3el_dark_states_equal
#print axioms LocalStar.Rootless.p3el_regional_state_nonfactor
#print axioms LocalStar.Rootless.p3el_orbit_adjoint
#print axioms LocalStar.Rootless.p3el_orbit_state_pair
