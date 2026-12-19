import Phase3_0212.PhaseInstrument
import Phase3_0114.StateReduction

open CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "E" => omegaHaarCompletion_energy
local notation "st" => r185VectorState

def ffVNPhaseRead (p : N) (g : FFLateralSite) (x : H p) (k : F)
    (A : R181ResponseAlgebra p) : F :=
    let v := p59Branches p g x
    k*(st p v.1 A+(st p v.2.1 A+st p v.2.2 A))

theorem ff_vn_phase_read_unit (p : N) (g : FFLateralSite)
    (x : H p) (k : F) (hk : k*E p x = 𝟙) :
    ffVNPhaseRead p g x k (r181AlgebraOne p) = 𝟙 := by
    unfold ffVNPhaseRead r185VectorState
    dsimp only
    simp only [r181AlgebraOne_rep,omegaHaarCompletion_pair_self]
    rw [p59_branches_energy_complete p g x,hk]

theorem ff_vn_phase_weights_complete (p : N) (g : FFLateralSite) (x : H p)
    (k : F) (hk : k*E p x = 𝟙) :
    let v := p59Branches p g x
    k*E p v.1+(k*E p v.2.1+k*E p v.2.2) = 𝟙 := by
    dsimp only
    rw [← left_distrib,← left_distrib,p59_branches_energy_complete p g x,hk]

private theorem ff_vn_phase_weighted_scalar (k e i z : F) (hi : e*i = 𝟙) :
    (k*e)*(i*z) = k*z := by
    rw [mul_assoc,← mul_assoc e i z,hi,one_mul]

theorem ff_vn_phase_weighted_read (p : N) (g : FFLateralSite) (x : H p)
    (k i0 i1 i2 : F) (A : R181ResponseAlgebra p)
    (h0 : E p (p59Branches p g x).1*i0 = 𝟙)
    (h1 : E p (p59Branches p g x).2.1*i1 = 𝟙)
    (h2 : E p (p59Branches p g x).2.2*i2 = 𝟙) :
    let v := p59Branches p g x
    ffVNPhaseRead p g x k A =
      (k*E p v.1)*(i0*st p v.1 A)+
      ((k*E p v.2.1)*(i1*st p v.2.1 A)+(k*E p v.2.2)*(i2*st p v.2.2 A)) := by
    dsimp only
    unfold ffVNPhaseRead
    dsimp only
    rw [ff_vn_phase_weighted_scalar _ _ _ _ h0,ff_vn_phase_weighted_scalar _ _ _ _ h1,
      ff_vn_phase_weighted_scalar _ _ _ _ h2,left_distrib,left_distrib]

theorem ff_vn_phase_read_positive (p : N) (g : FFLateralSite) (x : H p)
    (k : F) (hk : 𝟘 ≤ k) (A : R181ResponseAlgebra p) :
    𝟘 ≤ ffVNPhaseRead p g x k (r181AlgebraMul p (r181AlgebraStar p A) A) := by
    let v := p59Branches p g x
    have h := TreeR.add_le_add (r181AlgebraStar_square_positive p A v.1)
      (TreeR.add_le_add (r181AlgebraStar_square_positive p A v.2.1)
        (r181AlgebraStar_square_positive p A v.2.2))
    rw [add_zero,add_zero] at h
    have hh := TreeR.mul_le_mul_of_nonneg_left hk h
    rw [mul_zero] at hh
    exact hh

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_vn_phase_read_unit
#print axioms LocalStar.Rootless.ff_vn_phase_weights_complete
#print axioms LocalStar.Rootless.ff_vn_phase_weighted_read
#print axioms LocalStar.Rootless.ff_vn_phase_read_positive
