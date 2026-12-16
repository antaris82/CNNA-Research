import Phase3_0193.GenesisDRPRecordPullback
import Phase3_0114.StateReduction

open CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "X" => ffDRPSourceOnly
local notation "Q" => ffDRPPulledRecord
local notation "G" => ffDRPRecordGain
local notation "st" => r185VectorState

theorem ff_vn_scaled_vector_read (p : N) (v : H p) (t : F)
    (A : R181ResponseAlgebra p) :
    st p (S p t v) A = (t*t)*st p v A := by
    unfold r185VectorState
    rw [r181AlgebraRep_scale,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_scale_right,mul_assoc]

private theorem ff_vn_axis_inverse (g t k k0 : F)
    (h : (g*(t*t))*k = 𝟙) (h0 : g*k0 = 𝟙) :
    k*(t*t) = k0 := by
    apply TreeR.inv_unique _ h0
    rw [mul_comm k (t*t),← mul_assoc,h]

theorem ff_vn_pulled_conditioned_reads (p : N) (g : FFLateralSite)
    (h : g.arity = TreeN.zero) (f : TreeN) (hf : TreeN.PathLE g.arity f)
    (a b kL kR k0 : F) (n : TreeN) (A : R181ResponseAlgebra p)
    (hL : (G g f*(a*a))*kL = 𝟙) (hR : (G g f*(b*b))*kR = 𝟙)
    (h0 : G g f*k0 = 𝟙) :
    kL*st p (Q p g f n false (X p g f a b)) A = k0*st p (X p g f 𝟙 𝟘) A ∧
    kR*st p (Q p g f n true (X p g f a b)) A = k0*st p (X p g f 𝟘 𝟙) A := by
    obtain ⟨hl,hr⟩ := ff_drp_pullback_recovers_source_axes p g h f hf a b n
    have ha : X p g f a 𝟘 = S p a (X p g f 𝟙 𝟘) := by
      rw [ff_drp_source_span p g h f hf a 𝟘,omegaHaarCompletion_scale_zero,
          omegaHaarCompletion_add_zero]
    have hb : X p g f 𝟘 b = S p b (X p g f 𝟘 𝟙) := by
      rw [ff_drp_source_span p g h f hf 𝟘 b,omegaHaarCompletion_scale_zero,
          omegaHaarCompletion_zero_add]
    constructor
    · rw [hl,ha,ff_vn_scaled_vector_read,← mul_assoc,ff_vn_axis_inverse _ _ _ _ hL h0]
    · rw [hr,hb,ff_vn_scaled_vector_read,← mul_assoc,ff_vn_axis_inverse _ _ _ _ hR h0]

theorem ff_vn_pulled_repeatability (p : N) (g : FFLateralSite)
    (h : g.arity = TreeN.zero) (f : TreeN) (hf : TreeN.PathLE g.arity f)
    (a b : F) (n m : TreeN) :
    let l := Q p g f n false (X p g f a b)
    let r := Q p g f n true (X p g f a b)
    Q p g f m false l = l ∧ Q p g f m true l = Z p ∧
      Q p g f m true r = r ∧ Q p g f m false r = Z p := by
    dsimp only
    obtain ⟨hl,hr⟩ := ff_drp_pullback_recovers_source_axes p g h f hf a b n
    obtain ⟨hll,hlr⟩ := ff_drp_pullback_recovers_source_axes p g h f hf a 𝟘 m
    obtain ⟨hrl,hrr⟩ := ff_drp_pullback_recovers_source_axes p g h f hf 𝟘 b m
    have hz : X p g f 𝟘 𝟘 = Z p := by
      rw [ff_drp_source_span p g h f hf 𝟘 𝟘,omegaHaarCompletion_scale_zero,
          omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
    rw [hl,hr,hll,hlr,hrl,hrr,hz]
    exact ⟨rfl,rfl,rfl,rfl⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_vn_scaled_vector_read
#print axioms LocalStar.Rootless.ff_vn_pulled_conditioned_reads
#print axioms LocalStar.Rootless.ff_vn_pulled_repeatability
