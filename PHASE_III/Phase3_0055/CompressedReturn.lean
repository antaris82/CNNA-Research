import Phase3_0055.ProjectorBlocks

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => R174Vector o
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => omegaHaarCompletion_pair o
local notation "R" => p3hPairRealize o b x ρ
local notation "P" => p3bdProjector o b x ρ
local notation "Q" => p3beResidual o b x ρ
local notation "C" => p3bdComponentMap o b x ρ

theorem p3be_inverse_return_pair (S T : H → H)
    (hT : ∀ Y Z, E (T Y) (T Z) = E Y Z) (hi : ∀ Y, T (S Y) = Y) (A : V) :
    E (R A) (P (S (P (T (R A))))) = E (P (T (R A))) (P (T (R A))) := by
  calc
    E (R A) (P (S (P (T (R A))))) = E (P (R A)) (S (P (T (R A)))) :=
      (p3bd_projector_selfAdjoint o b x ρ _ _).symm
    _ = E (R A) (S (P (T (R A)))) := by rw [p3be_projector_fixed]
    _ = E (T (R A)) (T (S (P (T (R A))))) := (hT _ _).symm
    _ = E (T (R A)) (P (T (R A))) := by rw [hi]
    _ = _ := (r179Projected_pair o P (p3bd_projector_selfAdjoint o b x ρ)
      (p3bd_projector_idem o b x ρ) _ _).symm

theorem p3be_inverse_return_budget (S T : H → H)
    (hT : ∀ Y Z, E (T Y) (T Z) = E Y Z) (hi : ∀ Y, T (S Y) = Y) (A : V) :
    E (R A) (R A) = E (R A) (P (S (P (T (R A))))) + E (Q (T (R A))) (Q (T (R A))) := by
  rw [p3be_inverse_return_pair o b x ρ S T hT hi A]
  have he := p3bd_projector_energy o b x ρ (T (R A))
  rw [hT] at he
  exact he

theorem p3be_rotation_return_iff_fixed (F : List (OmegaOrientedEdge TreeN.zero)) (A B : H)
    (ha : r178FiniteSupported o F A) (hb : r178FiniteSupported o F B)
    (hf : r170OrthonormalFrame o A B) (q : r173RotationCoord) (hq : r173RotationUnit q) (X : V) :
    P (r174AmbientRotation o A B (r173RotationInv q) (P (r174AmbientRotation o A B q (R X)))) = R X ↔
      r174AmbientRotation o A B q (R X) = R X := by
  let T := r174AmbientRotation o A B q
  let S := r174AmbientRotation o A B (r173RotationInv q)
  have ht : ∀ Y Z, E (T Y) (T Z) = E Y Z := fun Y Z => r174AmbientRotation_pair o A B Y Z hf q hq
  have hi : ∀ Y, T (S Y) = Y := by
    intro Y
    dsimp only [T,S]
    rw [r174AmbientRotation_comp o A B Y hf,r173Rotation_mul_inv q hq,r174AmbientRotation_one]
  change P (S (P (T (R X)))) = R X ↔ T (R X) = R X
  constructor
  · intro he
    have hp := p3be_inverse_return_pair o b x ρ S T ht hi X
    rw [he] at hp
    exact (p3bc_rotation_energy_iff_fixed o b x ρ F A B ha hb hf q hq X (C (T (R X)))
      (p3bd_component_map_spec o b x ρ _)).mp hp.symm
  · intro he
    have hs : S (T (R X)) = R X := r174AmbientRotation_inverse o A B (R X) hf q hq
    rw [he] at hs
    rw [he,p3be_projector_fixed,hs,p3be_projector_fixed]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3be_inverse_return_pair
#print axioms LocalStar.Rootless.p3be_inverse_return_budget
#print axioms LocalStar.Rootless.p3be_rotation_return_iff_fixed
