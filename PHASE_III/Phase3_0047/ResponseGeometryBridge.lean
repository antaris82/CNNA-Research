import Phase3_0046.ProjectiveContrast
import Rootless_Global.G654HaarTwistedSkewComparison
import Rootless_Global.G702HaarResponseRankOne

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "H" => R174Vector o
local notation "R" => p3hPairRealize o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "D" => p3atLineDistance o b x ρ
local notation "T" => p3vSignedJ o b x ρ
local notation "G" => p3avContrast o b x ρ
local notation "DS" => p3auSignedDistance o b x ρ

def p3awContrastEndo (σ : TreeN → Bool) (A : V) : R165Endo o :=
  fun X => omegaHaarCompletion_difference o
    (r184Outer o (R (J A)) (R (J A)) X)
    (r184Outer o (R (T σ A)) (R (T σ A)) X)

theorem p3aw_contrast_twist_bridge (σ : TreeN → Bool) (A X Y : V) :
    r176TwistedPair o (p3awContrastEndo o b x ρ σ A) (R X) (R Y) = G σ A X Y := by
  unfold r176TwistedPair p3awContrastEndo
  rw [omegaHaarCompletion_pair_difference_right]
  unfold r184Outer
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right]
  change E (J A) Y * E X (J A) + -(E (T σ A) Y * E X (T σ A)) = G σ A X Y
  rw [p3m_pair_symm o b x ρ X (J A),p3m_pair_symm o b x ρ X (T σ A),
    mul_comm (E (J A) Y),mul_comm (E (T σ A) Y)] <;> rfl

theorem p3aw_contrast_endomorphism_adjoint (σ : TreeN → Bool) (A : V) :
    R165SelfAdjoint o (p3awContrastEndo o b x ρ σ A) := by
  intro X Y
  unfold p3awContrastEndo
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    r184Outer_adjoint,r184Outer_adjoint]

theorem p3aw_contrast_J_horizontal (σ : TreeN → Bool) (A X Y : V)
    (hx : E (J A) X = 𝟘) : G σ A X Y = -(E (T σ A) X * E (T σ A) Y) := by
  unfold p3avContrast
  rw [hx,zero_mul,zero_add]

theorem p3aw_contrast_signed_horizontal (σ : TreeN → Bool) (A X Y : V)
    (hx : E (T σ A) X = 𝟘) : G σ A X Y = E (J A) X * E (J A) Y := by
  unfold p3avContrast
  rw [hx,zero_mul,neg_zero,add_zero]

theorem p3aw_contrast_common_horizontal (σ : TreeN → Bool) (A X Y : V)
    (hx : E (J A) X = 𝟘) (hy : E (T σ A) X = 𝟘) : G σ A X Y = 𝟘 := by
  rw [p3aw_contrast_J_horizontal o b x ρ σ A X Y hx,hy,zero_mul,neg_zero]

theorem p3aw_line_direction_identity (A X : V) (hu : E A A = 𝟙) (hx : E A X = 𝟘) :
    E (J A) X * E (J A) X + D A X * D A X = E X X := by
  have he := p3at_line_distance_square o b x ρ A X hu
  change (E A X * E A X + E (J A) X * E (J A) X) + D A X * D A X = E X X at he
  rw [hx,zero_mul,zero_add] at he
  exact he

theorem p3aw_projective_transport_of_intertwining (σ : TreeN → Bool) (F : V → V)
    (hp : ∀ X Y, E (F X) (F Y) = E X Y) (hj : ∀ X, T σ (F X) = F (J X))
    (A B : V) (hu : E A A = 𝟙) : DS σ (F A) (F B) = D A B := by
  have he := p3au_signed_distance_square o b x ρ σ (F A) (F B) ((hp A A).trans hu)
  change (E (F A) (F B) * E (F A) (F B) + E (T σ (F A)) (F B) * E (T σ (F A)) (F B)) +
    DS σ (F A) (F B) * DS σ (F A) (F B) = E (F B) (F B) at he
  rw [hj A,hp A B,hp (J A) B,hp B B] at he
  have hf := p3at_line_distance_square o b x ρ A B hu
  change (E A B * E A B + E (J A) B * E (J A) B) + D A B * D A B = E B B at hf
  have hs := CRing.add_left_cancel (he.trans hf.symm)
  have hn : 𝟘 ≤ DS σ (F A) (F B) := p3at_line_distance_nonneg o b x ρ _ _
  exact r83C_nonneg_square_root_unique _ _ hn (p3at_line_distance_nonneg o b x ρ A B) hs

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3awContrastEndo
#print axioms LocalStar.Rootless.p3aw_contrast_twist_bridge
#print axioms LocalStar.Rootless.p3aw_contrast_endomorphism_adjoint
#print axioms LocalStar.Rootless.p3aw_contrast_J_horizontal
#print axioms LocalStar.Rootless.p3aw_contrast_signed_horizontal
#print axioms LocalStar.Rootless.p3aw_contrast_common_horizontal
#print axioms LocalStar.Rootless.p3aw_line_direction_identity
#print axioms LocalStar.Rootless.p3aw_projective_transport_of_intertwining
