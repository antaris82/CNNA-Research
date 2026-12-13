import Phase3_0024.UnitSign
import Phase3_0022.SignedResponse

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "S" => p3uBlockSign o b x ρ
local notation "Jσ" => p3vSignedJ o b x ρ

def p3xCofinalBits (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) ≤ E A A) (ho : p3tCofinalOptimal o b x ρ T) : TreeN → Bool :=
  fun n => p3xUnitBit (S T n) (p3u_cofinal_sign_square o b x ρ T hs hi ho n)

theorem p3x_cofinal_bits_read (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) ≤ E A A) (ho : p3tCofinalOptimal o b x ρ T) (n : TreeN) :
    S T n = p3iSign (p3xCofinalBits o b x ρ T hs hi ho n) :=
  p3x_unit_bit_read _ _

theorem p3x_cofinal_classification (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) ≤ E A A) (ho : p3tCofinalOptimal o b x ρ T) :
    ∀ A, T A = Jσ (p3xCofinalBits o b x ρ T hs hi ho) A :=
  p3v_signed_classification o b x ρ T hs hi ho _ (p3x_cofinal_bits_read o b x ρ T hs hi ho)

theorem p3x_cofinal_classification_exists (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) ≤ E A A) (ho : p3tCofinalOptimal o b x ρ T) :
    ∃ σ : TreeN → Bool, (∀ A, T A = Jσ σ A) ∧
      ∀ τ : TreeN → Bool, (∀ A, T A = Jσ τ A) → τ = σ := by
  refine ⟨p3xCofinalBits o b x ρ T hs hi ho,p3x_cofinal_classification o b x ρ T hs hi ho,?_⟩
  intro τ hτ
  apply p3v_signed_injective o b x ρ
  intro A
  exact (hτ A).symm.trans (p3x_cofinal_classification o b x ρ T hs hi ho A)

theorem p3x_cofinal_bits_inverse (σ : TreeN → Bool) :
    p3xCofinalBits o b x ρ (Jσ σ) (p3v_signed_skew o b x ρ σ)
      (fun A => by rw [p3v_signed_pair]; exact TreeR.le_refl _) (p3v_signed_cofinal o b x ρ σ) = σ := by
  apply p3v_signed_injective o b x ρ
  intro A
  exact (p3x_cofinal_classification o b x ρ (Jσ σ) (p3v_signed_skew o b x ρ σ)
    (fun B => by rw [p3v_signed_pair]; exact TreeR.le_refl _) (p3v_signed_cofinal o b x ρ σ) A).symm

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3xCofinalBits
#print axioms LocalStar.Rootless.p3x_cofinal_bits_read
#print axioms LocalStar.Rootless.p3x_cofinal_classification
#print axioms LocalStar.Rootless.p3x_cofinal_classification_exists
#print axioms LocalStar.Rootless.p3x_cofinal_bits_inverse
