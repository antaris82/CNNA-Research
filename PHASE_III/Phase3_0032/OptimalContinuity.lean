import Phase3_0032.UnitIntervalBits
import Phase3_0031.DiscretePaths

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "Jσ" => p3vSignedJ o b x ρ
local notation "δ" => r73HaarSqDist o
local notation "ev" => p3gTwice
local notation "U" => p3afUnit QStar

def p3afUnitWitnessContinuous (T : U → V → V) : Prop :=
  ∀ s : U, ∀ i : TreeN, ∃ k : TreeN, ∀ t : U, RClose s.val t.val (eps k) →
    δ (R (T s (u (ev i)))) (R (T t (u (ev i)))) ≤ 𝟙

theorem p3af_optimal_path_constant (T : U → V → V)
    (hs : ∀ s A B, E (T s A) B = -E A (T s B))
    (hi : ∀ s A, E (T s A) (T s A) ≤ E A A)
    (ho : ∀ s, p3tCofinalOptimal o b x ρ (T s))
    (hc : p3afUnitWitnessContinuous o b x ρ T) (s : U) : T s = T p3afUnitZero := by
  let σ : U → TreeN → Bool := fun t => p3xCofinalBits o b x ρ (T t) (hs t) (hi t) (ho t)
  have he : ∀ t A, T t A = Jσ (σ t) A := fun t => p3x_cofinal_classification o b x ρ (T t) (hs t) (hi t) (ho t)
  have hb : ∀ i : TreeN, ∀ t : U, ∃ k : TreeN, ∀ z : U, RClose t.val z.val (eps k) → σ t i = σ z i := by
    intro i t
    obtain ⟨k,hk⟩ := hc t i
    refine ⟨k,?_⟩
    intro z hz
    have hd := hk z hz
    rw [he t (u (ev i)),he z (u (ev i))] at hd
    exact p3ae_signed_near_bit o b x ρ (σ t) (σ z) i hd
  have hσ : σ s = σ p3afUnitZero := by
    funext i
    exact p3af_unit_bit_constant (fun t => σ t i) (hb i) s
  funext A
  rw [he s A,he p3afUnitZero A,hσ]

theorem p3af_optimal_path_endpoints (T : U → V → V)
    (hs : ∀ s A B, E (T s A) B = -E A (T s B))
    (hi : ∀ s A, E (T s A) (T s A) ≤ E A A)
    (ho : ∀ s, p3tCofinalOptimal o b x ρ (T s))
    (hc : p3afUnitWitnessContinuous o b x ρ T) : T p3afUnitZero = T p3afUnitOne :=
  (p3af_optimal_path_constant o b x ρ T hs hi ho hc p3afUnitOne).symm

theorem p3af_optimal_path_no_sign_change (T : U → V → V) (σ τ : TreeN → Bool)
    (hs : ∀ s A B, E (T s A) B = -E A (T s B))
    (hi : ∀ s A, E (T s A) (T s A) ≤ E A A)
    (ho : ∀ s, p3tCofinalOptimal o b x ρ (T s))
    (hc : p3afUnitWitnessContinuous o b x ρ T)
    (h0 : ∀ A, T p3afUnitZero A = Jσ σ A) (h1 : ∀ A, T p3afUnitOne A = Jσ τ A) : σ = τ := by
  apply p3v_signed_injective o b x ρ
  intro A
  have he := congrFun (p3af_optimal_path_endpoints o b x ρ T hs hi ho hc) A
  exact (h0 A).symm.trans (he.trans (h1 A))

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3afUnitWitnessContinuous
#print axioms LocalStar.Rootless.p3af_optimal_path_constant
#print axioms LocalStar.Rootless.p3af_optimal_path_endpoints
#print axioms LocalStar.Rootless.p3af_optimal_path_no_sign_change
