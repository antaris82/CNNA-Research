import Bridge.CompactIdeal.CompactOrbit
import Mathlib.RingTheory.TwoSidedIdeal.Basic
-- CR-dot-ebd99617 (claim 6150ce7cb4b44cd2a71857a249a3f9e0): accepted candidate file candidates/CR-dot-ebd99617be38475ba8f87b028d75ccef/6150ce7cb4b44cd2a71857a249a3f9e0/CompactQuotient.lean, body verbatim; integrated as comparison module Bridge.CompactIdeal.CompactQuotient.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

namespace CNNAComparison
noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
local notation "D" => W →L[ℂ] W

def compactIdealIn (A : Subalgebra ℂ D) : TwoSidedIdeal A :=
    TwoSidedIdeal.mk' {T | IsCompactOperator ((T : D) : W → W)}
        isCompactOperator_zero
        (fun h₁ h₂ => h₁.add h₂)
        (fun h => h.neg)
        (fun {x _} h => h.clm_comp (x : D))
        (fun {_ y} h => h.comp_clm (y : D))

theorem mem_compactIdealIn_iff (A : Subalgebra ℂ D) (T : A) :
    T ∈ compactIdealIn A ↔ IsCompactOperator ((T : D) : W → W) := by
    unfold compactIdealIn
    exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

theorem compactIdealIn_closed [CompleteSpace W] (A : Subalgebra ℂ D) : IsClosed (compactIdealIn A : Set A) := by
    have hc : IsClosed {T : D | IsCompactOperator (T : W → W)} :=
        isClosed_setOfPred_isCompactOperator
    convert hc.preimage continuous_subtype_val using 1
    ext x
    exact mem_compactIdealIn_iff A x

theorem compactIdealIn_quotient_mul_comm (A : Subalgebra ℂ D)
    (h : ∀ X Y : A, IsCompactOperator (((X : D)*(Y : D)-(Y : D)*(X : D) : D) : W → W))
    (x y : (compactIdealIn A).ringCon.Quotient) : x*y=y*x := by
    let c := (compactIdealIn A).ringCon
    obtain ⟨X,rfl⟩ := c.mk'_surjective x
    obtain ⟨Y,rfl⟩ := c.mk'_surjective y
    rw [← map_mul, ← map_mul]
    apply Quot.sound
    exact h X Y

end
end CNNAComparison
