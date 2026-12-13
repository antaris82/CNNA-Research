module

public import LocalStar.ZornSkewAction
public import LocalStar.ZornTransport

@[expose] public section

/-!
# Task 14 — regression controls at arity four

Concrete instances of the universal Task 14 theorems (not substitutes for them): explicit
isotropic and indefinite norm values, a square root of `−1`, the nonzero associator, the two
history orientations `±1`, a transposition, historical derivations and obstructions, the Schur
non-descent witness, and interface ambiguity.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar.Task14Tests

open LocalStar LocalStar.Zorn

/-- Split norm: `e_L ≠ 0` is isotropic, `N(e_L + e_{L*}) = 1`. -/
theorem norm_values : normZ eL = 𝟘 ∧ normZ (addZ eL eLs) = 𝟙 :=
  ⟨normZ_isotropic.2, normZ_indefinite.1⟩

/-- `q² = −1` for `q = (0, fT₁, −fT₁*, 0)`. -/
theorem q_square : zmul qJ qJ = negZ oneZ := qJ_sq

/-- `Assoc(X₁, X₂, X₃) = (−1, 0, 0, 1) ≠ 0`. -/
theorem assoc_value : toZ8 (assocZ X1 X2 X3) = ⟨-𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟙⟩ := assoc_witness.1

/-- The identity order and the order with the first two selections exchanged induce opposite
orientations. -/
theorem history_orientations : histVol ordId = 𝟙 ∧ histVol ordSw = -𝟙 :=
  ⟨(static_response_no_orientation []).2.1, (static_response_no_orientation []).2.2.1⟩

/-- A transposition is odd and reverses the product convention. -/
theorem transposition_odd : evenP (CPerm.swap q1 q2) = false ∧
    ¬ ∀ z w, actZ (CPerm.swap q1 q2) (zmul z w) = zmul (actZ (CPerm.swap q1 q2) z) (actZ (CPerm.swap q1 q2) w) :=
  ⟨evenP_swap (by decide), actZ_odd_not_aut _ (evenP_swap (by decide))⟩

/-- The transverse block of the historical commutator `J_{q₁q₂}` acts by a derivation. -/
theorem hist_derivation : IsDerivation (derivZ (ttT (histJ q1 q2))) := hist_ttT_derivation q1 q2

/-- Its block extension (with longitudinal coupling) is not a derivation. -/
theorem hist_block_obstruction : ¬ IsDerivation (blockZ (histJ_skew q1 q2)) :=
  hist_blockZ_not_derivation (by decide)

/-- A longitudinal derivation `D_ν` for `ν = fT₁`. -/
theorem nu_derivation : IsDerivation (derivNu (fT t3a)) := derivNu_derivation _

/-- Center elimination: the Zorn product does not descend. -/
theorem schur_no_descent : ¬ Descends schurZ := schurZ_not_descends

/-- Interface ambiguity for the identity history. -/
theorem interface_identity_history :
    (∃ Rw, InL Rw orders4 ∧ ∀ z w, prodH ordId z w = prodH Rw z w) ∧
    (∃ Rw, InL Rw orders4 ∧ ¬ ∀ z w, prodH ordId z w = prodH Rw z w) :=
  interface_ambiguity ordId_mem

end LocalStar.Task14Tests
end
