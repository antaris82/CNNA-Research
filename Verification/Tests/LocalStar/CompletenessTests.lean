module

public import LocalStar.DeltaEnergyWitnesses
public import LocalStar.FormClosedness

@[expose] public section

/-!
# Task 07 — targeted Lean checks (`b = 1, 2, 4`)

* the scalar line through `δ_root` is inverted by evaluation at the root, and its squared
  `ℓ²` distance to the zero class is the square of the scalar (`test_line_eval`, `test_line_l2`);
* the quadratic triangle inequality is sharp enough for explicit finitely supported data
  (`test_dist_delta`: `d²(δ, 0) = 1` in the `ℓ²` completion);
* explicit (lifted) sequences converge unconditionally (`test_embedded_complete`);
* the conditional/transfer statements instantiated at `b = 1` (no coercivity: only the generic
  characterization and the form-domain/`ℓ²` transfer), `b = 2`, `b = 4` (energy/`ℓ²` transfer and
  the scalar reduction through the existing coercivity).
-/

open CSR CRing TField TOField FinSum ListOps TreeR
open TreeN (PathLT PathLE succ)

namespace LocalStar.CompletenessTests

open LocalStar.Energy LocalStar.DeltaEnergyWitnesses
open LocalStar.WiredResistanceIdentities (h12 h14)

/-- The root unit potential. -/
def delta (b : TreeN) : FinPot b := ballPot b TreeN.zero

/-- The line through `δ_root` is inverted by evaluation at the root (every `b`, `ℓ²` form). -/
theorem test_line_eval (b : TreeN) (t : TreeRStar) :
    evalC (l2_evalBound b) (lineC (l2Form b) (delta b) t) [] = t :=
  evalC_lineC (l2_evalBound b) (delta b) (rootPot_root b) t

theorem sub_zero_delta (b : TreeN) : FinPot.Eqv ((delta b).sub FinPot.zero) (delta b) :=
  sub_zero_eqv _

/-- `d²(Energy.embed δ, embed 0) = 1` in the tracked `ℓ²` completion (every `b`). -/
theorem test_dist_delta (b : TreeN) :
    cdist2 (Energy.embed (l2Form b) (delta b)) (Energy.embed (l2Form b) FinPot.zero) = ofQ 𝟙 := by
  rw [cdist2_embed, (l2Form b).sq_congr (sub_zero_delta b)]
  exact congrArg ofQ (delta_pair b)

/-- The line at a rational point is the embedded scaled potential. -/
theorem test_line_l2 (b : TreeN) (q : QStar) :
    lineC (l2Form b) (delta b) (ofQ q) = Energy.embed (l2Form b) ((delta b).smul q) :=
  cls_eq_of_seq fun _ => rfl

/-- Explicit sequences of embedded potentials, Cauchy with a modulus, converge (unconditionally). -/
theorem test_embedded_complete {b : TreeN} (Q : PosForm b) (u : TreeN → FinPot b) (ν : TreeN → TreeN)
    (hc : CompCauchyMod Q (fun i => Energy.embed Q (u i)) ν) :
    ∃ (L : Comp Q) (μ : TreeN → TreeN), CompConvMod (fun i => Energy.embed Q (u i)) L μ :=
  complete_of_exists_lift hc ⟨fun i => MC.const Q (u i), fun _ => rfl⟩

/-! ## `b = 1` -/

theorem test_b1 :
    ((CompComplete (energyForm TreeN.one) → CompCauchyApprox (energyForm TreeN.one)) ∧
        (CompCauchyApprox (energyForm TreeN.one) → CompComplete (energyForm TreeN.one))) ∧
      ((FormClosed TreeN.one → CompComplete (l2Form TreeN.one)) ∧
        (CompComplete (l2Form TreeN.one) → FormClosed TreeN.one)) ∧
      (FormClosed TreeN.one → TreeR.UnrestrictedCompleteness QStar) ∧
      (FinPotChoice TreeN.one → FormClosed TreeN.one ∧ CompComplete (energyForm TreeN.one)) :=
  ⟨complete_iff_approx, formClosed_iff_l2 _, formClosed_scalar _,
    fun hc => ⟨(task07_spaces.2.2.2.2.2 _ hc).1, (task07_spaces.2.2.2.2.2 _ hc).2.2⟩⟩

/-! ## `b = 2` and `b = 4` -/

theorem test_b2 :
    ((CompComplete (energyForm TreeN.two) → CompComplete (l2Form TreeN.two)) ∧
        (CompComplete (l2Form TreeN.two) → CompComplete (energyForm TreeN.two))) ∧
      (CompComplete (energyForm TreeN.two) → TreeR.UnrestrictedCompleteness QStar) ∧
      (CompComplete (energyForm TreeN.two) → FormClosed TreeN.two) :=
  ⟨he_complete_iff_l2 h12, he_scalar h12,
    fun h => (formClosed_iff_l2 _).2 ((he_complete_iff_l2 h12).1 h)⟩

theorem test_b4 :
    ((CompComplete (energyForm four) → CompComplete (l2Form four)) ∧
        (CompComplete (l2Form four) → CompComplete (energyForm four))) ∧
      (CompComplete (energyForm four) → TreeR.UnrestrictedCompleteness QStar) ∧
      (CompComplete (energyForm four) → FormClosed four) :=
  ⟨he_complete_iff_l2 h14, he_scalar h14,
    fun h => (formClosed_iff_l2 _).2 ((he_complete_iff_l2 h14).1 h)⟩

end LocalStar.CompletenessTests
end
