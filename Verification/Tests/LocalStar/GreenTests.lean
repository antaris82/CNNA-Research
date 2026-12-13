module

public import LocalStar.GreenExamples
public import LocalStar.GreenOperator
public import LocalStar.GroundedResponseIdentities

@[expose] public section

/-!
# Task 05 — D12. Exact rational controls for the Green construction (Lean-checked)

All numbers are exact `QStar` expressions (`natCast` of `TreeN` constants and intrinsic inverses).
They are instances of the generic theorems, not hypotheses for them.

`b = 4`, root `r = []`, child `c = [c4]`:

* `Klim_{r,c} = [[13/4, −1], [−1, 4]]` (Task 04, `test4_two_values`);
* its inverse **from the unit-source systems**: `G_{r,c} = [[1/3, 1/12], [1/12, 13/48]]`
  (`test4_Ginv_values`, both cleared and as explicit inverses);
* restriction to `{r}`: `G_{r,c}(r,r) = G_{r}(r,r) = 1/3`, the inverse of `Klim_{r} = 3`, while
  `Klim_{r,c}(r,r) = 13/4 ≠ 3` (`test4_projective`);
* the root row of the pointwise Green identity for a unit source at the root, summed explicitly
  over the four neighbours of the root (`test4_root_row`);
* a nonroot source `y = [c4]` (`test4_nonroot`): `G_b(c,c) = 13/48` and the Kirchhoff identity at
  `y`, at the root and at a grandchild.

`b = 2`: `G_{r,c} = [[1, 1/2], [1/2, 3/4]]`, root row, nonroot source (`test2_*`).
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLT PathLE succ)

namespace LocalStar.GreenTests

open LocalStar.Ground LocalStar.Shunt LocalStar.FTree LocalStar.Green
open LocalStar.Wired (Ginf binv)
open LocalStar.WiredResistanceIdentities (h02 h12 h04 h14 test_b4_Ginf)
open LocalStar.GroundedResponseIdentities (c4 c2 Ginf_two)

/-! ## `b = 4` -/

theorem three_ne_zero : (natCast three : QStar) ≠ 𝟘 := natCast_succ_ne_zero TreeN.two

theorem twelve_ne_zero : (natCast (four * three) : QStar) ≠ 𝟘 := by
  rw [natCast_mul]
  exact mul_ne_zero' (natCast_ne_zero_of_pos h04) three_ne_zero

/-- **`b = 4` two-terminal inverse** (cleared form): `3·G(r,r) = 1`, `12·G(c,r) = 1`,
`12·G(r,c) = 1`, `48·G(c,c) = 13` (with `12 = 4·3`, `48 = 4·12`, `13 = 12 + 1`). -/
theorem test4_Ginv_values :
    natCast three * Ginv (twoTerm c4) [] [] = 𝟙 ∧
      natCast (four * three) * Ginv (twoTerm c4) [c4] [] = 𝟙 ∧
      natCast (four * three) * Ginv (twoTerm c4) [] [c4] = 𝟙 ∧
      natCast four * natCast (four * three) * Ginv (twoTerm c4) [c4] [c4] =
        natCast (four * three) + 𝟙 := by
  obtain ⟨h1, h2, h3, _, _⟩ := Ginv_two h14 c4
  have h4 := Ginv_two_cc h14 c4
  rw [test_b4_Ginf] at h1 h2 h3 h4
  rw [natCast_mul]
  exact ⟨h1, h2, h3, h4⟩

/-- **`b = 4` two-terminal inverse** as explicit intrinsic fractions:
`G = [[1/3, 1/12], [1/12, 13/48]]`. -/
theorem test4_Ginv_explicit :
    Ginv (twoTerm c4) [] [] = inv (natCast three) ∧
      Ginv (twoTerm c4) [c4] [] = inv (natCast (four * three)) ∧
      Ginv (twoTerm c4) [] [c4] = inv (natCast (four * three)) ∧
      Ginv (twoTerm c4) [c4] [c4] =
        inv (natCast four * natCast (four * three)) * (natCast (four * three) + 𝟙) := by
  obtain ⟨h1, h2, h3, h4⟩ := test4_Ginv_values
  have h48 : (natCast four * natCast (four * three) : QStar) ≠ 𝟘 :=
    mul_ne_zero' (natCast_ne_zero_of_pos h04) twelve_ne_zero
  refine ⟨?_, ?_, ?_, eq_inv_mul_of_mul_eq h48 h4⟩
  · rw [eq_inv_mul_of_mul_eq three_ne_zero h1, mul_one]
  · rw [eq_inv_mul_of_mul_eq twelve_ne_zero h2, mul_one]
  · rw [eq_inv_mul_of_mul_eq twelve_ne_zero h3, mul_one]

/-- **Independent product check** `Klim_{r,c} · G_{r,c} = I` on the carrier, entry by entry, with
the explicit Task 04 response values. -/
theorem test4_product :
    Klim (twoTerm c4) [] [] * Ginv (twoTerm c4) [] [] + Klim (twoTerm c4) [] [c4] * Ginv (twoTerm c4) [c4] [] = 𝟙 ∧
      Klim (twoTerm c4) [c4] [] * Ginv (twoTerm c4) [] [] + Klim (twoTerm c4) [c4] [c4] * Ginv (twoTerm c4) [c4] [] = 𝟘 ∧
      Klim (twoTerm c4) [] [] * Ginv (twoTerm c4) [] [c4] + Klim (twoTerm c4) [] [c4] * Ginv (twoTerm c4) [c4] [c4] = 𝟘 ∧
      Klim (twoTerm c4) [c4] [] * Ginv (twoTerm c4) [] [c4] + Klim (twoTerm c4) [c4] [c4] * Ginv (twoTerm c4) [c4] [c4] = 𝟙 := by
  have hR := Ginv_right h14 (twoTerm c4)
  have hr : InL ([] : Word (Child four)) (twoTerm c4).list := Or.inl rfl
  have hk : InL ([c4] : Word (Child four)) (twoTerm c4).list := Or.inr (Or.inl rfl)
  have hne : ([c4] : Word (Child four)) ≠ [] := fun e => nomatch e
  have e11 := hR [] [] hr hr
  have e21 := hR [c4] [] hk hr
  have e12 := hR [] [c4] hr hk
  have e22 := hR [c4] [c4] hk hk
  change _ + (_ + 𝟘) = pt ([] : Word (Child four)) [] at e11
  change _ + (_ + 𝟘) = pt ([] : Word (Child four)) [c4] at e21
  change _ + (_ + 𝟘) = pt ([c4] : Word (Child four)) [] at e12
  change _ + (_ + 𝟘) = pt ([c4] : Word (Child four)) [c4] at e22
  rw [add_zero, pt_self] at e11 e22
  rw [add_zero, pt_ne hne] at e21
  rw [add_zero, pt_ne (fun e => hne e.symm)] at e12
  exact ⟨e11, e21, e12, e22⟩

/-- **Projective control** (`b = 4`): the singleton response `Klim_{r} = 3` has inverse `1/3`,
which equals the `(r,r)` entry of `G_{r,c}`; the responses' `(r,r)` entries `13/4` and `3` differ. -/
theorem test4_projective :
    Klim (rootTerm four) [] [] = natCast three ∧
      natCast three * Ginv (rootTerm four) [] [] = 𝟙 ∧
      Ginv (twoTerm c4) [] [] = Ginv (rootTerm four) [] [] ∧
      Klim (twoTerm c4) [] [] ≠ Klim (rootTerm four) [] [] := by
  obtain ⟨hne, heq, _⟩ := two_projective_regression h14 c4
  have h := Ginv_root h14
  rw [test_b4_Ginf] at h
  exact ⟨LocalStar.GroundedResponseIdentities.test4_root_limit, h, heq, hne⟩

/-- **Root row** (`b = 4`, unit source at the root): explicit sum over the four neighbours
`c :: root`, `Σ_c (G(r,r) − G(c,r)) = 4 · (1/3 − 1/12) = 1`, and it is the Kirchhoff current. -/
theorem test4_root_row :
    sumC four (fun c => Gb ([] : Word (Child four)) [] + -Gb [c] ([] : Word (Child four))) = 𝟙 ∧
      Wired.infLap (fun z => Gb z ([] : Word (Child four))) [] = 𝟙 ∧
      natCast three * Gb ([] : Word (Child four)) [] = 𝟙 ∧
      natCast (four * three) * Gb [c4] ([] : Word (Child four)) = 𝟙 := by
  obtain ⟨h1, h2⟩ := root_row_explicit h14
  obtain ⟨g1, g2⟩ := Gb_root_values h14 c4
  obtain ⟨v1, v2, _, _⟩ := test4_Ginv_values
  refine ⟨h1, h2.trans h1, ?_, ?_⟩
  · rw [g1]; exact v1
  · rw [g2]; exact v2

/-- **Nonroot source** (`b = 4`, `y = [c4]`): the diagonal value `G_b(y,y) = 13/48`, and the
Kirchhoff identity `infLap (G_b(·,y)) = δ_y` at `y`, at the root and at the grandchild `c4 :: y`. -/
theorem test4_nonroot :
    natCast four * natCast (four * three) * Gb [c4] ([c4] : Word (Child four)) =
        natCast (four * three) + 𝟙 ∧
      Wired.infLap (fun z => Gb z ([c4] : Word (Child four))) [c4] = 𝟙 ∧
      Wired.infLap (fun z => Gb z ([c4] : Word (Child four))) [] = 𝟘 ∧
      Wired.infLap (fun z => Gb z ([c4] : Word (Child four))) [c4, c4] = 𝟘 := by
  have hne : ([] : Word (Child four)) ≠ [c4] := fun e => nomatch e
  have hne2 : ([c4, c4] : Word (Child four)) ≠ [c4] := fun e => nomatch e
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Gb_indep h14 (C := twoTerm c4) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))]
    exact test4_Ginv_values.2.2.2
  · rw [Gb_kirchhoff h14, pt_self]
  · rw [Gb_kirchhoff h14, pt_ne hne]
  · rw [Gb_kirchhoff h14, pt_ne hne2]

/-- Positive Green pairing of a unit charge (`b = 4`) equals the positive diagonal kernel entry. -/
theorem test4_pairing_unit : pairG (Charge.unit ([c4] : Word (Child four))) (Charge.unit [c4]) =
    Gb [c4] [c4] ∧ 𝟘 < Gb ([c4] : Word (Child four)) [c4] := by
  refine ⟨?_, Gb_diag_pos h14 _⟩
  show pt [c4] [c4] * Green (Charge.unit [c4]) [c4] + 𝟘 = _
  rw [pt_self, one_mul, add_zero, Green_unit]

/-! ## `b = 2` -/

/-- **`b = 2` two-terminal inverse**: `G_{r,c} = [[1, 1/2], [1/2, 3/4]]` in cleared form
(`G(r,r) = 1`, `2·G(c,r) = 1`, `2·G(r,c) = 1`, `2·2·G(c,c) = 3`). -/
theorem test2_Ginv_values :
    Ginv (twoTerm c2) [] [] = 𝟙 ∧
      natCast TreeN.two * Ginv (twoTerm c2) [c2] [] = 𝟙 ∧
      natCast TreeN.two * Ginv (twoTerm c2) [] [c2] = 𝟙 ∧
      natCast TreeN.two * natCast TreeN.two * Ginv (twoTerm c2) [c2] [c2] = natCast TreeN.two + 𝟙 := by
  obtain ⟨h1, h2, h3, _, _⟩ := Ginv_two h12 c2
  have h4 := Ginv_two_cc h12 c2
  rw [Ginf_two, one_mul] at h1
  rw [Ginf_two, mul_one] at h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- `b = 2` root row and singleton inverse (`Klim_{r} = 1`, `G_{r}(r,r) = 1`). -/
theorem test2_root_row :
    sumC TreeN.two (fun c => Gb ([] : Word (Child TreeN.two)) [] + -Gb [c] ([] : Word (Child TreeN.two))) = 𝟙 ∧
      Ginv (rootTerm TreeN.two) [] [] = 𝟙 ∧ Ginv (twoTerm c2) [] [] = Ginv (rootTerm TreeN.two) [] [] := by
  obtain ⟨_, heq, _⟩ := two_projective_regression h12 c2
  have h := Ginv_root h12
  rw [Ginf_two, one_mul] at h
  exact ⟨(root_row_explicit h12).1, h, heq⟩

/-- `b = 2` nonroot source `y = [c2]`: `4·G_b(y,y) = 3` and the Kirchhoff identity at `y` and at
the root. -/
theorem test2_nonroot :
    natCast TreeN.two * natCast TreeN.two * Gb [c2] ([c2] : Word (Child TreeN.two)) =
        natCast TreeN.two + 𝟙 ∧
      Wired.infLap (fun z => Gb z ([c2] : Word (Child TreeN.two))) [c2] = 𝟙 ∧
      Wired.infLap (fun z => Gb z ([c2] : Word (Child TreeN.two))) [] = 𝟘 := by
  have hne : ([] : Word (Child TreeN.two)) ≠ [c2] := fun e => nomatch e
  refine ⟨?_, ?_, ?_⟩
  · rw [Gb_indep h12 (C := twoTerm c2) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))]
    exact test2_Ginv_values.2.2.2
  · rw [Gb_kirchhoff h12, pt_self]
  · rw [Gb_kirchhoff h12, pt_ne hne]

/-- Nonuniqueness control (`b = 2`): `Green φ + 1` also solves the Poisson equation for the unit
source at the root. -/
theorem test2_not_unique (x : Word (Child TreeN.two)) :
    Wired.infLap (fun z => Green (Charge.unit []) z + 𝟙) x = pt [] x ∧
      Wired.infLap (fun _ => (𝟙 : QStar)) x = 𝟘 :=
  ⟨(poisson_not_unique h12 (Charge.unit []) one_ne_zero').1 x, infLap_const 𝟙 x⟩

end LocalStar.GreenTests
end
