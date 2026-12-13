module

public import LocalStar.GreenKernel
public import LocalStar.GroundedExamples

@[expose] public section

/-!
# Task 05 — D12 (generic part). Inverse of the two-terminal derived response `{root, c :: root}`

For every `b ≥ 2` and child `c`, Task 04 proved (`Klim_two`)
`Klim_{r,c} = [[ (b−1) + 1/b, −1 ], [ −1, b ]]`.  Here the inverse response is computed
**from its defining unit-source equations** (`Ginv_right`, i.e. only from the finite linear
system), giving

* `(b−1) · G(r,r) = 1`, `b(b−1) · G(c,r) = 1`, `b(b−1) · G(r,c) = 1`,
  `G(c,c) = ((b−1) + 1/b) · G(r,c)` (`Ginv_two`);
* the singleton inverse `(b−1) · G_{r}(r,r) = 1` (`Ginv_root`);
* the **projective regression** (`two_projective_regression`): the principal `(r,r)` entries of
  the *responses* differ (`Klim_{r,c}(r,r) ≠ Klim_{r}(r,r)`), while those of the *inverse*
  responses agree;
* the root row of the pointwise Kirchhoff identity for a unit source at the root, checked
  directly from these values over the `b` neighbours of the root (`root_row_explicit`).
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLT PathLE succ)

namespace LocalStar

namespace Green

open FTree Ground Shunt
open Wired (Ginf binv)

variable {b : TreeN}

theorem neg_one_mul' (a : QStar) : -𝟙 * a = -a := by rw [neg_mul, one_mul]

/-- **Inverse of the two-terminal response**, from the unit-source systems. -/
theorem Ginv_two (hb : PathLT TreeN.one b) (c : Child b) :
    Ginf b * Ginv (twoTerm c) [] [] = 𝟙 ∧
      natCast b * Ginf b * Ginv (twoTerm c) [c] [] = 𝟙 ∧
      natCast b * Ginf b * Ginv (twoTerm c) [] [c] = 𝟙 ∧
      Ginv (twoTerm c) [c] [c] = (Ginf b + binv b) * Ginv (twoTerm c) [] [c] ∧
      Ginv (twoTerm c) [] [] = natCast b * Ginv (twoTerm c) [c] [] := by
  have hb0 := Wired.zero_lt_of_one_lt hb
  obtain ⟨k1, k2, k3, k4⟩ := Klim_two hb c
  have hR := Ginv_right hb (twoTerm c)
  have hr : InL ([] : Word (Child b)) (twoTerm c).list := Or.inl rfl
  have hk : InL ([c] : Word (Child b)) (twoTerm c).list := Or.inr (Or.inl rfl)
  have hne : ([c] : Word (Child b)) ≠ [] := fun e => nomatch e
  have e11 := hR [] [] hr hr
  have e21 := hR [c] [] hk hr
  have e12 := hR [] [c] hr hk
  have e22 := hR [c] [c] hk hk
  change Klim (twoTerm c) [] [] * Ginv (twoTerm c) [] [] + (Klim (twoTerm c) [] [c] * Ginv (twoTerm c) [c] [] + 𝟘) = pt ([] : Word (Child b)) [] at e11
  change Klim (twoTerm c) [c] [] * Ginv (twoTerm c) [] [] + (Klim (twoTerm c) [c] [c] * Ginv (twoTerm c) [c] [] + 𝟘) = pt ([] : Word (Child b)) [c] at e21
  change Klim (twoTerm c) [] [] * Ginv (twoTerm c) [] [c] + (Klim (twoTerm c) [] [c] * Ginv (twoTerm c) [c] [c] + 𝟘) = pt ([c] : Word (Child b)) [] at e12
  change Klim (twoTerm c) [c] [] * Ginv (twoTerm c) [] [c] + (Klim (twoTerm c) [c] [c] * Ginv (twoTerm c) [c] [c] + 𝟘) = pt ([c] : Word (Child b)) [c] at e22
  generalize ha : Ginv (twoTerm c) [] [] = a at e11 e21
  generalize hd : Ginv (twoTerm c) [c] [] = d at e11 e21
  generalize he : Ginv (twoTerm c) [] [c] = e at e12 e22
  generalize hf : Ginv (twoTerm c) [c] [c] = f at e12 e22
  rw [k1, k3, pt_self, add_zero, neg_one_mul'] at e11
  rw [k2, k4, pt_ne hne, add_zero, neg_one_mul'] at e21
  rw [k1, k3, pt_ne (fun e => hne e.symm), add_zero, neg_one_mul'] at e12
  rw [k2, k4, pt_self, add_zero, neg_one_mul'] at e22
  -- column of the root
  have had : a = natCast b * d := by
    rw [add_comm] at e21
    exact (eq_of_add_neg_eq_zero e21).symm
  have hPd : natCast b * Ginf b * d = 𝟙 := by
    rw [had, right_distrib, mul_comm (binv b), mul_assoc (natCast b) d (binv b),
      mul_comm d (binv b), ← mul_assoc (natCast b) (binv b) d, Wired.natCast_mul_binv hb0, one_mul,
      add_assoc, add_neg_cancel, add_zero, mul_left_comm, ← mul_assoc] at e11
    exact e11
  -- column of the child
  have hfe : f = (Ginf b + binv b) * e := (eq_of_add_neg_eq_zero e12).symm
  have hPe : natCast b * Ginf b * e = 𝟙 := by
    rw [hfe, ← mul_assoc, left_distrib, Wired.natCast_mul_binv hb0, right_distrib, one_mul,
      add_comm, add_assoc, add_neg_cancel, add_zero] at e22
    exact e22
  refine ⟨?_, hPd, hPe, hfe, had⟩
  rw [had, mul_left_comm, ← mul_assoc]
  exact hPd

/-- The singleton-root inverse: `(b − 1) · G_{r}(r,r) = 1`. -/
theorem Ginv_root (hb : PathLT TreeN.one b) : Ginf b * Ginv (rootTerm b) [] [] = 𝟙 := by
  have h := Ginv_right hb (rootTerm b) [] [] (Or.inl rfl) (Or.inl rfl)
  change Klim (rootTerm b) [] [] * Ginv (rootTerm b) [] [] + 𝟘 = pt ([] : Word (Child b)) [] at h
  rw [Klim_root hb, add_zero, pt_self] at h
  exact h

/-- **Projective regression** (A3): the principal `(r,r)` entries of the two-terminal and the
singleton *responses* differ (`(b−1) + 1/b` versus `b − 1`), whereas the principal `(r,r)`
entries of their *inverse responses* agree, and both equal `1/(b−1)`. -/
theorem two_projective_regression (hb : PathLT TreeN.one b) (c : Child b) :
    Klim (twoTerm c) [] [] ≠ Klim (rootTerm b) [] [] ∧
      Ginv (twoTerm c) [] [] = Ginv (rootTerm b) [] [] ∧
      Ginv (rootTerm b) [] [] = inv (Ginf b) := by
  have hb0 := Wired.zero_lt_of_one_lt hb
  refine ⟨fun e => ?_, Ginv_projective hb (fun z hz => (rootTerm_split c z).mpr (Or.inl hz))
    (Or.inl rfl) (Or.inl rfl), ?_⟩
  · rw [(Klim_two hb c).1, Klim_root hb] at e
    have h2 : binv b = 𝟘 := by
      have h3 := congrArg (fun t => -Ginf b + t) e
      have h4 : -Ginf b + (Ginf b + binv b) = -Ginf b + (Ginf b + 𝟘) := by
        show _ = -Ginf b + (Ginf b + 𝟘)
        rw [add_zero]
        exact h3
      rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h4
      exact h4
    have h5 := Wired.natCast_mul_binv hb0
    rw [h2, mul_zero] at h5
    exact one_ne_zero' h5.symm
  · rw [← one_mul (Ginv (rootTerm b) [] []), ← inv_mul_self (ne_zero_of_pos (Ginf_pos hb)),
      mul_assoc, Ginv_root hb, mul_one]

/-- The kernel values used in the root row. -/
theorem Gb_root_values (hb : PathLT TreeN.one b) (c : Child b) :
    Gb ([] : Word (Child b)) [] = Ginv (twoTerm c) [] [] ∧
      Gb [c] ([] : Word (Child b)) = Ginv (twoTerm c) [c] [] :=
  ⟨Gb_indep hb (Or.inl rfl) (Or.inl rfl), Gb_indep hb (Or.inr (Or.inl rfl)) (Or.inl rfl)⟩

/-- **Explicit root row** of the pointwise Green identity for a unit source at the root: using the
values `G(r,r)` and `G(c,r)` over the `b` neighbours `c :: root`,
`Σ_c (G(r,r) − G(c,r)) = 1` — computed from the two-terminal inverses, without invoking the
general Kirchhoff theorem — and this sum is `infLap (G_b(·, root)) root`. -/
theorem root_row_explicit (hb : PathLT TreeN.one b) :
    sumC b (fun c => Gb ([] : Word (Child b)) [] + -Gb [c] ([] : Word (Child b))) = 𝟙 ∧
      Wired.infLap (fun z => Gb z ([] : Word (Child b))) [] =
        sumC b (fun c => Gb ([] : Word (Child b)) [] + -Gb [c] ([] : Word (Child b))) := by
  have hb0 := Wired.zero_lt_of_one_lt hb
  refine ⟨?_, by rw [Wired.infLap_root, add_zero]⟩
  have hterm : ∀ c : Child b, Gb ([] : Word (Child b)) [] + -Gb [c] ([] : Word (Child b)) =
      Gb ([] : Word (Child b)) [] + -(binv b * Gb ([] : Word (Child b)) []) := fun c => by
    obtain ⟨g1, g2⟩ := Gb_root_values hb c
    obtain ⟨_, _, _, _, h5⟩ := Ginv_two hb c
    rw [g2, g1, h5, ← mul_assoc, Wired.binv_mul_natCast hb0, one_mul]
  rw [sumC_congr hterm, sumC_const, left_distrib, mul_neg, ← mul_assoc, Wired.natCast_mul_binv hb0,
    one_mul]
  have hroot := (Ginv_two hb (Child.first hb0)).1
  rw [← (Gb_root_values hb (Child.first hb0)).1] at hroot
  have e : natCast b * Gb ([] : Word (Child b)) [] + -Gb ([] : Word (Child b)) [] =
      Ginf b * Gb ([] : Word (Child b)) [] := by
    show _ = (natCast b + -𝟙) * _
    rw [right_distrib, neg_mul, one_mul]
  rw [e, hroot]

/-- The `(c,c)` entry in cleared form: `b · b(b−1) · G(c,c) = b(b−1) + 1`. -/
theorem Ginv_two_cc (hb : PathLT TreeN.one b) (c : Child b) :
    natCast b * (natCast b * Ginf b) * Ginv (twoTerm c) [c] [c] = natCast b * Ginf b + 𝟙 := by
  have hb0 := Wired.zero_lt_of_one_lt hb
  obtain ⟨_, _, hPe, hfe, _⟩ := Ginv_two hb c
  rw [hfe, mul_assoc (natCast b) (natCast b * Ginf b), mul_left_comm (natCast b * Ginf b),
    ← mul_assoc (natCast b), hPe, mul_one, left_distrib, Wired.natCast_mul_binv hb0]

end Green

end LocalStar
end
