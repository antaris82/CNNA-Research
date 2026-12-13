module

public import LocalStar.FinCoerciveB1
public import LocalStar.GreenIdentify
public import LocalStar.GreenTests

@[expose] public section

/-!
# Task 06 — E14. Exact rational controls (Lean-checked)

All values are exact `QStar` expressions; each test instantiates the generic theorems.

* **(a) A3 sides** for `δ_root = ballPot b 0`: `E₀ = b`, `S₀ = 1`, and `c_b ≤ b ≤ C_b`, with the
  exact constants `c_2 · 6 = 1`, `c_4 · 10 = 9` (`test2_A3`, `test4_A3`).
* **(b) Nested grounded truncations for a root unit charge** (`B = {root}`, `N = 1`): the grounded
  energies are the derived wired resistances, `Egr_k = R_{k+2}` (`root_Egr`).
  `b = 2`: `Egr_0 = 3/4`, `Egr_1 = 7/8`, cross energy `𝓔₀(u_1,u_0) = 3/4`, squared difference
  `E₀(u_1 − u_0) = 1/8`.  `b = 4`: `Egr_0 = 5/16`, `Egr_1 = 21/64`, `E₀(u_1 − u_0) = 1/64`.
* **(c) Nonroot charge** at `[c]` on `B = {root, [c]}`, `N = 2`: cross energy, squared difference and
  Pythagoras against `Egr` (`test2_nonroot_cross`, `test4_nonroot_cross`).
* **(d) Detectable distinction** (`b = 2`): the completed energy of the Green class of the root unit
  charge is `⟨δ,δ⟩_G = 1`, whereas the finite grounded energy at depth `2` is `3/4`; they are
  *different* (`test2_distinction`), so a finite grounded energy is not the energy of the global
  Green potential without the limit theorem.
-/

open CSR CRing TField TOField FinSum ListOps TreeR
open TreeN (PathLT PathLE succ)

namespace LocalStar.DeltaEnergyWitnesses

open LocalStar.Ground LocalStar.Shunt LocalStar.FTree LocalStar.Green LocalStar.Energy
open LocalStar.Wired (binv wiredR)
open LocalStar.WiredResistanceIdentities (h02 h12 h04 h14 test_b2_n2 test_b4_n2 sixteen)
open LocalStar.GroundedResponseIdentities (c4 c2)

/-! ## (a) The two sides of A3 on `δ_root` -/

theorem delta_energy (b : TreeN) : energy0 (ballPot b TreeN.zero) = natCast b := by
  rw [ballPot_energy, show Wired.powN b TreeN.zero = TreeN.one from rfl, natCast_one, mul_one]

theorem delta_pair (b : TreeN) : pair0 (ballPot b TreeN.zero) (ballPot b TreeN.zero) = 𝟙 := by
  rw [ballPot_pair]
  exact add_zero 𝟙

theorem delta_nonzero (b : TreeN) : (ballPot b TreeN.zero).fn [] ≠ 𝟘 := by
  rw [ballPot_in (x := []) (TreeN.zero_le _)]
  exact one_ne_zero'

theorem natCast_two_eq : natCast (K := QStar) TreeN.two = 𝟙 + 𝟙 := by
  rw [show natCast (K := QStar) TreeN.two = 𝟙 + natCast TreeN.one from rfl, natCast_one]

theorem two_sub_one : natCast (K := QStar) TreeN.two + -𝟙 = 𝟙 := by
  rw [natCast_two_eq, add_assoc, add_neg_cancel, add_zero]

theorem four_sub_one : natCast (K := QStar) four + -𝟙 = natCast three := by
  rw [show natCast (K := QStar) four = 𝟙 + natCast three from rfl, add_comm 𝟙, add_assoc,
    add_neg_cancel, add_zero]

theorem den_ne_zero (b : TreeN) : (𝟙 + 𝟙) * (natCast (K := QStar) b + 𝟙) ≠ 𝟘 :=
  ne_zero_of_pos (cUp_pos b)

/-- **`b = 2`, A3 on `δ_root`**: `E₀ = 2`, `S₀ = 1`, `c_2 · 6 = 1` (`c_2 = 1/6`), `C_2 = 6`, and both
inequalities. -/
theorem test2_A3 :
    energy0 (ballPot TreeN.two TreeN.zero) = natCast TreeN.two ∧
      pair0 (ballPot TreeN.two TreeN.zero) (ballPot TreeN.two TreeN.zero) = 𝟙 ∧
      cLow TreeN.two * ((𝟙 + 𝟙) * (natCast TreeN.two + 𝟙)) = 𝟙 ∧
      cUp TreeN.two = (𝟙 + 𝟙) * (natCast TreeN.two + 𝟙) ∧
      cLow TreeN.two * pair0 (ballPot TreeN.two TreeN.zero) (ballPot TreeN.two TreeN.zero) ≤
        energy0 (ballPot TreeN.two TreeN.zero) ∧
      energy0 (ballPot TreeN.two TreeN.zero) ≤
        cUp TreeN.two * pair0 (ballPot TreeN.two TreeN.zero) (ballPot TreeN.two TreeN.zero) := by
  refine ⟨delta_energy _, delta_pair _, ?_, rfl, coercive_lower h02 _, coercive_upper _⟩
  unfold cLow
  rw [two_sub_one, one_mul, one_mul, inv_mul_self (den_ne_zero _)]

/-- **`b = 4`, A3 on `δ_root`**: `E₀ = 4`, `S₀ = 1`, `c_4 · 10 = 9` (`c_4 = 9/10`), and both
inequalities. -/
theorem test4_A3 :
    energy0 (ballPot four TreeN.zero) = natCast four ∧
      pair0 (ballPot four TreeN.zero) (ballPot four TreeN.zero) = 𝟙 ∧
      cLow four * ((𝟙 + 𝟙) * (natCast four + 𝟙)) = natCast three * natCast three ∧
      cLow four * pair0 (ballPot four TreeN.zero) (ballPot four TreeN.zero) ≤
        energy0 (ballPot four TreeN.zero) ∧
      energy0 (ballPot four TreeN.zero) ≤
        cUp four * pair0 (ballPot four TreeN.zero) (ballPot four TreeN.zero) := by
  refine ⟨delta_energy _, delta_pair _, ?_, coercive_lower h04 _, coercive_upper _⟩
  unfold cLow
  rw [four_sub_one, mul_assoc, inv_mul_self (den_ne_zero _), mul_one]

/-! ## (b) Root unit charge: the grounded energies are wired resistances -/

theorem root_adm (b : TreeN) : Admissible (rootTerm b) (succ TreeN.zero) :=
  rootTerm_admissible (TreeN.zero_lt_succ _)

theorem root_supp (b : TreeN) :
    ∀ z, InL z (Charge.unit ([] : Word (Child b))).supp → InL z (rootTerm b).list := fun _ h => h

/-- **Root unit charge**: `Egr 1 k {root} δ = R_{k+2}` (the derived wired resistance). -/
theorem root_Egr {b : TreeN} (hb : PathLT TreeN.one b) (k : TreeN) :
    Egr (succ TreeN.zero) k (rootTerm b) (Charge.unit ([] : Word (Child b))).fn =
      wiredR b (succ TreeN.zero + succ k) := by
  have hb0 := Wired.zero_lt_of_one_lt hb
  have hn : PathLT TreeN.zero (succ TreeN.zero + succ k) :=
    TreeN.lt_of_lt_of_le (TreeN.zero_lt_succ _) (TreeN.le_add_left _ _)
  have h := wgr_solves hb (root_adm b) k (pt []) [] (Or.inl rfl)
  change Kgr (succ TreeN.zero + succ k) (rootTerm b) [] [] *
    wgr (succ TreeN.zero) k (rootTerm b) (pt []) [] + 𝟘 = pt ([] : Word (Child b)) [] at h
  rw [tail_shunt_measured hb0 hn, add_zero, pt_self] at h
  change pt ([] : Word (Child b)) [] * wgr (succ TreeN.zero) k (rootTerm b) (pt []) [] + 𝟘 = _
  rw [pt_self, one_mul, add_zero]
  have hR : wiredR b (succ TreeN.zero + succ k) ≠ 𝟘 := ne_zero_of_pos (Wired.wiredR_pos hb0 hn)
  have h2 := congrArg (fun t => wiredR b (succ TreeN.zero + succ k) * t) h
  change _ * (_ * _) = _ * 𝟙 at h2
  rw [← mul_assoc, mul_inv_self hR, one_mul, mul_one] at h2
  exact h2

section RootCharge

variable (b : TreeN)

/-- The zero-extended grounded solutions of the root unit charge (`B = {root}`, `N = 1`). -/
def uroot (k : TreeN) : FinPot b :=
  ugr (succ TreeN.zero) k (rootTerm b) (Charge.unit ([] : Word (Child b)))

end RootCharge

/-- Cross energy and squared difference of the first two root truncations, for any `b ≥ 2`. -/
theorem root_cross {b : TreeN} (hb : PathLT TreeN.one b) :
    ebil0 (uroot b (succ TreeN.zero)) (uroot b TreeN.zero) = wiredR b (succ TreeN.zero + succ TreeN.zero) ∧
      energy0 ((uroot b (succ TreeN.zero)).sub (uroot b TreeN.zero)) =
        wiredR b (succ TreeN.zero + succ (succ TreeN.zero)) +
          -wiredR b (succ TreeN.zero + succ TreeN.zero) := by
  have hle : PathLE TreeN.zero (succ TreeN.zero) := TreeN.zero_le _
  refine ⟨(ugr_cross_nested hb (root_adm b) _ (root_supp b) hle).trans (root_Egr hb _), ?_⟩
  unfold uroot
  rw [ugr_pythagoras hb (root_adm b) _ (root_supp b) hle, root_Egr hb, root_Egr hb]

/-- **`b = 2`, nested root truncations**: `4·Egr_0 = 3`, `8·Egr_1 = 7`, `𝓔₀(u_1,u_0) = Egr_0`,
`8·E₀(u_1 − u_0) = 1`. -/
theorem test2_root :
    Egr (succ TreeN.zero) TreeN.zero (rootTerm TreeN.two) (Charge.unit []).fn * natCast four =
        natCast three ∧
      Egr (succ TreeN.zero) (succ TreeN.zero) (rootTerm TreeN.two) (Charge.unit []).fn *
        (natCast TreeN.two * natCast four) = natCast four + natCast three ∧
      ebil0 (uroot TreeN.two (succ TreeN.zero)) (uroot TreeN.two TreeN.zero) =
        Egr (succ TreeN.zero) TreeN.zero (rootTerm TreeN.two) (Charge.unit []).fn ∧
      energy0 ((uroot TreeN.two (succ TreeN.zero)).sub (uroot TreeN.two TreeN.zero)) *
        (natCast TreeN.two * natCast four) = 𝟙 := by
  have hR2 : wiredR TreeN.two (succ TreeN.zero + succ TreeN.zero) * natCast four = natCast three :=
    test_b2_n2
  have hR3 : wiredR TreeN.two (succ TreeN.zero + succ (succ TreeN.zero)) *
      (natCast TreeN.two * natCast four) = natCast four + natCast three := by
    rw [show succ TreeN.zero + succ (succ TreeN.zero) = succ (succ TreeN.zero + succ TreeN.zero) from rfl,
      Wired.wiredR_succ h02, mul_assoc, ← mul_assoc (binv TreeN.two), Wired.binv_mul_natCast h02,
      one_mul, right_distrib, one_mul, hR2]
  obtain ⟨hc, hp⟩ := root_cross h12
  refine ⟨by rw [root_Egr h12]; exact hR2, by rw [root_Egr h12]; exact hR3,
    hc.trans (root_Egr h12 _).symm, ?_⟩
  rw [hp, right_distrib, hR3, neg_mul, mul_comm (natCast TreeN.two), ← mul_assoc, hR2,
    show natCast (K := QStar) four = 𝟙 + natCast three from rfl, natCast_two_eq, left_distrib,
    mul_one]
  generalize natCast (K := QStar) three = t
  rw [add_assoc 𝟙 t t, add_assoc 𝟙 (t + t), add_neg_cancel, add_zero]

/-- **`b = 4`, nested root truncations**: `16·Egr_0 = 5`, `64·Egr_1 = 21` (as `16 + 5`),
`𝓔₀(u_1,u_0) = Egr_0`, `64·E₀(u_1 − u_0) = 1`. -/
theorem test4_root :
    Egr (succ TreeN.zero) TreeN.zero (rootTerm four) (Charge.unit []).fn * natCast sixteen =
        natCast WiredResistanceIdentities.five ∧
      Egr (succ TreeN.zero) (succ TreeN.zero) (rootTerm four) (Charge.unit []).fn *
        (natCast four * natCast sixteen) = natCast sixteen + natCast WiredResistanceIdentities.five ∧
      ebil0 (uroot four (succ TreeN.zero)) (uroot four TreeN.zero) =
        Egr (succ TreeN.zero) TreeN.zero (rootTerm four) (Charge.unit []).fn ∧
      energy0 ((uroot four (succ TreeN.zero)).sub (uroot four TreeN.zero)) *
        (natCast four * natCast sixteen) = 𝟙 := by
  have hR2 : wiredR four (succ TreeN.zero + succ TreeN.zero) * natCast sixteen =
      natCast WiredResistanceIdentities.five := test_b4_n2
  have hR3 : wiredR four (succ TreeN.zero + succ (succ TreeN.zero)) *
      (natCast four * natCast sixteen) = natCast sixteen + natCast WiredResistanceIdentities.five := by
    rw [show succ TreeN.zero + succ (succ TreeN.zero) = succ (succ TreeN.zero + succ TreeN.zero) from rfl,
      Wired.wiredR_succ h04, mul_assoc, ← mul_assoc (binv four), Wired.binv_mul_natCast h04,
      one_mul, right_distrib, one_mul, hR2]
  obtain ⟨hc, hp⟩ := root_cross h14
  refine ⟨by rw [root_Egr h14]; exact hR2, by rw [root_Egr h14]; exact hR3,
    hc.trans (root_Egr h14 _).symm, ?_⟩
  rw [hp, right_distrib, hR3, neg_mul, mul_comm (natCast four), ← mul_assoc, hR2,
    show natCast (K := QStar) WiredResistanceIdentities.five = 𝟙 + natCast four from rfl,
    show sixteen = four * four from rfl, natCast_mul, right_distrib, one_mul]
  generalize natCast (K := QStar) four = f
  rw [add_left_comm (f * f) 𝟙 f, add_comm f (f * f), add_assoc 𝟙 (f * f + f), add_neg_cancel,
    add_zero]

/-! ## (c) A charge at a nonroot address -/

theorem nonroot_supp {b : TreeN} (c : Child b) :
    ∀ z, InL z (Charge.unit [c]).supp → InL z (twoTerm c).list := fun _ h => Or.inr h

/-- **Nonroot charge** at `[c]` (`B = {root,[c]}`, `N = 2`, any `b ≥ 2`): cross energy, squared
difference and the energy bounds `0 ≤ Egr_0 ≤ Egr_1 ≤ ⟨δ_c, δ_c⟩_G = G_b(c,c)`. -/
theorem nonroot_cross {b : TreeN} (hb : PathLT TreeN.one b) (c : Child b) :
    ebil0 (ugr TreeN.two (succ TreeN.zero) (twoTerm c) (Charge.unit [c]))
        (ugr TreeN.two TreeN.zero (twoTerm c) (Charge.unit [c])) =
        Egr TreeN.two TreeN.zero (twoTerm c) (Charge.unit [c]).fn ∧
      energy0 ((ugr TreeN.two (succ TreeN.zero) (twoTerm c) (Charge.unit [c])).sub
        (ugr TreeN.two TreeN.zero (twoTerm c) (Charge.unit [c]))) =
        Egr TreeN.two (succ TreeN.zero) (twoTerm c) (Charge.unit [c]).fn +
          -Egr TreeN.two TreeN.zero (twoTerm c) (Charge.unit [c]).fn ∧
      Egr TreeN.two TreeN.zero (twoTerm c) (Charge.unit [c]).fn ≤
        Egr TreeN.two (succ TreeN.zero) (twoTerm c) (Charge.unit [c]).fn ∧
      Egr TreeN.two (succ TreeN.zero) (twoTerm c) (Charge.unit [c]).fn ≤
        pairG (Charge.unit [c]) (Charge.unit [c]) := by
  have hN := twoTerm_admissible c
  have hs := nonroot_supp c
  have hle : PathLE TreeN.zero (succ TreeN.zero) := TreeN.zero_le _
  have hp := ugr_pythagoras hb hN _ hs hle
  refine ⟨ugr_cross_nested hb hN _ hs hle, hp, ?_, energy_le_limit hb hN _ _ hs⟩
  have h := energy0_nonneg ((ugr TreeN.two (succ TreeN.zero) (twoTerm c) (Charge.unit [c])).sub
    (ugr TreeN.two TreeN.zero (twoTerm c) (Charge.unit [c])))
  rw [hp] at h
  have h2 := add_le_add_right (Egr TreeN.two TreeN.zero (twoTerm c) (Charge.unit [c]).fn) h
  rw [zero_add, add_assoc, neg_add_cancel, add_zero] at h2
  exact h2

theorem test2_nonroot_cross :
    ebil0 (ugr TreeN.two (succ TreeN.zero) (twoTerm c2) (Charge.unit [c2]))
        (ugr TreeN.two TreeN.zero (twoTerm c2) (Charge.unit [c2])) =
        Egr TreeN.two TreeN.zero (twoTerm c2) (Charge.unit [c2]).fn ∧
      energy0 ((ugr TreeN.two (succ TreeN.zero) (twoTerm c2) (Charge.unit [c2])).sub
        (ugr TreeN.two TreeN.zero (twoTerm c2) (Charge.unit [c2]))) =
        Egr TreeN.two (succ TreeN.zero) (twoTerm c2) (Charge.unit [c2]).fn +
          -Egr TreeN.two TreeN.zero (twoTerm c2) (Charge.unit [c2]).fn ∧
      Egr TreeN.two TreeN.zero (twoTerm c2) (Charge.unit [c2]).fn ≤
        Egr TreeN.two (succ TreeN.zero) (twoTerm c2) (Charge.unit [c2]).fn ∧
      Egr TreeN.two (succ TreeN.zero) (twoTerm c2) (Charge.unit [c2]).fn ≤
        pairG (Charge.unit [c2]) (Charge.unit [c2]) :=
  nonroot_cross h12 c2

theorem test4_nonroot_cross :
    ebil0 (ugr TreeN.two (succ TreeN.zero) (twoTerm c4) (Charge.unit [c4]))
        (ugr TreeN.two TreeN.zero (twoTerm c4) (Charge.unit [c4])) =
        Egr TreeN.two TreeN.zero (twoTerm c4) (Charge.unit [c4]).fn ∧
      energy0 ((ugr TreeN.two (succ TreeN.zero) (twoTerm c4) (Charge.unit [c4])).sub
        (ugr TreeN.two TreeN.zero (twoTerm c4) (Charge.unit [c4]))) =
        Egr TreeN.two (succ TreeN.zero) (twoTerm c4) (Charge.unit [c4]).fn +
          -Egr TreeN.two TreeN.zero (twoTerm c4) (Charge.unit [c4]).fn ∧
      Egr TreeN.two TreeN.zero (twoTerm c4) (Charge.unit [c4]).fn ≤
        Egr TreeN.two (succ TreeN.zero) (twoTerm c4) (Charge.unit [c4]).fn ∧
      Egr TreeN.two (succ TreeN.zero) (twoTerm c4) (Charge.unit [c4]).fn ≤
        pairG (Charge.unit [c4]) (Charge.unit [c4]) :=
  nonroot_cross h14 c4

/-- `b = 2`: the Green pairing of the nonroot unit charge is `G_2(c,c) = 3/4`. -/
theorem test2_nonroot_pairG :
    pairG (Charge.unit [c2]) (Charge.unit [c2]) * (natCast TreeN.two * natCast TreeN.two) =
      natCast TreeN.two + 𝟙 := by
  rw [pairG_witness _ _ (S := [[c2]]) ⟨fun h => h, trivial⟩ (fun y hy => pt_ne (fun e => hy (Or.inl e)))]
  change (pt [c2] [c2] * Green (Charge.unit [c2]) [c2] + 𝟘) * _ = _
  rw [pt_self, one_mul, add_zero, Green_unit, mul_comm]
  exact GreenTests.test2_nonroot.1

/-! ## (d) Finite grounded energy versus the completed energy of the Green class -/

/-- `b = 2`: `⟨δ_root, δ_root⟩_G = G_2(root,root) = 1`. -/
theorem test2_root_pairG : pairG (Charge.unit ([] : Word (Child TreeN.two))) (Charge.unit []) = 𝟙 := by
  rw [pairG_witness _ _ (S := [[]]) ⟨fun h => h, trivial⟩ (fun y hy => pt_ne (fun e => hy (Or.inl e)))]
  change pt ([] : Word (Child TreeN.two)) [] * Green (Charge.unit []) [] + 𝟘 = _
  rw [pt_self, one_mul, add_zero, Green_unit, Gb_indep h12 (C := rootTerm TreeN.two) (Or.inl rfl) (Or.inl rfl)]
  exact GreenTests.test2_root_row.2.1

/-- **Detectable distinction** (`b = 2`, root unit charge): the completed energy of the Green class
is `1`, the finite grounded energy at depth `2` is `3/4`, and the two differ. -/
theorem test2_distinction :
    cnorm2 (uphi h12 (Charge.unit [])) = ofQ 𝟙 ∧
      Egr (succ TreeN.zero) TreeN.zero (rootTerm TreeN.two) (Charge.unit []).fn * natCast four =
        natCast three ∧
      ofQ (Egr (succ TreeN.zero) TreeN.zero (rootTerm TreeN.two) (Charge.unit []).fn) ≠
        cnorm2 (uphi h12 (Charge.unit [])) := by
  have h1 : cnorm2 (uphi h12 (Charge.unit [])) = ofQ 𝟙 := by
    rw [cnorm2_uphi, test2_root_pairG]
  have h2 := test2_root.1
  refine ⟨h1, h2, fun e => ?_⟩
  rw [h1] at e
  have e2 := ofQ_injective e
  rw [e2, one_mul] at h2
  exact ne_of_lt (natCast_lt (K := QStar) (TreeN.lt_succ_self three)) h2.symm

end LocalStar.DeltaEnergyWitnesses
end
