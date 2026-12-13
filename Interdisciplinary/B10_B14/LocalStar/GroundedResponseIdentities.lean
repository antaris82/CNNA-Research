module

public import LocalStar.GroundedExamples
public import LocalStar.WiredResistanceIdentities

@[expose] public section

/-!
# Task 04 — exact-rational regression controls for the grounded responses (Lean-checked)

Instances at `b = 2` and `b = 4` of the generic Task 04 theorems: singleton root
(grounded limit `b − 1`, free response `0`), the first deep level `n = N + 1`, two different
admissible cutoffs, the two-terminal set `{root, c :: root}` (`[[13/4, −1], [−1, 4]]` at
`b = 4`, `[[3/2, −1], [−1, 2]]` at `b = 2`), its Schur elimination to the singleton value,
symmetry, positive pivots and positive definiteness.  Every statement is a kernel-checked
theorem obtained from the generic results; none is used as a hypothesis elsewhere.
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLT PathLE succ)

namespace LocalStar.GroundedResponseIdentities

open LocalStar.Ground LocalStar.Shunt LocalStar.FTree
open LocalStar.Wired (wiredR Ginf binv)
open LocalStar.WiredResistanceIdentities (h02 h12 h04 h14 test_b4_Ginf test_b4_n2)

/-- A witnessed child of the `4`-ary tree and of the `2`-ary tree. -/
def c4 : Child four := Child.first h04
def c2 : Child TreeN.two := Child.first h02

theorem Ginf_two : Ginf TreeN.two = 𝟙 := by
  show 𝟙 + natCast TreeN.one + -𝟙 = 𝟙
  rw [add_comm, ← add_assoc, neg_add_cancel, zero_add, natCast_one]

/-! ## Singleton root: grounded limit versus free response -/

/-- `b = 4`: the derived grounded singleton-root limit is `3`. -/
theorem test4_root_limit : Klim (rootTerm four) [] [] = natCast three :=
  (Klim_root h14).trans test_b4_Ginf

/-- `b = 2`: the derived grounded singleton-root limit is `1`. -/
theorem test2_root_limit : Klim (rootTerm TreeN.two) [] [] = 𝟙 :=
  (Klim_root h12).trans Ginf_two

/-- The free singleton response is zero at every depth (`b = 4`), unlike the grounded `3`. -/
theorem test4_free_vs_grounded :
    (∀ n : TreeN, Kfree n (rootTerm four) [] [] = 𝟘) ∧ Klim (rootTerm four) [] [] ≠ 𝟘 := by
  refine ⟨fun n => free_root_zero n [] [], fun e => ?_⟩
  rw [test4_root_limit] at e
  exact natCast_ne_zero_of_pos (TreeN.zero_lt_succ TreeN.two) e

theorem test2_free_vs_grounded :
    (∀ n : TreeN, Kfree n (rootTerm TreeN.two) [] [] = 𝟘) ∧ Klim (rootTerm TreeN.two) [] [] = 𝟙 :=
  ⟨fun n => free_root_zero n [] [], test2_root_limit⟩

/-! ## Finite depths, `n = N + 1` index regression -/

/-- Depth `1`, `B = {root}`, cutoff `N = 0`: `K(1,{root}) = 1/R_1 = b = 4`. -/
theorem test4_root_n1 : Kgr (succ TreeN.zero) (rootTerm four) [] [] = natCast four := by
  rw [tail_shunt_measured h04 (TreeN.zero_lt_succ _), inv_wiredR_one h04]

/-- Depth `2`, `B = {root}`: `K(2,{root}) = 1/R_2 = 16/5`. -/
theorem test4_root_n2 : Kgr TreeN.two (rootTerm four) [] [] * natCast WiredResistanceIdentities.five = natCast WiredResistanceIdentities.sixteen := by
  rw [tail_shunt_measured h04 (TreeN.zero_lt_succ _)]
  have h5 : (natCast WiredResistanceIdentities.five : QStar) ≠ 𝟘 := natCast_succ_ne_zero four
  have hR : wiredR four TreeN.two ≠ 𝟘 := fun e => by
    have h := test_b4_n2
    rw [e, zero_mul] at h
    exact h5 h.symm
  show inv (wiredR four TreeN.two) * natCast WiredResistanceIdentities.five = natCast WiredResistanceIdentities.sixteen
  rw [← test_b4_n2, inv_mul_mul_self hR]

/-- Two-terminal set, `n = N + 1 = 3`: the actual grounded network equals the core with shunt
`1/R_1 = b`. -/
theorem test4_two_n_succ (x y : Word (Child four)) (hx : InL x (twoTerm c4).list)
    (hy : InL y (twoTerm c4).list) :
    Kgr three (twoTerm c4) x y = Kcore TreeN.two (natCast four) (twoTerm c4) x y :=
  Kgr_succ h04 (twoTerm_admissible c4) hx hy

/-! ## Two different admissible cutoffs -/

theorem adm3 (c : Child four) : Admissible (twoTerm c) three :=
  admissible_mono (twoTerm_admissible c) (TreeN.le_of_lt (TreeN.lt_succ_self _))

/-- Cutoffs `N = 2` and `M = 3` give identical entries on identical global addresses. -/
theorem test4_two_cutoffs (x y : Word (Child four)) :
    KcoreInf TreeN.two (twoTerm c4) x y = KcoreInf three (twoTerm c4) x y :=
  KcoreInf_indep h14 (twoTerm_admissible c4) (adm3 c4) x y

/-! ## The two-terminal set `{root, c :: root}` -/

/-- **`b = 4`**: `Klim = [[13/4, −1], [−1, 4]]` (ordered root, child). -/
theorem test4_two_values :
    Klim (twoTerm c4) [] [] * natCast four = natCast (three * four) + 𝟙 ∧
      Klim (twoTerm c4) [c4] [] = -𝟙 ∧ Klim (twoTerm c4) [] [c4] = -𝟙 ∧
      Klim (twoTerm c4) [c4] [c4] = natCast four := by
  obtain ⟨h1, h2, h3, h4⟩ := Klim_two h14 c4
  refine ⟨?_, h2, h3, h4⟩
  rw [h1, right_distrib, test_b4_Ginf, Wired.binv_mul_natCast h04, natCast_mul]

/-- The same `13/4` entry computed at the second cutoff `M = 3`. -/
theorem test4_two_value_cutoff3 :
    KcoreInf three (twoTerm c4) [] [] * natCast four = natCast (three * four) + 𝟙 := by
  rw [← Klim_eq h14 (adm3 c4)]
  exact test4_two_values.1

/-- **`b = 4`**: eliminating the child gives the singleton-root value `3`. -/
theorem test4_two_schur : schurSeq (Klim (twoTerm c4)) [[c4]] [] [] = natCast three :=
  (Klim_two_schur h14 c4).trans test_b4_Ginf

/-- **`b = 2`**: `Klim = [[3/2, −1], [−1, 2]]`. -/
theorem test2_two_values :
    Klim (twoTerm c2) [] [] * natCast TreeN.two = natCast three ∧
      Klim (twoTerm c2) [c2] [] = -𝟙 ∧ Klim (twoTerm c2) [c2] [c2] = natCast TreeN.two := by
  obtain ⟨h1, h2, _, h4⟩ := Klim_two h12 c2
  refine ⟨?_, h2, h4⟩
  rw [h1, right_distrib, Ginf_two, one_mul, Wired.binv_mul_natCast h02]
  show _ = 𝟙 + natCast TreeN.two
  rw [add_comm]

theorem test2_two_schur : schurSeq (Klim (twoTerm c2)) [[c2]] [] [] = 𝟙 :=
  (Klim_two_schur h12 c2).trans Ginf_two

/-! ## Symmetry, positive pivots, positive definiteness -/

theorem test4_two_symm : Klim (twoTerm c4) [] [c4] = Klim (twoTerm c4) [c4] [] :=
  Klim_symm h14 (twoTerm c4) [] [c4]

theorem test4_finite_symm (x y : Word (Child four)) :
    Kgr three (twoTerm c4) x y = Kgr three (twoTerm c4) y x :=
  Kgr_symm three (twoTerm c4) (adm3 c4) x y

/-- Positive pivot after eliminating the child terminal (`b = 4`). -/
theorem test4_two_pivot : 𝟘 < schurSeq (Klim (twoTerm c4)) [[c4]] [] [] :=
  Klim_schur_pivot_pos h14 (p := [[c4]]) ⟨fun h => h, trivial⟩ (rootTerm_split c4)
    (fun z hz hr => by
      cases hz with
      | inl e =>
        rw [e] at hr
        cases hr with
        | inl e' => exact nomatch e'
        | inr h => exact h
      | inr h => exact h) (Or.inl rfl)

/-- Strict positive definiteness of the derived limit and of a finite grounded response. -/
theorem test4_pos_def {f : Word (Child four) → QStar} (hne : f [c4] ≠ 𝟘) :
    𝟘 < QB (twoTerm c4) (Klim (twoTerm c4)) f ∧ 𝟘 < QB (twoTerm c4) (Kgr three (twoTerm c4)) f :=
  ⟨Klim_pos_def h14 (twoTerm c4) (Or.inr (Or.inl rfl)) hne,
    Kgr_pos_def h04 three (twoTerm c4) (adm3 c4) (Or.inr (Or.inl rfl)) hne⟩

end LocalStar.GroundedResponseIdentities
end
