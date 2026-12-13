import ConsolidatedRun2.B03_CoxeterShell

open CSR CRing TField TOField FinSum

namespace LocalStar.Cliff

set_option maxHeartbeats 1000000 in
/-- Power addition for `u`. The associativity step needs more than the default heartbeats. -/
theorem r51_upow_add (n m : TreeN) :
    upow (n + m) = LS.mul (upow n) (upow m) := by
  induction m with
  | nil =>
      rw [show n + ([] : TreeN) = n from TreeN.add_zero n]
      change upow n = LS.mul (upow n) LS.one
      exact (cmul_one (d1 := dG1 𝟙 Quat.h2) (d2 := dG1 𝟙 Quat.h2) (d3 := dG3 Quat.h2) (d4 := dG4 𝟙 Quat.h2) (upow n)).symm
  | cons c m ih =>
      cases c
      change upow (n + TreeN.succ m) =
        LS.mul (upow n) (upow (TreeN.succ m))
      have hs : ∀ k : TreeN, upow (TreeN.succ k) = LS.mul (upow k) uS := fun _ => rfl
      rw [TreeN.add_succ, hs, hs, ih]
      exact cmul_assoc (K := QStar) (dG1 𝟙 Quat.h2) (dG1 𝟙 Quat.h2) (dG3 Quat.h2) (dG4 𝟙 Quat.h2) (upow n) (upow m) uS

set_option maxHeartbeats 1000000 in
/-- Power addition for `-u`. -/
theorem r51_nupow_add (n m : TreeN) :
    nupow (n + m) = LS.mul (nupow n) (nupow m) := by
  induction m with
  | nil =>
      rw [show n + ([] : TreeN) = n from TreeN.add_zero n]
      change nupow n = LS.mul (nupow n) LS.one
      exact (cmul_one (d1 := dG1 𝟙 Quat.h2) (d2 := dG1 𝟙 Quat.h2) (d3 := dG3 Quat.h2) (d4 := dG4 𝟙 Quat.h2) (nupow n)).symm
  | cons c m ih =>
      cases c
      change nupow (n + TreeN.succ m) =
        LS.mul (nupow n) (nupow (TreeN.succ m))
      have hs : ∀ k : TreeN, nupow (TreeN.succ k) = LS.mul (nupow k) (LS.neg uS) :=
        fun _ => rfl
      rw [TreeN.add_succ, hs, hs, ih]
      exact cmul_assoc (K := QStar) (dG1 𝟙 Quat.h2) (dG1 𝟙 Quat.h2) (dG3 Quat.h2) (dG4 𝟙 Quat.h2) (nupow n) (nupow m) (LS.neg uS)

theorem r51_distinct_lifts_same_shell_action (a : Child four → QStar) :
    LS.neg uS ≠ uS ∧
    LS.mul (LS.mul uS (phi a)) (uPow9 𝟘 𝟙 Quat.h2) = phi (coxF a) ∧
    LS.mul (LS.mul (LS.neg uS) (phi a)) (LS.neg (uPow9 𝟘 𝟙 Quat.h2)) =
      phi (coxF a) := by
  refine ⟨negu_ne_u, conj_phi a, ?_⟩
  rw [conj_neg]
  exact conj_phi a

theorem r51_lift_fifth_power_contrast (a : Child four → QStar) :
    upow n5 = LS.scal (-𝟙) ∧
    nupow n5 = LS.one ∧
    coxF (coxF (coxF (coxF (coxF a)))) = a := by
  exact ⟨upow_five, nupow_five, LocalStar.Run2B03.coxeterFifth a⟩

end LocalStar.Cliff

#print axioms LocalStar.Cliff.r51_upow_add
#print axioms LocalStar.Cliff.r51_nupow_add
#print axioms LocalStar.Cliff.r51_distinct_lifts_same_shell_action
#print axioms LocalStar.Cliff.r51_lift_fifth_power_contrast
