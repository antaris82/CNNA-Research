module

public import LocalStar.HistoryBoundary
public import LocalStar.HistoryComposition
public import LocalStar.HistoryDuality
public import LocalStar.HistoryOrders
public import LocalStar.Tests

@[expose] public section

/-!
# Task 11 — regression instances at `b = 1, 2, 4`

Kernel-checked specializations of the general Task 11 history theorems (root and nonroot centers,
two-child control, four-child orders, composition/interface/Schur histories, infinite exhaustive
histories, historical complex structures).  They supplement and do not replace the general
theorems.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar.Task11Tests

open LocalStar LocalStar.FTree LocalStar.Tests

theorem c4_ne' : c4a ≠ c4b := fun e => c4_ne e.symm

/-! ## Two-child control at `b = 2` (root and nonroot centers) and `b = 4` -/

example /- two_child_root_b2 -/ := two_child_sigma_opposite (b := TreeN.two) [] c2_ne
example /- two_child_nonroot_b2 -/ := two_child_sigma_opposite [c2a] c2_ne
example /- two_child_endpoint_b4 -/ := two_child_endpoint (b := four) [] c4a c4b
example /- two_child_not_exact_b4 -/ := two_child_not_exact (b := four) [c4a] c4_ne'
example /- two_child_perm_b4 -/ := two_child_perm (b := four) [] c4_ne'
example /- two_child_not_trans_b4 -/ := two_child_not_trans (b := four) [] c4_ne'

/-- The refutation of `End ⟹ Σ_C` at `b = 2`. -/
example /- endpoint_not_sigma_b2 -/ := endpoint_not_implies_sigma (b := TreeN.two) c2_ne []

/-! ## Four-child orders -/

example /- orders4_24 -/ : countL orders4 = n24 := orders4_count
example /- orders4_sigma -/ : ∀ R₁ R₂, InL R₁ orders4 → InL R₂ orders4 →
    ((∀ u w, (ordHist [] R₁).sigma u w = (ordHist [] R₂).sigma u w) ↔ R₁ = R₂) :=
  fun _ _ h₁ h₂ => orders4_sigma_iff [] h₁ h₂
example /- orders4_perm -/ : ∀ R₁ R₂, InL R₁ orders4 → InL R₂ orders4 →
    PermEq (ordHist [c4a] R₁) (ordHist [c4a] R₂) :=
  fun _ _ h₁ h₂ => orders4_perm [c4a] h₁ h₂

/-! ## P-family blindness at `b = 1` -/

example /- sigmaP_zero_b1 -/ : ∀ (x : Sel TreeN.one) (l : List (Sel TreeN.one)), Nested x l →
    ∀ u w, sigmaC respP x l u w = 𝟘 := fun _ _ h => sigmaP_zero h

/-! ## Composition, interface and Schur histories -/

example /- compose_nonzero_b1 -/ := compose_nonzero c1
example /- compose_nonzero_b4 -/ := compose_nonzero c4a
example /- interface_first_ne_b2 -/ := interface_first_ne c2a
example /- interface_sigma_ne_b1 -/ := interface_sigma_ne_one c1
example /- schedule_sigma_ne_b2 -/ :=
  schedule_sigma_ne (b := TreeN.two) (A := single c2a) ⟨c2a, single_self c2a⟩ ⟨c2b, single_ne c2_ne⟩

/-! ## Infinite exhaustive histories -/

example /- cofinal_b4 -/ := cofinalEq_all (levelHist four) (pertHist c4a)
example /- level_ne_shift_b1 -/ := level_ne_shift (b := TreeN.one) c1
example /- stabilized_history_dependent_b2 -/ := stabilized_observable_history_dependent c2_ne
example /- stabilized_history_dependent_b4 -/ := stabilized_observable_history_dependent c4_ne

/-! ## Historical complex structures -/

example /- histJ_ne_b2 -/ := histJ_ne c2_ne
example /- histJ_ne_b4 -/ := histJ_ne c4_ne'
example /- histJ_orient_b4 -/ := histJ_orient c4_ne'
example /- hist_ltA_nonzero_b4 -/ := hist_ltA_nonzero c4_ne'

end LocalStar.Task11Tests
end
