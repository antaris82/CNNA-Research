import Phase3_0208.ConstructiveWindow
import Rootless_Global.G759TailCounterprecision
-- CL-42 (claim c25a192a6c0d48d09c6e2893fd9fb762): accepted candidate ExhaustionMetastability.lean, body verbatim (intra-candidate import renamed to the integrated module name).

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless

abbrev cl42Exhaustion (U : OmegaNode TreeN.zero → TreeR QStar) (n : TreeN) : CL42Real :=
  omegaRealEnergyOn U (omegaEdgeExhaustion n)

theorem cl42_bounded_energy_no_counterprecision
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (hU : OmegaRealBoundedEnergy U) : ¬ r34EnergyCounterprecision U := by
  obtain ⟨M,hM⟩ := hU
  exact cl42_bounded_no_certificate (cl42Exhaustion U) M
    (fun n => hM _ (omegaEdgeExhaustion_nodup n))

def cl42StableWindow (U : OmegaNode TreeN.zero → TreeR QStar)
    (k a b : TreeN) : Prop :=
  ∀ u v : TreeN, TreeN.PathLE a u → TreeN.PathLE u b →
    TreeN.PathLE a v → TreeN.PathLE v b →
    cl42Exhaustion U v < cl42Exhaustion U u + cl42Precision k

theorem cl42_energy_window_with_budget
    (U : OmegaNode TreeN.zero → TreeR QStar) (H : TreeN → TreeN) (s k J : TreeN)
    (M : CL42Real) (hb : ∀ n, cl42Exhaustion U n ≤ M)
    (hJ : M < cl42Ledger (cl42Exhaustion U s) (eps (TreeN.succ k)) J) :
    ∃ j, TreeN.PathLT j J ∧
      TreeN.PathLE (H (cl42Window H s j)) (cl42Window H s (TreeN.succ j)) ∧
      cl42StableWindow U k (cl42Window H s j) (cl42Window H s (TreeN.succ j)) := by
  obtain ⟨j,hj,h⟩ := cl42_finite_pairwise_window (cl42Exhaustion U) H s k J M hb
    (omegaRealExhaustion_energy_mono U) hJ
  exact ⟨j,hj,(cl42_window_covers_horizon H s j).2,fun u v hu _ _ hv => h u v hu hv⟩

theorem cl42_energy_window_integer_budget
    (U : OmegaNode TreeN.zero → TreeR QStar) (H : TreeN → TreeN) (s k b : TreeN)
    (hb : ∀ n, cl42Exhaustion U n ≤ cl42Exhaustion U s + TreeR.natR b) :
    ∃ j, TreeN.PathLT j (cl42IntegerBudget k b) ∧
      TreeN.PathLE (H (cl42Window H s j)) (cl42Window H s (TreeN.succ j)) ∧
      cl42StableWindow U k (cl42Window H s j) (cl42Window H s (TreeN.succ j)) :=
  cl42_energy_window_with_budget U H s k _ _ hb
    (cl42_integer_budget_sufficient _ _ k b (TreeR.le_refl _))

theorem cl42_bounded_energy_has_window
    (U : OmegaNode TreeN.zero → TreeR QStar) (H : TreeN → TreeN) (s k : TreeN)
    (hU : OmegaRealBoundedEnergy U) :
    ∃ b j : TreeN, TreeN.PathLT j (cl42IntegerBudget k b) ∧
      TreeN.PathLE (H (cl42Window H s j)) (cl42Window H s (TreeN.succ j)) ∧
      cl42StableWindow U k (cl42Window H s j) (cl42Window H s (TreeN.succ j)) := by
  obtain ⟨M,hM⟩ := hU
  obtain ⟨b,hb⟩ := TreeR.archimedean (M + -cl42Exhaustion U s)
  have he := TreeR.add_lt_add_right (cl42Exhaustion U s) hb
  rw [add_assoc,neg_add_cancel,add_zero,add_comm (TreeR.natR b) (cl42Exhaustion U s)] at he
  have hh : ∀ n, cl42Exhaustion U n ≤ cl42Exhaustion U s + TreeR.natR b :=
    fun n => TreeR.le_trans (hM _ (omegaEdgeExhaustion_nodup n)) (TreeR.le_of_lt he)
  obtain ⟨j,hj⟩ := cl42_energy_window_integer_budget U H s k b hh
  exact ⟨b,j,hj⟩

end LocalStar.Rootless
