import Rootless_Global.G97SplitBranchConductance
import Rootless_Global.G87AllBranchHullAccounting
import Rootless_Global.G73MinimalOrthogonality
import Rootless_Global.G74HullInsertion

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Finite minimizers on the junction-augmented branch hull are also
    minimizers on the exact original branch hull; the inserted junction
    produces no new primitive edge. -/
theorem omegaSplitBranch_finiteLeast_without_inserted_junction
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar) (t : QStar)
    (key : OmegaBranchKey)
    (U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse (w :: omegaBranchGroup w key vs)
      (omegaSplitAtData w g t) U E)
    (V : OmegaNode TreeN.zero → QStar)
    (hVw : V w = t)
    (hV : ∀ x, InL x (omegaBranchGroup w key vs) → V x = g x)
    (hnot : ¬ InL w vs) :
    omegaEnergyOn TreeN.zero U
      (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs)) ≤
    omegaEnergyOn TreeN.zero V
      (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs)) := by
  let group := omegaBranchGroup w key vs
  have hVdata : ∀ x, InL x (w :: group) →
      V x = omegaSplitAtData w g t x := by
    intro x hx
    cases hx with
    | inl he =>
        subst x
        exact hVw.trans (omegaSplitAtData_junction w g t).symm
    | inr hx =>
        have hxvs : InL x vs :=
          ((omegaBranchGroup_mem_iff w x key vs).mp hx).1
        have hxne : x ≠ w := by
          intro he
          apply hnot
          rw [← he]
          exact hxvs
        exact (hV x hx).trans
          (omegaSplitData_terminal w g t x hxne).2.2.symm
  have hleast := omegaFiniteFreeResponse_computedHull_finiteLeast
    w (w :: group) (omegaSplitAtData w g t) U E hU
  have hcmp := hleast.2 V hVdata
  have hiU := omegaComputedHull_insert_vertex_energy
    w group w (Or.inl rfl) U
  have hiV := omegaComputedHull_insert_vertex_energy
    w group w (Or.inl rfl) V
  rw [hiU, hiV] at hcmp
  exact hcmp

/-- The energy of a branch response is exactly the energy on the
    nonaugmented branch hull used by the all-branch glue. -/
theorem omegaSplitBranch_energy_without_inserted_junction
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar) (t : QStar)
    (key : OmegaBranchKey)
    (U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse (w :: omegaBranchGroup w key vs)
      (omegaSplitAtData w g t) U E) :
    omegaEnergyOn TreeN.zero U
      (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs)) = E := by
  let group := omegaBranchGroup w key vs
  have hsat := omegaFreeResponse_computedHull_saturates
    w (w :: group) (omegaSplitAtData w g t) U E hU
  have hiU := omegaComputedHull_insert_vertex_energy
    w group w (Or.inl rfl) U
  exact hiU.symm.trans hsat

/-- Fixed-junction gluing for an arbitrary finite family: the terminal
    trace, exact energy, and the comparison against every admissible
    competitor with the SAME junction value. No inductive hypothesis or
    profile positivity is hidden in this theorem. -/
theorem omegaSplit_allBranch_fixedJunction_variational
    (anchor w : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar) (t : QStar)
    (ha : InL anchor vs)
    (hw : OmegaComputedHullVertex anchor vs w)
    (hnot : ¬ InL w vs)
    (U : OmegaBranchKey → OmegaNode TreeN.zero → QStar)
    (E : OmegaBranchKey → QStar)
    (hU : ∀ key, InL key (omegaBranchKeys w vs) →
      OmegaFiniteFreeResponse (w :: omegaBranchGroup w key vs)
        (omegaSplitAtData w g t) (U key) (E key)) :
    (∀ x, InL x vs → omegaAllBranchCutGlue w vs U t x = g x) ∧
    (omegaEnergyOn TreeN.zero (omegaAllBranchCutGlue w vs U t)
      (omegaComputedTerminalHullEdges anchor vs) =
      sumL (omegaBranchKeys w vs) E) ∧
    (∀ V : OmegaNode TreeN.zero → QStar,
      (∀ x, InL x vs → V x = g x) → V w = t →
      omegaEnergyOn TreeN.zero (omegaAllBranchCutGlue w vs U t)
        (omegaComputedTerminalHullEdges anchor vs) ≤
      omegaEnergyOn TreeN.zero V
        (omegaComputedTerminalHullEdges anchor vs)) := by
  let keys := omegaBranchKeys w vs
  have hUw : ∀ key, InL key keys → U key w = t := by
    intro key hk
    exact ((hU key hk).1 w (Or.inl rfl)).trans
      (omegaSplitAtData_junction w g t)
  have htrace : ∀ x, InL x vs → omegaAllBranchCutGlue w vs U t x = g x := by
    intro x hx
    have hk : InL (omegaBranchKey w x) keys :=
      (omegaBranchKeys_mem_iff w vs (omegaBranchKey w x)).mpr
        ⟨x, hx, rfl⟩
    have hxg : InL x (omegaBranchGroup w (omegaBranchKey w x) vs) :=
      omegaBranchGroup_complete w x vs hx
    have hxne : x ≠ w := by
      intro he
      apply hnot
      rw [← he]
      exact hx
    calc
      omegaAllBranchCutGlue w vs U t x = U (omegaBranchKey w x) x :=
        omegaAllBranchCutGlue_all_traces w vs U t hUw x hx
      _ = omegaSplitAtData w g t x :=
        (hU (omegaBranchKey w x) hk).1 x (Or.inr hxg)
      _ = g x := (omegaSplitData_terminal w g t x hxne).2.2
  have henergy : omegaEnergyOn TreeN.zero
      (omegaAllBranchCutGlue w vs U t)
      (omegaComputedTerminalHullEdges anchor vs) = sumL keys E := by
    calc
      _ = sumL keys (fun key =>
          omegaEnergyOn TreeN.zero (U key)
            (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs))) :=
        omegaAllBranchCutGlue_energy_hull anchor vs ha w hw U t
      _ = sumL keys E := by
        apply sumL_congr
        intro key hk
        exact omegaSplitBranch_energy_without_inserted_junction
          w vs g t key (U key) (E key) (hU key hk)
  refine ⟨htrace, henergy, ?_⟩
  intro V hV hVw
  have hbranches : sumL keys E ≤
      sumL keys (fun key => omegaEnergyOn TreeN.zero V
        (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs))) := by
    apply sumL_le
    intro key hk
    have he := omegaSplitBranch_energy_without_inserted_junction
      w vs g t key (U key) (E key) (hU key hk)
    rw [← he]
    exact omegaSplitBranch_finiteLeast_without_inserted_junction
      w vs g t key (U key) (E key) (hU key hk) V hVw
      (fun x hx => hV x
        ((omegaBranchGroup_mem_iff w x key vs).mp hx).1) hnot
  have hsplit := omegaAllBranchCutGlue_energy_hull
    anchor vs ha w hw (fun _ => V) (V w)
  have hsame := omegaAllBranchCutGlue_energy_same_potential
    anchor vs ha w hw V (V w)
  have hcomp : sumL keys (fun key =>
      omegaEnergyOn TreeN.zero V
        (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs))) =
      omegaEnergyOn TreeN.zero V
        (omegaComputedTerminalHullEdges anchor vs) := hsplit.symm.trans hsame
  calc
    omegaEnergyOn TreeN.zero (omegaAllBranchCutGlue w vs U t)
      (omegaComputedTerminalHullEdges anchor vs) = sumL keys E := henergy
    _ ≤ sumL keys (fun key => omegaEnergyOn TreeN.zero V
          (omegaComputedTerminalHullEdges w (omegaBranchGroup w key vs))) := hbranches
    _ = omegaEnergyOn TreeN.zero V
          (omegaComputedTerminalHullEdges anchor vs) := hcomp

end Rootless
end LocalStar
