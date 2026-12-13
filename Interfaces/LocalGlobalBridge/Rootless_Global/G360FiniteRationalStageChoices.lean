import Rootless_Global.G349RationalStrongLiftCriterion

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def OmegaRationalStageApproximation (a : OmegaNode TreeN.zero)
    (D : OmegaNestedRealEdgeData) (n : TreeN)
    (U : OmegaNode TreeN.zero → QStar) : Prop :=
  ∃ hU : omegaBoundedEnergy TreeN.zero U,
    ∀ F : List (OmegaOrientedEdge TreeN.zero), NodupL F →
      omegaRealEnergyOn (fun v => (omegaNestedRealEdgeStage a D n).potential v +
        -(omegaPinnedRationalPotential a U hU).potential v) F ≤
          TreeR.ofQ (eps (K := QStar) n)

theorem omegaNestedRealStage_rationalApprox_exists (a : OmegaNode TreeN.zero)
    (D : OmegaNestedRealEdgeData) (n : TreeN) :
    ∃ U : OmegaNode TreeN.zero → QStar, OmegaRationalStageApproximation a D n U := by
  obtain ⟨x, hx⟩ := omegaNestedRealEdgeStage_tracked a D n
  induction x using Quot.inductionOn with
  | _ T =>
    change omegaTrackedRationalLimit T a = omegaNestedRealEdgeStage a D n at hx
    refine ⟨T.potential (T.modulus n), T.bounded (T.modulus n), ?_⟩
    intro F hF
    have h := omegaTrackedRationalLimit_strongEnergy T a n (T.modulus n)
      (TreeN.le_refl _) F hF
    change omegaRealEnergyOn (fun v => (omegaTrackedRationalLimit T a).potential v +
      -(omegaPinnedRationalPotential a (T.potential (T.modulus n))
        (T.bounded (T.modulus n))).potential v) F ≤ TreeR.ofQ (eps (K := QStar) n) at h
    rw [hx] at h
    exact h

theorem omegaNestedRealStage_finite_rationalChoices (a : OmegaNode TreeN.zero)
    (D : OmegaNestedRealEdgeData) (ns : List TreeN) :
    ∃ U : TreeN → OmegaNode TreeN.zero → QStar,
      ∀ n, InL n ns → OmegaRationalStageApproximation a D n (U n) := by
  induction ns with
  | nil =>
    refine ⟨fun _ _ => 𝟘, ?_⟩
    intro n hn
    exact False.elim hn
  | cons k ks ih =>
    obtain ⟨U, hU⟩ := ih
    obtain ⟨W, hW⟩ := omegaNestedRealStage_rationalApprox_exists a D k
    refine ⟨fun n => if n = k then W else U n, ?_⟩
    intro n hn
    by_cases hnk : n = k
    · subst n
      simp only
      exact hW
    · have hmem : InL n ks := hn.resolve_left hnk
      change OmegaRationalStageApproximation a D n (if n = k then W else U n)
      rw [ite_eq_right hnk]
      exact hU n hmem

end Rootless
end LocalStar
