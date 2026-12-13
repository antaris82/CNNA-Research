import Rootless_Global.G336ExplicitEdgeExhaustion

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaEdgeExhaustion_finite_cover
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    ∃ N : TreeN, ∀ e, InL e F → InL e (omegaEdgeExhaustion N) := by
  induction F with
  | nil =>
      exact ⟨TreeN.zero, fun e h => h.elim⟩
  | cons d ds ih =>
      obtain ⟨n, hn⟩ := omegaEdgeExhaustion_covers d
      obtain ⟨m, hm⟩ := ih
      refine ⟨TreeN.maxN n m, ?_⟩
      intro e he
      cases he with
      | inl h =>
          subst e
          exact omegaEdgeExhaustion_nested n (TreeN.maxN n m)
            (TreeN.le_maxN_left n m) d hn
      | inr h =>
          exact omegaEdgeExhaustion_nested m (TreeN.maxN n m)
            (TreeN.le_maxN_right n m) e (hm e h)

theorem omegaFiniteSupportedExhaustionTail_exists
    (f : OmegaOrientedEdge TreeN.zero → TreeR QStar)
    (F : List (OmegaOrientedEdge TreeN.zero))
    (hf : ∀ e, ¬ InL e F → f e = 𝟘) :
    Nonempty (OmegaNestedRealTailCertificate (omegaExhaustionEdgeData f)) := by
  obtain ⟨N, hN⟩ := omegaEdgeExhaustion_finite_cover F
  refine ⟨omegaStageSupportedTailCertificate
    (omegaExhaustionEdgeData f) N ?_⟩
  intro e he
  apply hf e
  intro hF
  exact he (hN e hF)

theorem omegaFiniteSupportedExhaustion_eq_finite
    (a : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (f : OmegaOrientedEdge TreeN.zero → TreeR QStar)
    (hf : ∀ e, ¬ InL e F → f e = 𝟘)
    (C : OmegaNestedRealTailCertificate (omegaExhaustionEdgeData f)) :
    omegaNestedRealIntegratedLimit a (omegaExhaustionEdgeData f) C =
        omegaFiniteRealEdgeIntegral a F f := by
  apply omegaPinnedReal_eq_of_edgeDrops
  intro e
  rw [omegaNestedRealIntegratedLimit_edge]
  cases omegaRealEdge_membership_decidable e F with
  | inl he =>
      exact (omegaFiniteRealEdgeIntegral_on a F hF f e he).symm
  | inr he =>
      rw [omegaFiniteRealEdgeIntegral_outside a F f e he]
      exact hf e he

theorem omegaFiniteSupportedExhaustion_energy_isLUB
    (a : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (f : OmegaOrientedEdge TreeN.zero → TreeR QStar)
    (hf : ∀ e, ¬ InL e F → f e = 𝟘)
    (C : OmegaNestedRealTailCertificate (omegaExhaustionEdgeData f)) :
    TreeR.IsLUB
      (OmegaRealSampleEnergySet
        (omegaNestedRealIntegratedLimit a (omegaExhaustionEdgeData f) C).potential)
      (SComplex.sumRL F (fun e => f e * f e)) := by
  rw [omegaFiniteSupportedExhaustion_eq_finite a F hF f hf C]
  rw [← omegaFiniteRealEdgeIntegral_energy_exact a F hF f]
  exact omegaFiniteRealEdgeIntegral_energy_isLUB a F hF f

theorem omegaFiniteSupportedExhaustion_has_matching_integral
    (a : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (f : OmegaOrientedEdge TreeN.zero → TreeR QStar)
    (hf : ∀ e, ¬ InL e F → f e = 𝟘) :
    ∃ C : OmegaNestedRealTailCertificate (omegaExhaustionEdgeData f),
      omegaNestedRealIntegratedLimit a (omegaExhaustionEdgeData f) C =
        omegaFiniteRealEdgeIntegral a F f := by
  obtain ⟨C⟩ := omegaFiniteSupportedExhaustionTail_exists f F hf
  exact ⟨C, omegaFiniteSupportedExhaustion_eq_finite a F hF f hf C⟩

end Rootless
end LocalStar
