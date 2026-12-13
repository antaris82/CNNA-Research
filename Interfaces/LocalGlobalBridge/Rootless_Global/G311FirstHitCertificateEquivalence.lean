import Rootless_Global.G305UniversalCutObstruction

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaFiniteGradient_hasCertifiedCut
    (U : OmegaNode TreeN.zero → QStar)
    (h : omegaFiniteGradient TreeN.zero U) : Nonempty (OmegaCertifiedCut U) := by
  obtain ⟨F, hF⟩ := h
  let A := FTree.dedupL F
  have hA : NodupL A := FTree.nodup_dedupL F
  have hdrop : ∀ e, ¬ InL e A → omegaEdgeDrop TreeN.zero U e = 𝟘 := by
    intro e he
    apply hF e
    intro hf
    exact he ((FTree.mem_dedupL F e).mpr hf)
  refine ⟨{ cuts := fun _ => A
            nodup := fun _ => hA
            nested := ?_
            modulus := fun _ => TreeN.zero
            tail := ?_ }⟩
  · intro n m hnm e he
    exact he
  · intro k G hG
    have hz : sumL G (omegaPrimitiveExteriorCost U A) = 𝟘 := by
      apply sumL_eq_zero
      intro e he
      unfold omegaPrimitiveExteriorCost
      cases hm : memB e A with
      | true => simp only [ite_true]
      | false =>
        have hn : ¬ InL e A := (memB_false_iff e A).mp hm
        simp only [Bool.false_eq_true, ite_false]
        unfold omegaEdgeCost
        rw [hdrop e hn, zero_mul]
    rw [hz]
    exact eps_nonneg (K := QStar) k

theorem omegaFirstHit_finiteGradient_of_decision
    (p : TreeN → Bool)
    (h : (∃ n, p n = true) ∨ (∀ n, p n = false)) :
    omegaFiniteGradient TreeN.zero (omegaFirstHitData p) := by
  cases h with
  | inl h =>
    obtain ⟨n, hn⟩ := h
    rw [omegaFirstHitData_eq_cut p n hn]
    refine ⟨[(OmegaNode.spine (TreeZ.ofN (TreeQ.findFirst p n)), TreeN.zero)], ?_⟩
    intro e he
    unfold omegaSpineUnitCut
    apply omegaPrimitiveCutPotential_noExterior
    intro ee
    apply he
    exact Or.inl ee
  | inr h =>
    have hz : omegaFirstHitData p = (fun _ => 𝟘) := by
      funext x
      exact omegaFirstHitData_of_silent p x (h _)
    rw [hz]
    exact omegaFiniteGradient_const TreeN.zero 𝟘

theorem omegaFirstHit_certificate_iff_decision
    (p : TreeN → Bool) :
    Nonempty (OmegaCertifiedCut (omegaFirstHitData p)) ↔
      ((∃ n, p n = true) ∨ (∀ n, p n = false)) := by
  constructor
  · intro h
    obtain ⟨C⟩ := h
    exact omegaFirstHit_cutCertificate_decides p C
  · intro h
    exact omegaFiniteGradient_hasCertifiedCut (omegaFirstHitData p)
      (omegaFirstHit_finiteGradient_of_decision p h)

theorem omegaFirstHit_finiteGradient_iff_decision
    (p : TreeN → Bool) :
    omegaFiniteGradient TreeN.zero (omegaFirstHitData p) ↔
      ((∃ n, p n = true) ∨ (∀ n, p n = false)) := by
  constructor
  · intro h
    exact (omegaFirstHit_certificate_iff_decision p).mp
      (omegaFiniteGradient_hasCertifiedCut (omegaFirstHitData p) h)
  · exact omegaFirstHit_finiteGradient_of_decision p

theorem omegaFirstHit_allCertificates_iff_LPO :
    (∀ p : TreeN → Bool, Nonempty (OmegaCertifiedCut (omegaFirstHitData p))) ↔ TreeR.LPO := by
  constructor
  · intro h p
    exact (omegaFirstHit_certificate_iff_decision p).mp (h p)
  · intro h p
    exact (omegaFirstHit_certificate_iff_decision p).mpr (h p)

end Rootless
end LocalStar
