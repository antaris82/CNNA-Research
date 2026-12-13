import ConsolidatedR53.FiveEdgeOperatorLaws

open CSR CRing TField TOField TreeR ListOps FinSum

namespace LocalStar.Rootless.R53

private def r54FirstBasis : FiveReal :=
  ((𝟙 : TreeR QStar), (𝟘 : TreeR QStar), (𝟘 : TreeR QStar),
    (𝟘 : TreeR QStar), (𝟘 : TreeR QStar))

theorem r54_ambient_nontrivial (p : OmegaNode TreeN.zero) (M : FiveEdgeMark) :
    ∃ U : OmegaHaarNamedEnergyCompletion p,
      ambientSignedCycle p M U ≠ U := by
  refine ⟨writeFive p M r54FirstBasis, ?_⟩
  intro heq
  have h := congrArg (readFive p M) heq
  rw [readFive_ambient p M, readFive_writeFive p M] at h
  have hfirst := congrArg (fun z : FiveReal => z.1) h
  change -(𝟘 : TreeR QStar) = 𝟙 at hfirst
  rw [neg_zero] at hfirst
  exact TreeR.zero_ne_one hfirst

theorem r54_ambient_fifth_and_nontrivial (p : OmegaNode TreeN.zero)
    (M : FiveEdgeMark) :
    (∀ U : OmegaHaarNamedEnergyCompletion p,
      ambientSignedCycle p M (ambientSignedCycle p M
        (ambientSignedCycle p M (ambientSignedCycle p M
          (ambientSignedCycle p M U)))) = U) ∧
    (∃ U : OmegaHaarNamedEnergyCompletion p,
      ambientSignedCycle p M U ≠ U) := by
  exact ⟨ambientSignedCycle_fifth p M, r54_ambient_nontrivial p M⟩

end LocalStar.Rootless.R53

#print axioms LocalStar.Rootless.R53.r54_ambient_nontrivial
#print axioms LocalStar.Rootless.R53.r54_ambient_fifth_and_nontrivial
