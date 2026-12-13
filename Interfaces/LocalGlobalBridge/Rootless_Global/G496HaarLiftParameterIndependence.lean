import Rootless_Global.G495HaarGlobalDirichlet

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaHaarRealLift_constructionParameters_independent (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z t : TreeZ) (label other : TreeN) (hl : label ≠ TreeN.zero) (ht : other ≠ TreeN.zero)
    (x : Comp (omegaHaarFormNorm _ hq hp)) :
    omegaHaarRealLift b root hq hp z label hl x = omegaHaarRealLift b root hq hp t other ht x := by
  exact omegaHaarRealLift_globalSameTrace_unique b root hq hp hpos t other ht x _
    (omegaHaarRealLift_trace_projected b root hq hp hpos z label hl x)
    (fun F hF => (omegaHaarRealLift_energy_exact b root hq hp z label hl x).1 _ ⟨F,hF,rfl⟩)

theorem omegaHaarRealLift_globalMinimum_withoutAuxiliaryParameters (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (x : Comp (omegaHaarFormNorm _ hq hp)) (W : OmegaNode TreeN.zero → TreeR QStar)
    (hW : OmegaRealCylinderTraceOf hq root W (omegaHaarFormEmbed hq hp (omegaHaarFormBalanceProjection hq hp x)))
    (M : TreeR QStar) (hM : ∀ F, NodupL F → omegaRealEnergyOn W F ≤ M) :
    omegaHaarFormEnergyValue hq hp (omegaHaarFormBalanceProjection hq hp x) ≤ M :=
  omegaHaarRealLift_globalSameTrace_minimum b root hq hp hpos TreeZ.zeroZ (TreeN.succ TreeN.zero)
    (TreeN.succ_ne_zero TreeN.zero) x W hW M hM

theorem omegaHaarRealLift_eq_iff_sameProjection (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z t : TreeZ) (label other : TreeN) (hl : label ≠ TreeN.zero) (ht : other ≠ TreeN.zero)
    (x y : Comp (omegaHaarFormNorm _ hq hp)) :
    omegaHaarRealLift b root hq hp z label hl x = omegaHaarRealLift b root hq hp t other ht y ↔
      omegaHaarFormBalanceProjection hq hp x = omegaHaarFormBalanceProjection hq hp y := by
  have hx := omegaHaarRealLift_trace_projected b root hq hp hpos z label hl x
  have hy := omegaHaarRealLift_trace_projected b root hq hp hpos t other ht y
  constructor
  · intro he
    rw [he] at hx
    apply omegaHaarFormEmbed_injective hq hp
    exact omegaRealCylinderTrace_unique hq root _ _ _ hx hy
  · intro he
    apply omegaHaarRealLift_globalSameTrace_unique b root hq hp hpos t other ht y _
    · rw [← he]
      exact hx
    · intro F hF
      rw [← he]
      exact (omegaHaarRealLift_energy_exact b root hq hp z label hl x).1 _ ⟨F,hF,rfl⟩

theorem omegaHaarRealTrace_formDomain_hasUniqueMinimum (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (f : OmegaHaarCompletion _ hq) (hf : OmegaHaarTrackedFormDomain hq hp f) :
    ∃ U : OmegaNode TreeN.zero → TreeR QStar, ∃ E : TreeR QStar,
      OmegaRealCylinderTraceOf hq root U f ∧ TreeR.IsLUB (OmegaRealSampleEnergySet U) E ∧
      (∀ W : OmegaNode TreeN.zero → TreeR QStar, OmegaRealCylinderTraceOf hq root W f →
        ∀ M : TreeR QStar, (∀ F, NodupL F → omegaRealEnergyOn W F ≤ M) →
          E ≤ M) ∧
      (∀ W : OmegaNode TreeN.zero → TreeR QStar, OmegaRealCylinderTraceOf hq root W f →
        (∀ F, NodupL F → omegaRealEnergyOn W F ≤ E) → W = U) := by
  obtain ⟨X,hX,hB⟩ := hf
  let x := cls X
  let z := TreeZ.zeroZ
  let label := TreeN.succ TreeN.zero
  let hl : label ≠ TreeN.zero := TreeN.succ_ne_zero TreeN.zero
  have hx : omegaHaarFormEmbed hq hp x = f := hX
  have hb : OmegaHaarTrackedBoundary _ hq (omegaHaarFormEmbed hq hp x) := by
    rw [hx]
    exact omegaHaarTrackedFormDomain_boundary hq hp f ⟨X,hX,hB⟩
  have he : omegaHaarFormBalanceProjection hq hp x = x := by
    apply omegaHaarFormEmbed_injective hq hp
    exact (omegaHaarFormBalanceProjection_embed hq hp x).trans (omegaHaarBalanceProjection_fixed hq _ hb)
  let U := omegaHaarRealLift b root hq hp z label hl x
  let E := omegaHaarFormEnergyValue hq hp x
  have htrace := omegaHaarRealLift_trace_balanced b root hq hp hpos z label hl x hb
  rw [hx] at htrace
  refine ⟨U,E,htrace,omegaHaarRealLift_energy_exact_balanced b root hq hp z label hl x hb,?_,?_⟩
  · intro W hW M hM
    have ht : OmegaRealCylinderTraceOf hq root W (omegaHaarFormEmbed hq hp (omegaHaarFormBalanceProjection hq hp x)) := by
      rw [he,hx]
      exact hW
    have h := omegaHaarRealLift_globalSameTrace_minimum b root hq hp hpos z label hl x W ht M hM
    rw [he] at h
    exact h
  · intro W hW hM
    apply omegaHaarRealLift_globalSameTrace_unique b root hq hp hpos z label hl x W
    · rw [he,hx]
      exact hW
    · rw [he]
      exact hM

end Rootless
end LocalStar
