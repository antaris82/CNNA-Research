import Rootless_Global.G285TrackedPairFiniteEnergy

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def OmegaTrackedPairAsymptoticEnergyUpper
    (T S : OmegaTrackedRationalEnergyData) (B : TreeR QStar) : Prop :=
  ∀ k : TreeN, ∃ N : TreeN, ∀ n : TreeN, TreeN.PathLE N n →
    ∀ F : List (OmegaOrientedEdge TreeN.zero), NodupL F →
      TreeR.ofQ (omegaEnergyOn TreeN.zero
        (fun v => T.potential n v + -S.potential n v) F) ≤
          B + TreeR.ofQ (eps (K := QStar) k)

theorem omegaTrackedPair_asymptotic_upper_to_limit
    (T S : OmegaTrackedRationalEnergyData) (a : OmegaNode TreeN.zero)
    (B : TreeR QStar) (hB : OmegaTrackedPairAsymptoticEnergyUpper T S B)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaRealEnergyOn
      (fun v => (omegaTrackedRationalLimit T a).potential v +
        -(omegaTrackedRationalLimit S a).potential v) F ≤ B := by
  apply TreeR.le_of_forall_le_add_eps
  intro k
  obtain ⟨N, hN⟩ := hB k
  apply omegaConverges_le_of_eventual_bound
    (fun n => TreeR.ofQ (omegaEnergyOn TreeN.zero
      (fun v => T.potential n v + -S.potential n v) F))
    (omegaRealEnergyOn
      (fun v => (omegaTrackedRationalLimit T a).potential v +
        -(omegaTrackedRationalLimit S a).potential v) F)
    (B + TreeR.ofQ (eps (K := QStar) k))
    (omegaTrackedPair_rationalEnergyOn_converges T S a F) N
  intro n hn
  exact hN n hn F hF

theorem omegaTrackedPair_uniform_upper_to_limit
    (T S : OmegaTrackedRationalEnergyData) (a : OmegaNode TreeN.zero)
    (B : QStar)
    (hB : ∀ n, omegaEnergyBound TreeN.zero
      (fun v => T.potential n v + -S.potential n v) B)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaRealEnergyOn
      (fun v => (omegaTrackedRationalLimit T a).potential v +
        -(omegaTrackedRationalLimit S a).potential v) F ≤ TreeR.ofQ B := by
  apply omegaConverges_le_of_eventual_bound
    (fun n => TreeR.ofQ (omegaEnergyOn TreeN.zero
      (fun v => T.potential n v + -S.potential n v) F))
    (omegaRealEnergyOn
      (fun v => (omegaTrackedRationalLimit T a).potential v +
        -(omegaTrackedRationalLimit S a).potential v) F)
    (TreeR.ofQ B) (omegaTrackedPair_rationalEnergyOn_converges T S a F) TreeN.zero
  intro n _
  exact TreeR.ofQ_le_ofQ (hB n F hF)

end Rootless
end LocalStar
