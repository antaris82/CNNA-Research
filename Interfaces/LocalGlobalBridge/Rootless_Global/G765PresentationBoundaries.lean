import Rootless_Global.G764FiniteArithFormula

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def r36DecidedSigmaOnePresentability : Prop :=
  ∀ P : TreeN → Prop, (∀ n, P n ∨ ¬ P n) →
    ∃ t : TreeN → TreeN → Bool,
      ∀ n, P n ↔ ∃ k, t n k = true

theorem r36DecidedSigmaOnePresentability_of_uniqueBinary
    (hu : r29UniqueBinaryChoice) : r36DecidedSigmaOnePresentability := by
  intro P hd
  obtain ⟨b, hb⟩ := hu P hd
  refine ⟨fun n _ => b n, fun n => ?_⟩
  constructor
  · intro hp
    exact ⟨TreeN.zero, (hb n).mpr hp⟩
  · intro ⟨k, hk⟩
    exact (hb n).mp hk

theorem r36UniqueBinary_of_sigmaOne_presentability
    (hs : r35SigmaOneComprehension)
    (hp : r36DecidedSigmaOnePresentability) : r29UniqueBinaryChoice := by
  intro P hd
  obtain ⟨t, ht⟩ := hp P hd
  obtain ⟨b, hb⟩ := hs t
  exact ⟨b, fun n => (hb n).trans (ht n).symm⟩

theorem r36UniqueBinary_iff_sigmaOnePresentability_of_sigmaOne
    (hs : r35SigmaOneComprehension) :
    r29UniqueBinaryChoice ↔ r36DecidedSigmaOnePresentability :=
  ⟨r36DecidedSigmaOnePresentability_of_uniqueBinary,
    r36UniqueBinary_of_sigmaOne_presentability hs⟩

def r36ComparisonSigmaOnePresentability (K : Type) [TOField K] : Prop :=
  ∀ (x : TreeN → TreeR K) (p : TreeN → K),
    ∃ t : TreeN → TreeN → Bool,
      ∀ n, (TreeR.ofQ (p n) < x n) ↔ ∃ k, t n k = true

theorem r36ComparisonSigmaOnePresentability_of_comparisonChoice
    {K : Type} [TOField K]
    (hc : r31ComparisonChoice K) : r36ComparisonSigmaOnePresentability K := by
  intro x p
  obtain ⟨b, hb⟩ := hc x p
  refine ⟨fun n _ => b n, fun n => ?_⟩
  constructor
  · intro hp
    exact ⟨TreeN.zero, (hb n).mpr hp⟩
  · intro ⟨k, hk⟩
    exact (hb n).mp hk

theorem r36ComparisonChoice_of_sigmaOne_presentability
    {K : Type} [TOField K]
    (hs : r35SigmaOneComprehension)
    (hp : r36ComparisonSigmaOnePresentability K) : r31ComparisonChoice K := by
  intro x p
  obtain ⟨t, ht⟩ := hp x p
  obtain ⟨b, hb⟩ := hs t
  exact ⟨b, fun n => (hb n).trans (ht n).symm⟩

theorem r36ComparisonChoice_iff_sigmaOnePresentability_of_sigmaOne
    {K : Type} [TOField K] (hs : r35SigmaOneComprehension) :
    r31ComparisonChoice K ↔ r36ComparisonSigmaOnePresentability K :=
  ⟨r36ComparisonSigmaOnePresentability_of_comparisonChoice,
    r36ComparisonChoice_of_sigmaOne_presentability hs⟩

end Rootless
end LocalStar
