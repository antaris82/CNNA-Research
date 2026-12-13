import Phase3_0013.AdjacentPairing
import Phase3_0009.PairMasks
import Phase3_0007.PairedSeries

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless

def p3nFlipIndex (i : TreeN) : TreeN :=
  p3iAddressIndex ((p3gPairAddress i).1, !(p3gPairAddress i).2)

theorem p3n_flip_even (n : TreeN) : p3nFlipIndex (p3gTwice n) = TreeN.succ (p3gTwice n) := by
  unfold p3nFlipIndex; rw [p3g_address_even]; rfl

theorem p3n_flip_odd (n : TreeN) : p3nFlipIndex (TreeN.succ (p3gTwice n)) = p3gTwice n := by
  unfold p3nFlipIndex; rw [p3g_address_odd]; rfl

theorem p3n_adjacent_matching_exists : p3mAdjacentMatching p3nFlipIndex := by
  constructor
  · intro i
    rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
    · rw [p3n_flip_even,p3n_flip_odd]
    · rw [p3n_flip_odd,p3n_flip_even]
  · intro i
    rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
    · exact Or.inl (p3n_flip_even n)
    · exact Or.inr (by rw [p3n_flip_odd])

theorem p3n_adjacent_matching_exact : ∃ f : TreeN → TreeN, p3mAdjacentMatching f ∧ ∀ g, p3mAdjacentMatching g → g = f :=
  ⟨p3nFlipIndex,p3n_adjacent_matching_exists,fun g hg => p3m_adjacent_matching_unique g p3nFlipIndex hg p3n_adjacent_matching_exists⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3nFlipIndex
#print axioms LocalStar.Rootless.p3n_flip_even
#print axioms LocalStar.Rootless.p3n_flip_odd
#print axioms LocalStar.Rootless.p3n_adjacent_matching_exists
#print axioms LocalStar.Rootless.p3n_adjacent_matching_exact
