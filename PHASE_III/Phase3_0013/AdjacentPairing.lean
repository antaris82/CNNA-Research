import Phase3_0007.PairedSeries
import Phase3_0009.PairMasks
import TreeNumbers.PathOrder

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless

def p3mAdjacentMatching (f : TreeN → TreeN) : Prop :=
  (∀ i, f (f i) = i) ∧ (∀ i, f i = TreeN.succ i ∨ TreeN.succ (f i) = i)

theorem p3m_adjacent_matching_even (f : TreeN → TreeN) (h : p3mAdjacentMatching f) (n : TreeN) :
    f (p3gTwice n) = TreeN.succ (p3gTwice n) := by
  induction n with
  | nil =>
    change f TreeN.zero = TreeN.succ TreeN.zero
    rcases h.2 TreeN.zero with he | he
    · exact he
    · exact False.elim (TreeN.succ_ne_zero _ he)
  | cons u n ih =>
    cases u
    change f (TreeN.succ (TreeN.succ (p3gTwice n))) = TreeN.succ (TreeN.succ (TreeN.succ (p3gTwice n)))
    let i := p3gTwice n
    have hb : f (TreeN.succ i) = i := by
      change f (TreeN.succ (p3gTwice n)) = p3gTwice n
      rw [← ih,h.1]
    rcases h.2 (TreeN.succ (TreeN.succ i)) with he | he
    · exact he
    · have hback : f (TreeN.succ (TreeN.succ i)) = TreeN.succ i := TreeN.succ_injective he
      have hh := h.1 (TreeN.succ (TreeN.succ i))
      rw [hback,hb] at hh
      exact False.elim (TreeN.ne_of_lt (TreeN.lt_trans (TreeN.lt_succ_self i) (TreeN.lt_succ_self (TreeN.succ i))) hh)

theorem p3m_adjacent_matching_odd (f : TreeN → TreeN) (h : p3mAdjacentMatching f) (n : TreeN) :
    f (TreeN.succ (p3gTwice n)) = p3gTwice n := by
  rw [← p3m_adjacent_matching_even f h n,h.1]

theorem p3m_adjacent_matching_unique (f g : TreeN → TreeN) (hf : p3mAdjacentMatching f) (hg : p3mAdjacentMatching g) : f = g := by
  funext i
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · rw [p3m_adjacent_matching_even f hf,p3m_adjacent_matching_even g hg]
  · rw [p3m_adjacent_matching_odd f hf,p3m_adjacent_matching_odd g hg]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3mAdjacentMatching
#print axioms LocalStar.Rootless.p3m_adjacent_matching_even
#print axioms LocalStar.Rootless.p3m_adjacent_matching_odd
#print axioms LocalStar.Rootless.p3m_adjacent_matching_unique
