import LocalStar.HistoryDuality

set_option maxHeartbeats 10000000

open CSR CRing TField TOField FinSum

namespace LocalStar

/-- A historical commutator tied to an ordered pair cannot be invariant under
    exchange of its endpoints. This does not rule out a relabelled *family*. -/
theorem r223_histJ_not_swap_invariant {b : TreeN} {i j : Child b}
    (hij : i ≠ j) :
    ¬ (∀ l m : Child b,
      histJ i j (swapC i j l) (swapC i j m) = histJ i j l m) := by
  intro h
  apply histJ_ne hij
  funext l m
  have hc := histJ_conj hij (swapC i j l) (swapC i j m)
  rw [swapC_invol i j l, swapC_invol i j m] at hc
  exact hc.trans (h l m)

end LocalStar

