import Rootless_Global.G752DecidableWitnessSelection
import LocalStar.CompCompleteness

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

/-! A restriction of quotient-energy modulus selection to pointwise decidable
    comparison predicates. This does not derive LPO or UniqueBinaryChoice. -/

/-- For arbitrary quotient-energy Cauchy sequences, their supplied Prop-level
    Cauchy condition admits a joint modulus under the explicitly stated
    restricted choice principles, rather than general ChoiceNN. -/
theorem r37CompCauchy_modulus_of_lpo_uniqueBinary
    {b : TreeN} {Q : Energy.PosForm b}
    (hl : TreeR.LPO) (hu : r29UniqueBinaryChoice)
    (f : TreeN → Energy.Comp Q) (hc : Energy.CompCauchy Q f) :
    ∃ ν : TreeN → TreeN, Energy.CompCauchyMod Q f ν := by
  let P (k N t : TreeN) : Prop :=
    TreeN.PathLE N (Scalar.pairDec t).1 →
    TreeN.PathLE N (Scalar.pairDec t).2 →
    Energy.cdist2 (f (Scalar.pairDec t).1) (f (Scalar.pairDec t).2) ≤
      TreeR.ofQ (eps k * eps k)
  have hd (k N t : TreeN) : P k N t ∨ ¬ P k N t := by
    by_cases h1 : TreeN.PathLE N (Scalar.pairDec t).1
    · by_cases h2 : TreeN.PathLE N (Scalar.pairDec t).2
      · cases r31RealLe_decided_of_lpo hl
          (Energy.cdist2 (f (Scalar.pairDec t).1) (f (Scalar.pairDec t).2))
          (TreeR.ofQ (eps k * eps k)) with
        | inl h => exact Or.inl (fun _ _ => h)
        | inr h => exact Or.inr (fun hh => h (hh h1 h2))
      · exact Or.inl (fun _ h => False.elim (h2 h))
    · exact Or.inl (fun h _ => False.elim (h1 h))
  have he (k : TreeN) : ∃ N, ∀ t, P k N t := by
    obtain ⟨N, hN⟩ := hc k
    exact ⟨N, fun t => hN (Scalar.pairDec t).1 (Scalar.pairDec t).2⟩
  obtain ⟨ν, hν⟩ := r31Pi1CountableChoice hl hu P hd he
  refine ⟨ν, fun k i j hi hj => ?_⟩
  obtain ⟨t, ht⟩ := Scalar.pairDec_surj i j
  have h := hν k t
  change (TreeN.PathLE (ν k) (Scalar.pairDec t).1 →
    TreeN.PathLE (ν k) (Scalar.pairDec t).2 →
    Energy.cdist2 (f (Scalar.pairDec t).1) (f (Scalar.pairDec t).2) ≤
      TreeR.ofQ (eps k * eps k)) at h
  rw [ht] at h
  exact h hi hj

/-- Replaces ChoiceNN in the existing modulus-free energy-completeness
    transfer. Global CompComplete Q itself remains a premise. -/
theorem r37CompModFree_of_complete_lpo_uniqueBinary
    {b : TreeN} {Q : Energy.PosForm b}
    (hl : TreeR.LPO) (hu : r29UniqueBinaryChoice)
    (hc : Energy.CompComplete Q) : Energy.CompModFreeComplete Q := by
  intro f hf
  obtain ⟨ν, hν⟩ := r37CompCauchy_modulus_of_lpo_uniqueBinary hl hu f hf
  exact hc f ν hν

/-- A named individual quotient Cauchy sequence needs no global
    CompComplete or FinPotChoice assumption. -/
theorem r37CompConverges_named
    {b : TreeN} {Q : Energy.PosForm b}
    {f : TreeN → Energy.Comp Q} {ν : TreeN → TreeN}
    (hc : Energy.CompCauchyMod Q f ν)
    (hr : ∃ r : TreeN → Energy.MC Q, ∀ i, Energy.cls (r i) = f i) :
    ∃ L : Energy.Comp Q, Energy.CompConvergesTo f L := by
  obtain ⟨L, μ, hμ⟩ := Energy.complete_of_exists_lift hc hr
  exact ⟨L, Energy.converges_of_convMod hμ⟩

/-- Relative equivalence of Cauchy completeness with and without a supplied
    modulus: the logical principles appear only in one direction. -/
theorem r37CompComplete_iff_modFree_of_lpo_uniqueBinary
    {b : TreeN} {Q : Energy.PosForm b}
    (hl : TreeR.LPO) (hu : r29UniqueBinaryChoice) :
    Energy.CompComplete Q ↔ Energy.CompModFreeComplete Q :=
  ⟨r37CompModFree_of_complete_lpo_uniqueBinary hl hu,
    Energy.complete_of_modFree⟩

end Rootless
end LocalStar
