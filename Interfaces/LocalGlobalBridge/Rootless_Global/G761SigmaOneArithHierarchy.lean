import Rootless_Global.G760SigmaOneComprehension

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless




theorem r35SigmaOne_exists_decided (hs : r35SigmaOneComprehension)
    (t : TreeN → TreeN → Bool) (n : TreeN) :
    (∃ k, t n k = true) ∨ ¬ (∃ k, t n k = true) := by
  obtain ⟨b, hb⟩ := hs t
  by_cases h : b n = true
  · exact Or.inl ((hb n).mp h)
  · exact Or.inr (fun he => h ((hb n).mpr he))


theorem r35SigmaOne_forall_decided (hs : r35SigmaOneComprehension)
    (t : TreeN → TreeN → Bool) (n : TreeN) :
    (∀ k, t n k = true) ∨ ¬ (∀ k, t n k = true) := by
  cases r35SigmaOne_exists_decided hs
      (fun a k => decide (t a k ≠ true)) n with
  | inl he =>
    obtain ⟨k, hk⟩ := he
    exact Or.inr (fun ht => (of_decide_eq_true hk) (ht k))
  | inr hn =>
    apply Or.inl
    intro k
    by_cases hk : t n k = true
    · exact hk
    · exact False.elim (hn ⟨k, decide_eq_true hk⟩)


theorem r35PiOne_comprehension (hs : r35SigmaOneComprehension)
    (t : TreeN → TreeN → Bool) :
    ∃ b : TreeN → Bool, ∀ n, b n = true ↔ ∀ k, t n k = true := by
  obtain ⟨c, hc⟩ := hs (fun n k => decide (t n k ≠ true))
  refine ⟨fun n => decide (c n = false), fun n => ?_⟩
  constructor
  · intro hb
    have hcn : c n = false := of_decide_eq_true hb
    intro k
    by_cases htk : t n k = true
    · exact htk
    · have hct : c n = true := (hc n).mpr ⟨k, decide_eq_true htk⟩
      rw [hcn] at hct
      cases hct
  · intro ht
    apply decide_eq_true
    cases hcn : c n with
    | false => rfl
    | true =>
      obtain ⟨k, hk⟩ := (hc n).mp hcn
      exact False.elim ((of_decide_eq_true hk) (ht k))


theorem r35SigmaTwo_comprehension (hs : r35SigmaOneComprehension)
    (t : TreeN → TreeN → TreeN → Bool) :
    ∃ b : TreeN → Bool, ∀ n, b n = true ↔ ∃ j, ∀ k, t n j k = true := by
  obtain ⟨c, hc⟩ := r35PiOne_comprehension hs
    (fun m k => t (Scalar.pairDec m).1 (Scalar.pairDec m).2 k)
  obtain ⟨b, hb⟩ := hs (fun n j => c (r31PairIndex n j))
  refine ⟨b, fun n => ?_⟩
  constructor
  · intro hbn
    obtain ⟨j, hj⟩ := (hb n).mp hbn
    refine ⟨j, ?_⟩
    have hh := (hc (r31PairIndex n j)).mp hj
    rw [r31PairDecode_index n j] at hh
    exact hh
  · intro ⟨j, hj⟩
    apply (hb n).mpr
    refine ⟨j, (hc (r31PairIndex n j)).mpr ?_⟩
    rw [r31PairDecode_index n j]
    exact hj


theorem r35PiTwo_comprehension (hs : r35SigmaOneComprehension)
    (t : TreeN → TreeN → TreeN → Bool) :
    ∃ b : TreeN → Bool, ∀ n, b n = true ↔ ∀ j, ∃ k, t n j k = true := by
  obtain ⟨c, hc⟩ := hs
    (fun m k => t (Scalar.pairDec m).1 (Scalar.pairDec m).2 k)
  obtain ⟨b, hb⟩ := r35PiOne_comprehension hs
    (fun n j => c (r31PairIndex n j))
  refine ⟨b, fun n => ?_⟩
  constructor
  · intro hbn j
    have hj := (hb n).mp hbn j
    have hh := (hc (r31PairIndex n j)).mp hj
    rw [r31PairDecode_index n j] at hh
    exact hh
  · intro hj
    apply (hb n).mpr
    intro j
    apply (hc (r31PairIndex n j)).mpr
    rw [r31PairDecode_index n j]
    exact hj j


theorem r35SigmaTwo_decided (hs : r35SigmaOneComprehension)
    (t : TreeN → TreeN → TreeN → Bool) (n : TreeN) :
    (∃ j, ∀ k, t n j k = true) ∨ ¬ (∃ j, ∀ k, t n j k = true) := by
  obtain ⟨b, hb⟩ := r35SigmaTwo_comprehension hs t
  by_cases h : b n = true
  · exact Or.inl ((hb n).mp h)
  · exact Or.inr (fun he => h ((hb n).mpr he))


theorem r35PiTwo_decided (hs : r35SigmaOneComprehension)
    (t : TreeN → TreeN → TreeN → Bool) (n : TreeN) :
    (∀ j, ∃ k, t n j k = true) ∨ ¬ (∀ j, ∃ k, t n j k = true) := by
  obtain ⟨b, hb⟩ := r35PiTwo_comprehension hs t
  by_cases h : b n = true
  · exact Or.inl ((hb n).mp h)
  · exact Or.inr (fun he => h ((hb n).mpr he))


theorem r35SigmaTwo_witnessChoice (hs : r35SigmaOneComprehension)
    (t : TreeN → TreeN → TreeN → TreeN → Bool)
    (he : ∀ k, ∃ n, ∃ j, ∀ u, t k n j u = true) :
    ∃ f : TreeN → TreeN, ∀ k, ∃ j, ∀ u, t k (f k) j u = true := by
  obtain ⟨b, hb⟩ := r35SigmaTwo_comprehension hs
    (fun m j u => t (Scalar.pairDec m).1 (Scalar.pairDec m).2 j u)
  let bs (k n : TreeN) : Bool := b (r31PairIndex k n)
  have hbs (k n : TreeN) : bs k n = true ↔ ∃ j, ∀ u, t k n j u = true := by
    have hh := hb (r31PairIndex k n)
    rw [r31PairDecode_index k n] at hh
    exact hh
  let f (k : TreeN) : TreeN := omegaBooleanSearch_first (bs k) (by
    obtain ⟨n, hn⟩ := he k
    exact ⟨n, (hbs k n).mpr hn⟩)
  refine ⟨f, fun k => ?_⟩
  exact (hbs k (f k)).mp (omegaBooleanSearch_first_true (bs k) _)


theorem r35PiTwo_witnessChoice (hs : r35SigmaOneComprehension)
    (t : TreeN → TreeN → TreeN → TreeN → Bool)
    (he : ∀ k, ∃ n, ∀ j, ∃ u, t k n j u = true) :
    ∃ f : TreeN → TreeN, ∀ k, ∀ j, ∃ u, t k (f k) j u = true := by
  obtain ⟨b, hb⟩ := r35PiTwo_comprehension hs
    (fun m j u => t (Scalar.pairDec m).1 (Scalar.pairDec m).2 j u)
  let bs (k n : TreeN) : Bool := b (r31PairIndex k n)
  have hbs (k n : TreeN) : bs k n = true ↔ ∀ j, ∃ u, t k n j u = true := by
    have hh := hb (r31PairIndex k n)
    rw [r31PairDecode_index k n] at hh
    exact hh
  let f (k : TreeN) : TreeN := omegaBooleanSearch_first (bs k) (by
    obtain ⟨n, hn⟩ := he k
    exact ⟨n, (hbs k n).mpr hn⟩)
  refine ⟨f, fun k => ?_⟩
  exact (hbs k (f k)).mp (omegaBooleanSearch_first_true (bs k) _)

end Rootless
end LocalStar
