import Rootless_Global.G763MinimalRealTailContracts

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

inductive r36ArithFormula where
  | atom (t : TreeN → Bool)
  | negation (p : r36ArithFormula)
  | conjunction (p q : r36ArithFormula)
  | ex (p : r36ArithFormula)
  | all (p : r36ArithFormula)

def r36ArithFormula.eval : r36ArithFormula → TreeN → Prop
  | .atom t, n => t n = true
  | .negation p, n => ¬ r36ArithFormula.eval p n
  | .conjunction p q, n => r36ArithFormula.eval p n ∧ r36ArithFormula.eval q n
  | .ex p, n => ∃ k, r36ArithFormula.eval p (r31PairIndex n k)
  | .all p, n => ∀ k, r36ArithFormula.eval p (r31PairIndex n k)

theorem r36ArithFormula_comprehension (hs : r35SigmaOneComprehension) :
    ∀ p : r36ArithFormula, ∃ b : TreeN → Bool,
      ∀ n, b n = true ↔ r36ArithFormula.eval p n := by
  intro p
  induction p with
  | atom t =>
    exact ⟨t, fun _ => Iff.rfl⟩
  | negation p ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨fun n => decide (b n ≠ true), fun n => ?_⟩
    constructor
    · intro h
      have hn : b n ≠ true := of_decide_eq_true h
      intro hp
      exact hn ((hb n).mpr hp)
    · intro hn
      apply decide_eq_true
      intro hb0
      exact hn ((hb n).mp hb0)
  | conjunction p q ihp ihq =>
    obtain ⟨b, hb⟩ := ihp
    obtain ⟨c, hc⟩ := ihq
    refine ⟨fun n => decide (b n = true ∧ c n = true), fun n => ?_⟩
    constructor
    · intro h
      obtain ⟨hbn, hcn⟩ := of_decide_eq_true h
      exact ⟨(hb n).mp hbn, (hc n).mp hcn⟩
    · intro ⟨hp, hq⟩
      exact decide_eq_true ⟨(hb n).mpr hp, (hc n).mpr hq⟩
  | ex p ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨c, hc⟩ := hs (fun n k => b (r31PairIndex n k))
    refine ⟨c, fun n => ?_⟩
    constructor
    · intro hcn
      obtain ⟨k, hk⟩ := (hc n).mp hcn
      exact ⟨k, (hb (r31PairIndex n k)).mp hk⟩
    · intro ⟨k, hp⟩
      exact (hc n).mpr ⟨k, (hb (r31PairIndex n k)).mpr hp⟩
  | all p ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨c, hc⟩ := r35PiOne_comprehension hs
      (fun n k => b (r31PairIndex n k))
    refine ⟨c, fun n => ?_⟩
    constructor
    · intro hcn k
      exact (hb (r31PairIndex n k)).mp ((hc n).mp hcn k)
    · intro hp
      apply (hc n).mpr
      intro k
      exact (hb (r31PairIndex n k)).mpr (hp k)

theorem r36ArithFormula_decided (hs : r35SigmaOneComprehension)
    (p : r36ArithFormula) (n : TreeN) :
    r36ArithFormula.eval p n ∨ ¬ r36ArithFormula.eval p n := by
  obtain ⟨b, hb⟩ := r36ArithFormula_comprehension hs p
  by_cases h : b n = true
  · exact Or.inl ((hb n).mp h)
  · exact Or.inr (fun hp => h ((hb n).mpr hp))

theorem r36ArithFormula_outerWitnessChoice (hs : r35SigmaOneComprehension)
    (p : r36ArithFormula)
    (he : ∀ k, ∃ n, r36ArithFormula.eval p (r31PairIndex k n)) :
    ∃ f : TreeN → TreeN, ∀ k,
      r36ArithFormula.eval p (r31PairIndex k (f k)) := by
  obtain ⟨b, hb⟩ := r36ArithFormula_comprehension hs p
  let f (k : TreeN) : TreeN :=
    omegaBooleanSearch_first (fun n => b (r31PairIndex k n)) (by
      obtain ⟨n, hn⟩ := he k
      exact ⟨n, (hb (r31PairIndex k n)).mpr hn⟩)
  refine ⟨f, fun k => ?_⟩
  exact (hb (r31PairIndex k (f k))).mp
    (omegaBooleanSearch_first_true (fun n => b (r31PairIndex k n)) _)

end Rootless
end LocalStar
