import TreeNumbers.FieldInterface

-- CL-61 (claim 41070c9551ef4b71ba5dbe7f690133d5): accepted candidate OrderFreeNatCast.lean, body verbatim; integrated as its own module.

open CSR CRing

theorem natCastWith_injective_iff_succ_ne_zero {K : Type} (z u : K) (add : K → K → K)
    (cancel : ∀ {a b : K}, add u a = add u b → a = b) :
    (∀ {m n}, natCastWith z u add m = natCastWith z u add n → m = n) ↔
      (∀ n, natCastWith z u add (TreeN.succ n) ≠ z) := by
  constructor
  · intro inj n hz
    have e : TreeN.succ n = TreeN.zero := inj (show
      natCastWith z u add (TreeN.succ n) = natCastWith z u add TreeN.zero from hz)
    exact nomatch e
  · intro nz m
    induction m with
    | nil =>
      intro n h
      cases n with
      | nil => rfl
      | cons c n =>
        cases c
        exact False.elim (nz n h.symm)
    | cons c m ih =>
      intro n h
      cases n with
      | nil =>
        cases c
        exact False.elim (nz m h)
      | cons d n =>
        cases c
        cases d
        exact congrArg TreeN.succ (ih (cancel h))

theorem natCastWith_nonzero_without_cancel_counterexample :
    (∀ n, natCastWith false true Bool.or (TreeN.succ n) ≠ false) ∧
      ∃ m n, m ≠ n ∧ natCastWith false true Bool.or m =
        natCastWith false true Bool.or n := by
  constructor
  · intro _ h
    exact nomatch h
  · refine ⟨TreeN.succ TreeN.zero, TreeN.succ (TreeN.succ TreeN.zero), ?_, rfl⟩
    decide

namespace TField

theorem natCast_injective_orderFree {K : Type} [TField K] {m n : TreeN}
    (h : natCast (K := K) m = natCast n) : m = n :=
  (natCastWith_injective_iff_succ_ne_zero 𝟘 𝟙 (fun a b : K => a + b)
    (fun e => add_left_cancel e)).mpr (charZero (K := K)) h

end TField
