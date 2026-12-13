module

public import LocalStar.DeltaEnergyWitnesses
public import LocalStar.L2Codes

@[expose] public section

/-!
# Task 08 — targeted Lean checks

* the pairing decoder on explicit small codes, and its surjectivity witnesses (`test_pairDec_*`);
* the terminating search on an explicit test, checked through its specification (`test_search`);
* the pointwise located decision at an explicit real (`test_located_point`);
* the bundled scalar results (`task08_scalar`) and space results (`task08_spaces`);
* instantiations at `b = 1` (form domain and `ℓ²` only; no coercivity), `b = 2`, `b = 4`
  (also the energy completion).
-/

open CSR CRing TField TOField FinSum ListOps TreeR
open TreeN (PathLT PathLE succ)

namespace LocalStar.ScalarTests

open LocalStar.Scalar LocalStar.Energy LocalStar.DeltaEnergyWitnesses
open LocalStar.WiredResistanceIdentities (h12 h14)

/-! ## The pairing decoder and the search -/

theorem test_pairDec_zero : pairDec TreeN.zero = (TreeN.zero, TreeN.zero) := rfl

theorem test_pairDec_one : pairDec TreeN.one = (TreeN.one, TreeN.zero) := rfl

theorem test_pairDec_two : pairDec TreeN.two = (TreeN.zero, TreeN.one) := rfl

theorem test_pairDec_four : pairDec (succ (succ TreeN.two)) = (TreeN.one, TreeN.one) := rfl

/-- The search for a code with first coordinate `2` (witness: code `3`) returns such a code. -/
theorem test_search :
    (pairDec (searchFirst (fstIs TreeN.two) ⟨succ TreeN.two, rfl⟩)).1 = TreeN.two :=
  fstIs_spec (searchFirst_spec _ _)

/-- The search result always satisfies its test (generic). -/
theorem test_search_spec (p : TreeN → Bool) (h : ∃ n, p n = true) : p (searchFirst p h) = true :=
  searchFirst_spec p h

/-! ## Located decisions -/

/-- The pointwise located decision at the real `1/2` with thresholds `0 < 1`. -/
theorem test_located_point :
    ∃ c : Bool, (c = true → ofQ (𝟘 : QStar) < ofQ (eps (succ TreeN.zero))) ∧
      (c = false → ofQ (eps (succ TreeN.zero)) < ofQ (𝟙 : QStar)) :=
  located_pointwise (ofQ (eps (succ TreeN.zero))) TOField.zero_lt_one

/-! ## Bundles -/

/-- **Task 08, scalar part** (all proved):
pointwise located decisions exist; `ChoiceNN → BinaryChoice → LocatedChoice QStar`;
`LocatedChoice QStar ↔ SequenceApprox QStar ↔ SequenceLifting QStar`;
`LocatedChoice QStar → CauchyApprox QStar → UnrestrictedCompleteness QStar`. -/
theorem task08_scalar :
    (∀ (x : TreeRStar) (p r : QStar), p < r →
        ∃ c : Bool, (c = true → ofQ p < x) ∧ (c = false → x < ofQ r)) ∧
      (ChoiceNN → BinaryChoice) ∧ (BinaryChoice → LocatedChoice QStar) ∧
      (LocatedChoice QStar → SequenceApprox QStar) ∧
      (SequenceApprox QStar → SequenceLifting QStar) ∧
      (SequenceLifting QStar → LocatedChoice QStar) ∧
      (LocatedChoice QStar → CauchyApprox QStar) ∧
      (LocatedChoice QStar → UnrestrictedCompleteness QStar) ∧
      (BinaryChoice → UnrestrictedCompleteness QStar) :=
  ⟨fun x _ _ h => located_pointwise x h, binaryChoice_of_choiceNN, locatedChoice_of_binaryChoice,
    seqApprox_of_locatedChoice, seqLifting_of_seqApprox, locatedChoice_of_seqLifting,
    cauchyApprox_of_locatedChoice, complete_of_locatedChoice, complete_of_binaryChoice⟩

/-- **Task 08, function spaces** (all proved, for every `b`; the energy part for `b ≥ 2` only). -/
theorem task08_spaces :
    (∀ b : TreeN, DenseCodes (l2Form b)) ∧
      (∀ b : TreeN, LocatedChoice QStar → CompComplete (l2Form b)) ∧
      (∀ b : TreeN, LocatedChoice QStar → FormClosed b) ∧
      (∀ b : TreeN, PathLT TreeN.one b → LocatedChoice QStar → CompComplete (energyForm b)) ∧
      (∀ b : TreeN, CompComplete (l2Form b) → UnrestrictedCompleteness QStar) :=
  ⟨l2_denseCodes, fun _ => l2_complete_of_locatedChoice', fun _ => formClosed_of_locatedChoice',
    fun _ hb => he_complete_of_locatedChoice' hb, l2_scalar⟩

/-! ## `b = 1, 2, 4` -/

theorem test_b1 :
    DenseCodes (l2Form TreeN.one) ∧
      (LocatedChoice QStar → CompComplete (l2Form TreeN.one) ∧ FormClosed TreeN.one) ∧
      (BinaryChoice → FormClosed TreeN.one) :=
  ⟨l2_denseCodes _, fun h => ⟨l2_complete_of_locatedChoice' h, formClosed_of_locatedChoice' h⟩,
    formClosed_of_binaryChoice⟩

theorem test_b2 :
    (LocatedChoice QStar →
        CompComplete (l2Form TreeN.two) ∧ FormClosed TreeN.two ∧
          CompComplete (energyForm TreeN.two)) ∧
      (BinaryChoice → CompComplete (energyForm TreeN.two)) :=
  ⟨fun h => ⟨l2_complete_of_locatedChoice' h, formClosed_of_locatedChoice' h,
    he_complete_of_locatedChoice' h12 h⟩, he_complete_of_binaryChoice h12⟩

theorem test_b4 :
    (LocatedChoice QStar →
        CompComplete (l2Form four) ∧ FormClosed four ∧ CompComplete (energyForm four)) ∧
      (BinaryChoice → CompComplete (energyForm four)) :=
  ⟨fun h => ⟨l2_complete_of_locatedChoice' h, formClosed_of_locatedChoice' h,
    he_complete_of_locatedChoice' h14 h⟩, he_complete_of_binaryChoice h14⟩

end LocalStar.ScalarTests
end
