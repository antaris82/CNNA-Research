import Phase3_0212.CR19b74ConstantRead
import Bridge.PairDefect.OmegaRealCarrier
import Bridge.FiniteIndexPort
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
-- CR-claude-19b74 (claim d0aca424859f4600afb0eaff77fa28c4): accepted candidate file candidates/CR-claude-19b74b6385ad4abd9a8eab8a10bd40df/d0aca424859f4600afb0eaff77fa28c4/ActualBlockPivot.lean, body verbatim; integrated as comparison module Bridge.ReflectionNoWord.ActualBlockPivot.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open LocalStar LocalStar.Rootless CSR CRing TField TreeR
open scoped CNNAComparison.OmegaPair

namespace CNNAComparison.C104Rank

open OmegaPair

noncomputable section

local notation "N" => OmegaNode TreeN.zero
local notation "V" => RealCore
local notation "C" => fun b => Child (r248Arity b)
local notation "W" => R248Word

scoped instance childFintype (q : TreeN) : Fintype (Child q) :=
    Fintype.ofEquiv (Fin (IndexPort.count q))
        ⟨IndexPort.decode, IndexPort.encode, IndexPort.encode_decode, IndexPort.decode_encode⟩

abbrev AtomIndex {b : TreeN} (S : Finset (W b)) (j : C b) :=
    { w : W b // w ∈ S } × { i : C b // i ≠ j }

def blockProbe (v : N) (b : TreeN) (w : W b) (c : C b) : V v :=
    r249Eval v b w c

def atom {b : TreeN} (v : N) {S : Finset (W b)} {j : C b} (i : AtomIndex S j) : V v :=
    blockProbe v b i.1.val i.2.val - blockProbe v b i.1.val j

def atomProbe {b : TreeN} (v : N) {S : Finset (W b)} {j : C b} (i : AtomIndex S j) : V v :=
    blockProbe v b i.1.val i.2.val

def offRead (b : TreeN) : ℝ :=
    realValue (TreeR.ofQ (-inv (r249M b)))

theorem off_read_neg (b : TreeN) : offRead b < 0 := by
    have h : (𝟘 : QStar) < inv (r249M b) :=
        TOField.inv_pos (TOField.natCast_pos (TreeN.zero_lt_succ b))
    have hr := (rational_lt _ _).mp h
    rw [rational_zero] at hr
    rw [offRead, real_ofQ, rational_neg]
    exact neg_lt_zero.mpr hr

theorem block_probe_self (v : N) (b : TreeN) (w : W b) (c : C b) :
        inner ℝ (blockProbe v b w c) (blockProbe v b w c) = 1 := by
    change realValue (omegaHaarCompletion_pair v (r249Eval v b w c) (r249Eval v b w c)) = _
    rw [r249_eval_unit, real_one]

theorem block_probe_off (v : N) (b : TreeN) (w : W b) (c d : C b) (h : c ≠ d) :
        inner ℝ (blockProbe v b w c) (blockProbe v b w d) = offRead b := by
    change realValue (omegaHaarCompletion_pair v (r249Block v b w (r249Amplitude b c))
        (r249Eval v b w d)) = _
    rw [r249_eval_pair v b w d _ (r249_amp_balanced b c), r249_amp_other b c d h.symm]
    rfl

theorem block_probe_other_word (v : N) (b : TreeN) (w z : W b) (c d : C b) (h : w ≠ z) :
        inner ℝ (blockProbe v b w c) (blockProbe v b z d) = 0 := by
    change realValue (omegaHaarCompletion_pair v
        (r249Block v b w (r249Amplitude b c)) (r249Block v b z (r249Amplitude b d))) = _
    rw [r249_block_pair_distinct v b w z _ _ (r249_amp_balanced b c) (r249_amp_balanced b d) h,
        real_zero]

theorem atom_pair_probe {b : TreeN} (v : N) {S : Finset (W b)} {j : C b}
        (i k : AtomIndex S j) :
        inner ℝ (atom v i) (atomProbe v k) =
            if i = k then 1 - offRead b else 0 := by
    classical
    unfold atom atomProbe
    rw [inner_sub_left]
    by_cases hw : i.1.val = k.1.val
    · by_cases hc : i.2.val = k.2.val
      · have hk : i = k := Prod.ext (Subtype.ext hw) (Subtype.ext hc)
        subst k
        rw [ite_eq_left rfl, block_probe_self, block_probe_off _ _ _ _ _ (Ne.symm i.2.property)]
      · have hk : i ≠ k := fun he => hc (congrArg (fun x : AtomIndex S j => x.2.val) he)
        rw [ite_eq_right hk, hw, block_probe_off _ _ _ _ _ hc,
            block_probe_off _ _ _ _ _ (Ne.symm k.2.property), _root_.sub_self]
    · have hk : i ≠ k := fun he => hw (congrArg (fun x : AtomIndex S j => x.1.val) he)
      rw [ite_eq_right hk, block_probe_other_word _ _ _ _ _ _ hw,
          block_probe_other_word _ _ _ _ _ _ hw, sub_zero]

theorem atoms_independent {b : TreeN} (v : N) (S : Finset (W b)) (j : C b) :
        LinearIndependent ℝ (fun i : AtomIndex S j => atom v i) := by
    classical
    apply linearIndependent_iff'.mpr
    intro I f h k hk
    have hi := congrArg (fun x : V v => inner ℝ x (atomProbe v k)) h
    simp only [sum_inner, real_inner_smul_left, inner_zero_left, atom_pair_probe] at hi
    have hs : ∑ i ∈ I, f i * (if i = k then 1 - offRead b else 0) =
            f k * (1 - offRead b) := by
        rw [Finset.sum_eq_single k]
        · rw [ite_eq_left rfl]
        · intro i _ hk'
          rw [ite_eq_right hk', MulZeroClass.mul_zero]
        · intro hnot
          exact (hnot hk).elim
    rw [hs] at hi
    exact (mul_eq_zero.mp hi).resolve_right (by linarith [off_read_neg b])

def actualBlockSpan (v : N) (b : TreeN) (S : Finset (W b)) (j : C b) : Submodule ℝ (V v) :=
    Submodule.span ℝ (Set.range (fun i : AtomIndex S j => atom v i))

private def pivotOnlyEquiv {b : TreeN} (j : C b) : { i : C b // i = j } ≃ Unit where
    toFun _ := ()
    invFun _ := ⟨j,rfl⟩
    left_inv x := Subtype.ext x.property.symm
    right_inv _ := Subsingleton.elim _ _

theorem actual_block_span_rank (v : N) (b : TreeN) (S : Finset (W b)) (j : C b) :
        Module.finrank ℝ (actualBlockSpan v b S j) =
            S.card * (IndexPort.count (r248Arity b) - 1) := by
    classical
    have hp : Fintype.card {i : C b // i = j} = 1 := by
        rw [Fintype.card_congr (pivotOnlyEquiv j), Fintype.card_unit]
    have hc : Fintype.card (C b) = IndexPort.count (r248Arity b) := by
        rw [Fintype.card_congr (show C b ≃ Fin (IndexPort.count (r248Arity b)) from
            ⟨IndexPort.encode, IndexPort.decode, IndexPort.decode_encode, IndexPort.encode_decode⟩),
            Fintype.card_fin]
    rw [actualBlockSpan, finrank_span_eq_card (atoms_independent v S j)]
    change Fintype.card ({w : W b // w ∈ S} × {i : C b // i ≠ j}) = _
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_subtype_compl, hp, hc]

noncomputable instance actualBlockSpan_finite
        (v : N) (b : TreeN) (S : Finset (W b)) (j : C b) :
        FiniteDimensional ℝ (actualBlockSpan v b S j) := by
    classical
    exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

end

end CNNAComparison.C104Rank

#print axioms CNNAComparison.C104Rank.atoms_independent
#print axioms CNNAComparison.C104Rank.actual_block_span_rank
