import Phase3_0009.PairDynamics
import Phase3_0009.ProjectionLimits
import Phase3_0009.PairMasks
import Phase3_0007.PairedSeries
import Phase3_0008.PairSpaceLaws
import Phase3_0008.PairSpace
import Rootless_Global.G0j40PinnedRealEnergyAlgebra
import Rootless_Global.G550HaarCompletionBilinearEnergy
import Phase3_0006.ChainHilbert
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import Rootless_F0_A0.PrimitiveOmegaCore
import Rootless_Global.G559HaarCommutatorSkew

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem p3j_cut_switch (n k : TreeN) :
    (!(p3iCutMask n (p3gTwice k) == p3iCutMask n (TreeN.succ (p3gTwice k)))) =
      decide (n = TreeN.succ (p3gTwice k)) := by
  rcases TreeN.lt_or_eq_or_gt n (TreeN.succ (p3gTwice k)) with h | h | h
  · have h1 := TreeN.not_lt_of_le (TreeN.le_of_lt_succ h)
    have h2 := TreeN.not_lt_of_le (TreeN.le_of_lt h)
    have hn : n ≠ TreeN.succ (p3gTwice k) := by intro he; subst n; exact TreeN.lt_irrefl _ h
    unfold p3iCutMask
    rw [decide_eq_false h1,decide_eq_false h2,decide_eq_false hn]; rfl
  · subst n
    unfold p3iCutMask
    rw [decide_eq_true (TreeN.lt_succ_self _),decide_eq_false (TreeN.lt_irrefl _),decide_eq_true rfl]; rfl
  · have h1 := TreeN.lt_trans (TreeN.lt_succ_self _) h
    have hn : n ≠ TreeN.succ (p3gTwice k) := by intro he; subst n; exact TreeN.lt_irrefl _ h
    unfold p3iCutMask
    rw [decide_eq_true h1,decide_eq_true h,decide_eq_false hn]; rfl

private theorem p3j_cross_boolean (a b c d : Bool) :
    (!((a == c) == (b == d))) = (!((!(a == b)) == (!(c == d)))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem p3j_cross_at (n m i : TreeN) :
    p3iCrossMask n m i = !(decide (n = TreeN.succ (p3gTwice (p3gPairAddress i).1)) ==
      decide (m = TreeN.succ (p3gTwice (p3gPairAddress i).1))) := by
  unfold p3iCrossMask p3iResponseBit
  dsimp only
  rw [p3j_cross_boolean,p3j_cut_switch,p3j_cut_switch]

theorem p3j_cross_same (n i : TreeN) : p3iCrossMask n n i = false := by
  rw [p3j_cross_at]
  cases decide (n = TreeN.succ (p3gTwice (p3gPairAddress i).1)) <;> rfl

theorem p3j_cross_odd_left (k m : TreeN) (h : TreeN.succ (p3gTwice k) ≠ m) :
    p3iCrossMask (TreeN.succ (p3gTwice k)) m (p3gTwice k) = true := by
  rw [p3j_cross_at,p3g_address_even]
  change (!(decide (TreeN.succ (p3gTwice k) = TreeN.succ (p3gTwice k)) == decide (m = TreeN.succ (p3gTwice k)))) = true
  rw [decide_eq_true rfl,decide_eq_false (Ne.symm h)]; rfl

theorem p3j_cross_odd_right (n k : TreeN) (h : n ≠ TreeN.succ (p3gTwice k)) :
    p3iCrossMask n (TreeN.succ (p3gTwice k)) (p3gTwice k) = true := by
  rw [p3j_cross_at,p3g_address_even]
  change (!(decide (n = TreeN.succ (p3gTwice k)) == decide (TreeN.succ (p3gTwice k) = TreeN.succ (p3gTwice k)))) = true
  rw [decide_eq_false h,decide_eq_true rfl]; rfl

theorem p3j_cross_free_iff (n m : TreeN) : (∀ i, p3iCrossMask n m i = false) ↔
    n = m ∨ ((∃ k, n = p3gTwice k) ∧ (∃ k, m = p3gTwice k)) := by
  constructor
  · intro h
    by_cases hn : n = m
    · exact Or.inl hn
    · apply Or.inr
      constructor
      · rcases p3i_index_cases n with he | ⟨k,hk⟩
        · exact he
        · subst n
          have hh := p3j_cross_odd_left k m hn
          rw [h] at hh
          cases hh
      · rcases p3i_index_cases m with he | ⟨k,hk⟩
        · exact he
        · subst m
          have hh := p3j_cross_odd_right n k hn
          rw [h] at hh
          cases hh
  · intro h i
    rcases h with rfl | ⟨⟨k,rfl⟩,⟨j,rfl⟩⟩
    · exact p3j_cross_same _ i
    · unfold p3iCrossMask p3iResponseBit
      dsimp only
      rw [p3i_even_cut_mask k (p3gPairAddress i).1,p3i_even_cut_mask j (p3gPairAddress i).1]
      cases p3iCutMask (p3gTwice k) (TreeN.succ (p3gTwice (p3gPairAddress i).1)) <;>
        cases p3iCutMask (p3gTwice j) (TreeN.succ (p3gTwice (p3gPairAddress i).1)) <;> rfl

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "T" => p3iPairResponse o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "C" => p3iPairCommutator o b x ρ

theorem p3j_commutator_zero_iff_parity (n m : TreeN) : (∀ A : H, J (T n m A) = T n m (J A)) ↔
    n = m ∨ ((∃ k, n = p3gTwice k) ∧ (∃ k, m = p3gTwice k)) := by
  constructor
  · intro h
    apply (p3j_cross_free_iff n m).1
    intro i
    cases hs : p3iCrossMask n m i with
    | false => rfl
    | true =>
      let A := p3iPairUnit o b x ρ i
      have hw := p3i_pair_commutator_witness o b x ρ n m i hs
      change E (C n m A) (C n m A) = _ at hw
      have hz : C n m A = p3hPairZero o b x ρ := by
        unfold p3iPairCommutator
        rw [h A,p3h_pair_add_neg_cancel]
      rw [hz] at hw
      unfold p3hPairE at hw
      rw [p3h_pair_realize_zero,omegaHaarCompletion_pair_zero_left] at hw
      have hq : TreeR.ofQ (𝟘 : QStar) = TreeR.ofQ ((𝟙+𝟙)*(𝟙+𝟙) : QStar) := by
        rw [TreeR.ofQ_zero,TreeR.ofQ_mul,TreeR.ofQ_add,TreeR.ofQ_one]
        exact hw
      exact False.elim ((TOField.ne_of_lt (show (𝟘 : QStar) < (𝟙+𝟙)*(𝟙+𝟙) by decide +kernel)) (TreeR.ofQ_injective hq))
  · intro h A
    rcases h with rfl | ⟨⟨k,rfl⟩,⟨j,rfl⟩⟩
    · apply p3h_pair_coefficient_ext o b x ρ
      intro i
      change p3iPairCoefficient o b x ρ (J (T n n A)) i = p3iPairCoefficient o b x ρ (T n n (J A)) i
      have he (B : H) : T n n B = B := by
        apply p3h_pair_coefficient_ext o b x ρ
        intro l
        change p3iPairCoefficient o b x ρ (T n n B) l = p3iPairCoefficient o b x ρ B l
        rw [p3i_pair_response_coeff]
        unfold p3iResponseBit
        cases p3iCutMask n l <;> change 𝟙 * _ = _ <;> exact one_mul _
      rw [he A,he (J A)]
    · exact p3i_even_response_complex_linear_J o b x ρ k j A

end

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3j_cut_switch
#print axioms LocalStar.Rootless.p3j_cross_at
#print axioms LocalStar.Rootless.p3j_cross_same
#print axioms LocalStar.Rootless.p3j_cross_odd_left
#print axioms LocalStar.Rootless.p3j_cross_odd_right
#print axioms LocalStar.Rootless.p3j_cross_free_iff
#print axioms LocalStar.Rootless.p3j_commutator_zero_iff_parity
