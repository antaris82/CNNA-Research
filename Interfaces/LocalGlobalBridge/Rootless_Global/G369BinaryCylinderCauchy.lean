import Rootless_Global.G368WeightedFiniteCauchy
import Rootless_Global.G364BinaryCylinderWindow
import Rootless_Global.G302BalancedShellRecursion
import Rootless_Global.G354EmbeddedBinaryCut

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaCylinderOldWord {α : Type} : TreeN → Word α → Word α
  | [], w => w
  | _ :: _, [] => []
  | _ :: k, _ :: w => omegaCylinderOldWord k w

def omegaBinaryWindowTerms (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (n : TreeN) : TreeN → Word (Child omegaBinaryAlphabet) → List (TreeN × QStar)
  | [], _ => []
  | _ :: _, [] => []
  | _ :: k, c :: w => (TreeN.succ (k + n), omegaCylinderIncrement axis root U (c :: w)) ::
      omegaBinaryWindowTerms axis root U n k w

def omegaBinaryWindowWeight (n : TreeN) : TreeN → QStar
  | [] => 𝟘
  | _ :: k => eps (TreeN.succ (k + n)) + omegaBinaryWindowWeight n k

theorem omegaBinaryWindowWeight_nonneg (n k : TreeN) : 𝟘 ≤ omegaBinaryWindowWeight n k := by
  induction k with
  | nil => exact le_refl _
  | cons x k ih =>
    cases x
    change (𝟘 : QStar) ≤ eps (TreeN.succ (k + n)) + omegaBinaryWindowWeight n k
    have h := add_le_add (eps_nonneg (K := QStar) (TreeN.succ (k + n))) ih
    rw [add_zero] at h
    exact h

theorem omegaBinaryWindowWeight_exact (n k : TreeN) :
    omegaBinaryWindowWeight n k + eps (k + n) = eps n := by
  induction k with
  | nil =>
    change 𝟘 + eps (K := QStar) n = eps n
    rw [zero_add]
  | cons x k ih =>
    cases x
    change eps (K := QStar) (TreeN.succ (k + n)) + omegaBinaryWindowWeight n k +
      eps (TreeN.succ (k + n)) = eps n
    rw [add_comm (eps (K := QStar) (TreeN.succ (k + n))) (omegaBinaryWindowWeight n k),
      add_assoc, eps_succ_add, ih]

theorem omegaBinaryWindowTerms_weight_le (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (n k : TreeN) (w : Word (Child omegaBinaryAlphabet)) :
    sumL (omegaBinaryWindowTerms axis root U n k w) (fun p => eps p.1) ≤ omegaBinaryWindowWeight n k := by
  induction k generalizing w with
  | nil => exact le_refl _
  | cons x k ih =>
    cases x
    cases w with
    | nil => exact omegaBinaryWindowWeight_nonneg n (TreeN.succ k)
    | cons c w =>
      change eps (K := QStar) (TreeN.succ (k + n)) +
        sumL (omegaBinaryWindowTerms axis root U n k w) (fun p => eps p.1) ≤
        eps (TreeN.succ (k + n)) + omegaBinaryWindowWeight n k
      exact add_le_add_left _ (ih w)

theorem omegaBinaryWindowTerms_telescope (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (n k : TreeN) (w : Word (Child omegaBinaryAlphabet)) :
    sumL (omegaBinaryWindowTerms axis root U n k w) Prod.snd =
      U (omegaSelectedWordNode axis root (omegaCylinderOldWord k w)) +
        -U (omegaSelectedWordNode axis root w) := by
  induction k generalizing w with
  | nil =>
    change (𝟘 : QStar) = U (omegaSelectedWordNode axis root w) + -U (omegaSelectedWordNode axis root w)
    rw [add_neg_cancel]
  | cons x k ih =>
    cases x
    cases w with
    | nil =>
      change (𝟘 : QStar) = U root + -U root
      rw [add_neg_cancel]
    | cons c w =>
      let a := U (omegaSelectedWordNode axis root w)
      let b := U (omegaSelectedWordNode axis root (c :: w))
      let z := U (omegaSelectedWordNode axis root (omegaCylinderOldWord k w))
      change (a + -b) + sumL (omegaBinaryWindowTerms axis root U n k w) Prod.snd = z + -b
      rw [ih w]
      change (a + -b) + (z + -a) = z + -b
      calc
        _ = (z + -b) + (a + -a) := by simp only [add_assoc, add_comm, add_left_comm]
        _ = _ := by rw [add_neg_cancel, add_zero]

def omegaBinaryWindowPathCost (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (n k : TreeN) (w : Word (Child omegaBinaryAlphabet)) : QStar :=
  sumL (omegaBinaryWindowTerms axis root U n k w) (fun p => inv (eps p.1) * (p.2 * p.2))

def omegaBinaryWindowDifference (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (k : TreeN) (w : Word (Child omegaBinaryAlphabet)) : QStar :=
  U (omegaSelectedWordNode axis root (omegaCylinderOldWord k w)) + -U (omegaSelectedWordNode axis root w)

theorem omegaBinaryWindowPath_bound (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (n k : TreeN) (w : Word (Child omegaBinaryAlphabet)) :
    omegaBinaryWindowDifference axis root U k w * omegaBinaryWindowDifference axis root U k w ≤
      eps n * omegaBinaryWindowPathCost axis root U n k w := by
  let terms := omegaBinaryWindowTerms axis root U n k w
  have h := omegaWeightedIncrementCauchy terms (fun p => eps p.1) Prod.snd (fun p _ => eps_pos (K := QStar) p.1)
  change sumL terms Prod.snd * sumL terms Prod.snd ≤
    sumL terms (fun p => eps p.1) * omegaBinaryWindowPathCost axis root U n k w at h
  have hw := omegaBinaryWindowTerms_weight_le axis root U n k w
  have hb : omegaBinaryWindowWeight n k ≤ eps (K := QStar) n := by
    have hh := le_add_of_nonneg_right (x := omegaBinaryWindowWeight n k) (eps_nonneg (K := QStar) (k + n))
    rw [omegaBinaryWindowWeight_exact] at hh
    exact hh
  have ht : 𝟘 ≤ omegaBinaryWindowPathCost axis root U n k w :=
    sumL_nonneg (fun p _ => mul_nonneg (le_of_lt (inv_pos (eps_pos (K := QStar) p.1))) (mul_self_nonneg p.2))
  have hh := le_trans h (mul_le_mul_of_nonneg_right ht (le_trans hw hb))
  change sumL (omegaBinaryWindowTerms axis root U n k w) Prod.snd *
    sumL (omegaBinaryWindowTerms axis root U n k w) Prod.snd ≤ _ at hh
  rw [omegaBinaryWindowTerms_telescope] at hh
  exact hh

theorem omegaCylinderLevelSum_add (b n : TreeN) (f g : Word (Child b) → QStar) :
    omegaWordLevelSum b n (fun w => f w + g w) = omegaWordLevelSum b n f + omegaWordLevelSum b n g := by
  rw [← omegaSectorWords_sum b n (fun w => f w + g w), sumL_add, omegaSectorWords_sum, omegaSectorWords_sum]

theorem omegaCylinderLevelSum_le (b n : TreeN) (f g : Word (Child b) → QStar)
    (h : ∀ w, f w ≤ g w) : omegaWordLevelSum b n f ≤ omegaWordLevelSum b n g := by
  rw [← omegaSectorWords_sum b n f, ← omegaSectorWords_sum b n g]
  exact sumL_le (fun w _ => h w)

theorem omegaBinaryWindowPathSum_succ (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (n k : TreeN) :
    omegaWordLevelSum omegaBinaryAlphabet (TreeN.succ (k + n))
      (omegaBinaryWindowPathCost axis root U n (TreeN.succ k)) =
      inv (eps (TreeN.succ (k + n))) * omegaWordLevelSum omegaBinaryAlphabet (TreeN.succ (k + n))
        (fun w => omegaCylinderIncrement axis root U w * omegaCylinderIncrement axis root U w) +
      natCast omegaBinaryAlphabet * omegaWordLevelSum omegaBinaryAlphabet (k + n)
        (omegaBinaryWindowPathCost axis root U n k) := by
  rw [omegaWordLevelSum_succ_front omegaBinaryAlphabet (k + n) (omegaBinaryWindowPathCost axis root U n (TreeN.succ k)),
    omegaWordLevelSum_succ_front omegaBinaryAlphabet (k + n) (fun w => omegaCylinderIncrement axis root U w * omegaCylinderIncrement axis root U w),
    ← omegaWordLevelSum_mul_left, ← omegaWordLevelSum_mul_left, ← omegaCylinderLevelSum_add]
  apply omegaWordLevelSum_congr
  intro w
  change FinSum.sumC omegaBinaryAlphabet (fun c => inv (eps (TreeN.succ (k + n))) *
      (omegaCylinderIncrement axis root U (c :: w) * omegaCylinderIncrement axis root U (c :: w)) +
        omegaBinaryWindowPathCost axis root U n k w) = _
  rw [FinSum.sumC_add, FinSum.sumC_mul_left, LocalStar.sumC_const]

def omegaBinaryWindowEdges (axis : TreeN) (root : OmegaNode axis) (n : TreeN) :
    TreeN → List (OmegaOrientedEdge axis)
  | [] => []
  | _ :: k => appL (omegaSectorLevelEdges axis root omegaBinaryAlphabet (k + n))
      (omegaBinaryWindowEdges axis root n k)

theorem omegaBinaryWindowEdges_in_cut (axis : TreeN) (root : OmegaNode axis) (n k : TreeN)
    (e : OmegaOrientedEdge axis) (he : InL e (omegaBinaryWindowEdges axis root n k)) :
    InL e (omegaSectorEdgeCut axis root omegaBinaryAlphabet (k + n)) := by
  induction k with
  | nil => exact he.elim
  | cons x k ih =>
    cases x
    change InL e (appL (omegaSectorLevelEdges axis root omegaBinaryAlphabet (k + n))
      (omegaBinaryWindowEdges axis root n k)) at he
    change InL e (appL (omegaSectorLevelEdges axis root omegaBinaryAlphabet (k + n))
      (omegaSectorEdgeCut axis root omegaBinaryAlphabet (k + n)))
    cases inL_appL_cases _ _ he with
    | inl h => exact inL_appL_left _ h
    | inr h => exact inL_appL_right _ (ih h)

theorem omegaBinaryWindowEdges_nodup (axis : TreeN) (root : OmegaNode axis) (n k : TreeN) :
    NodupL (omegaBinaryWindowEdges axis root n k) := by
  induction k with
  | nil => exact trivial
  | cons x k ih =>
    cases x
    change NodupL (appL (omegaSectorLevelEdges axis root omegaBinaryAlphabet (k + n))
      (omegaBinaryWindowEdges axis root n k))
    apply nodup_appL_of_disj _ _ (omegaSectorLevelEdges_nodup axis root omegaBinaryAlphabet (k + n)) ih
    intro e he hf
    obtain ⟨w, c, hw, hwe⟩ := omegaSectorLevelEdges_member axis root omegaBinaryAlphabet (k + n) e he
    obtain ⟨t, d, ht, hte⟩ := omegaSectorEdgeCut_member axis root omegaBinaryAlphabet (k + n) e
      (omegaBinaryWindowEdges_in_cut axis root n k e hf)
    have h := (omegaSelectedPrimitiveEdge_injective axis root w t c d (hwe.symm.trans hte)).1
    rw [← h, hw] at ht
    exact TreeN.lt_irrefl _ ht

theorem omegaBinaryWindow_two_weight (m : TreeN) :
    eps (K := QStar) (TreeN.succ m) * natCast omegaBinaryAlphabet = eps m := by
  have ht : natCast (K := QStar) omegaBinaryAlphabet = 𝟙 + 𝟙 := by
    change natCast (K := QStar) (TreeN.one + TreeN.one) = _
    rw [natCast_add, natCast_one]
  rw [ht, mul_comm, two_mul', eps_succ_add]

theorem omegaBinaryWindowPathCost_average (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (n k : TreeN) :
    eps (k + n) * omegaWordLevelSum omegaBinaryAlphabet (k + n) (omegaBinaryWindowPathCost axis root U n k) =
      omegaEnergyOn axis U (omegaBinaryWindowEdges axis root n k) := by
  induction k with
  | nil =>
    change eps (K := QStar) n * omegaWordLevelSum omegaBinaryAlphabet n (fun _ => (𝟘 : QStar)) = 𝟘
    rw [omegaWordLevelSum_const, mul_zero, mul_zero]
  | cons x k ih =>
    cases x
    change eps (K := QStar) (TreeN.succ (k + n)) * omegaWordLevelSum omegaBinaryAlphabet (TreeN.succ (k + n))
      (omegaBinaryWindowPathCost axis root U n (TreeN.succ k)) =
      omegaEnergyOn axis U (appL (omegaSectorLevelEdges axis root omegaBinaryAlphabet (k + n))
        (omegaBinaryWindowEdges axis root n k))
    rw [omegaBinaryWindowPathSum_succ, left_distrib, ← mul_assoc,
      mul_inv_self (ne_zero_of_pos (eps_pos (K := QStar) (TreeN.succ (k + n)))), one_mul,
      ← mul_assoc, omegaBinaryWindow_two_weight, omegaCylinderIncrement_shellEnergy, ih]
    unfold omegaEnergyOn
    rw [sumL_appL]

def omegaBinaryCylinderTraceDifferenceEnergy (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (n k : TreeN) : QStar :=
  eps (k + n) * omegaWordLevelSum omegaBinaryAlphabet (k + n)
    (fun w => omegaBinaryWindowDifference axis root U k w * omegaBinaryWindowDifference axis root U k w)

theorem omegaBinaryCylinderTraceDifference_window_bound (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (n k : TreeN) :
    omegaBinaryCylinderTraceDifferenceEnergy axis root U n k ≤
      eps n * omegaEnergyOn axis U (omegaBinaryWindowEdges axis root n k) := by
  have h := omegaCylinderLevelSum_le omegaBinaryAlphabet (k + n)
    (fun w => omegaBinaryWindowDifference axis root U k w * omegaBinaryWindowDifference axis root U k w)
    (fun w => eps n * omegaBinaryWindowPathCost axis root U n k w)
    (omegaBinaryWindowPath_bound axis root U n k)
  rw [omegaWordLevelSum_mul_left] at h
  have hh := mul_le_mul_of_nonneg_left (eps_nonneg (K := QStar) (k + n)) h
  rw [mul_left_comm, omegaBinaryWindowPathCost_average] at hh
  exact hh

theorem omegaBinaryCylinderTraceDifference_energy_bound (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (M : QStar) (hM : omegaEnergyBound axis U M) (n k : TreeN) :
    omegaBinaryCylinderTraceDifferenceEnergy axis root U n k ≤ eps n * M :=
  le_trans (omegaBinaryCylinderTraceDifference_window_bound axis root U n k)
    (mul_le_mul_of_nonneg_left (eps_nonneg (K := QStar) n)
      (hM _ (omegaBinaryWindowEdges_nodup axis root n k)))

end Rootless
end LocalStar
