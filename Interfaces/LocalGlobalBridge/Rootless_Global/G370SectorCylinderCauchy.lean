import Rootless_Global.G369BinaryCylinderCauchy

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaSectorCylinderWeight (q n : TreeN) : QStar := inv (omegaWordLevelCount q n)

theorem omegaSectorCylinderWeight_pos (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (n : TreeN) :
    (𝟘 : QStar) < omegaSectorCylinderWeight q n :=
  inv_pos (omegaCylinderLevelCount_pos q n hq)

theorem omegaSectorCylinderWeight_nonneg (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (n : TreeN) :
    (𝟘 : QStar) ≤ omegaSectorCylinderWeight q n := le_of_lt (omegaSectorCylinderWeight_pos q hq n)

theorem omegaSectorCylinderWeight_step (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (n : TreeN) :
    natCast q * omegaSectorCylinderWeight q (TreeN.succ n) = omegaSectorCylinderWeight q n := by
  change natCast q * inv (natCast q * omegaWordLevelCount q n) = inv (omegaWordLevelCount q n)
  rw [inv_mul_distrib (ne_zero_of_pos hq) (ne_zero_of_pos (omegaCylinderLevelCount_pos q n hq)),
    ← mul_assoc, mul_inv_self (ne_zero_of_pos hq), one_mul]

theorem omegaSectorCylinderWeight_step_right (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (n : TreeN) :
    omegaSectorCylinderWeight q (TreeN.succ n) * natCast q = omegaSectorCylinderWeight q n := by
  rw [mul_comm, omegaSectorCylinderWeight_step q hq]

def omegaSectorWindowTerms (q : TreeN) (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (n : TreeN) : TreeN → Word (Child q) → List (TreeN × QStar)
  | [], _ => []
  | _ :: _, [] => []
  | _ :: k, c :: w => (TreeN.succ (k + n), omegaCylinderIncrement axis root U (c :: w)) ::
      omegaSectorWindowTerms q axis root U n k w

def omegaSectorWindowWeight (q : TreeN) (n : TreeN) : TreeN → QStar
  | [] => 𝟘
  | _ :: k => omegaSectorCylinderWeight q (TreeN.succ (k + n)) + omegaSectorWindowWeight q n k

theorem omegaSectorWindowWeight_nonneg (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (n k : TreeN) : 𝟘 ≤ omegaSectorWindowWeight q n k := by
  induction k with
  | nil => exact le_refl _
  | cons x k ih =>
    cases x
    change (𝟘 : QStar) ≤ omegaSectorCylinderWeight q (TreeN.succ (k + n)) + omegaSectorWindowWeight q n k
    have h := add_le_add (omegaSectorCylinderWeight_nonneg q hq (TreeN.succ (k + n))) ih
    rw [add_zero] at h
    exact h

theorem omegaSectorWindowWeight_exact (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (n k : TreeN) :
    (natCast q + -𝟙) * omegaSectorWindowWeight q n k + omegaSectorCylinderWeight q (k + n) =
      omegaSectorCylinderWeight q n := by
  induction k with
  | nil =>
    change (natCast q + -(𝟙 : QStar)) * 𝟘 + omegaSectorCylinderWeight q n = omegaSectorCylinderWeight q n
    rw [mul_zero, zero_add]
  | cons x k ih =>
    cases x
    change (natCast q + -(𝟙 : QStar)) * (omegaSectorCylinderWeight q (TreeN.succ (k + n)) +
      omegaSectorWindowWeight q n k) + omegaSectorCylinderWeight q (TreeN.succ (k + n)) = _
    let t := omegaSectorCylinderWeight q (TreeN.succ (k + n))
    let p : QStar := natCast q + -𝟙
    let w := omegaSectorWindowWeight q n k
    have hp : p + 𝟙 = natCast (K := QStar) q := by
      dsimp only [p]
      rw [add_assoc, neg_add_cancel, add_zero]
    have ht : p * t + t = omegaSectorCylinderWeight q (k + n) := by
      calc
        p * t + t = (p + 𝟙) * t := by
          rw [show (p + 𝟙) * t = p * t + 𝟙 * t from right_distrib p 𝟙 t, one_mul]
        _ = _ := by rw [hp]; exact omegaSectorCylinderWeight_step q hq (k + n)
    change p * (t + w) + t = _
    calc
      p * (t + w) + t = p * w + (p * t + t) := by
        rw [left_distrib, add_comm (p * t) (p * w), add_assoc]
      _ = _ := by rw [ht]; exact ih

theorem omegaSectorWindowTerms_weight_le (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (n k : TreeN) (w : Word (Child q)) :
    sumL (omegaSectorWindowTerms q axis root U n k w) (fun p => omegaSectorCylinderWeight q p.1) ≤ omegaSectorWindowWeight q n k := by
  induction k generalizing w with
  | nil => exact le_refl _
  | cons x k ih =>
    cases x
    cases w with
    | nil => exact omegaSectorWindowWeight_nonneg q hq n (TreeN.succ k)
    | cons c w =>
      change omegaSectorCylinderWeight q (TreeN.succ (k + n)) +
        sumL (omegaSectorWindowTerms q axis root U n k w) (fun p => omegaSectorCylinderWeight q p.1) ≤
        omegaSectorCylinderWeight q (TreeN.succ (k + n)) + omegaSectorWindowWeight q n k
      exact add_le_add_left _ (ih w)

theorem omegaSectorWindowTerms_telescope (q : TreeN) (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (n k : TreeN) (w : Word (Child q)) :
    sumL (omegaSectorWindowTerms q axis root U n k w) Prod.snd =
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
      change (a + -b) + sumL (omegaSectorWindowTerms q axis root U n k w) Prod.snd = z + -b
      rw [ih w]
      change (a + -b) + (z + -a) = z + -b
      calc
        _ = (z + -b) + (a + -a) := by simp only [add_assoc, add_comm, add_left_comm]
        _ = _ := by rw [add_neg_cancel, add_zero]

def omegaSectorWindowPathCost (q : TreeN) (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (n k : TreeN) (w : Word (Child q)) : QStar :=
  sumL (omegaSectorWindowTerms q axis root U n k w) (fun p => inv (omegaSectorCylinderWeight q p.1) * (p.2 * p.2))

def omegaSectorWindowDifference (q : TreeN) (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (k : TreeN) (w : Word (Child q)) : QStar :=
  U (omegaSelectedWordNode axis root (omegaCylinderOldWord k w)) + -U (omegaSelectedWordNode axis root w)

theorem omegaSectorWindowPath_bound (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (n k : TreeN) (w : Word (Child q)) :
    omegaSectorWindowDifference q axis root U k w * omegaSectorWindowDifference q axis root U k w ≤
      omegaSectorWindowWeight q n k * omegaSectorWindowPathCost q axis root U n k w := by
  let terms := omegaSectorWindowTerms q axis root U n k w
  have h := omegaWeightedIncrementCauchy terms (fun p => omegaSectorCylinderWeight q p.1) Prod.snd (fun p _ => omegaSectorCylinderWeight_pos q hq p.1)
  change sumL terms Prod.snd * sumL terms Prod.snd ≤
    sumL terms (fun p => omegaSectorCylinderWeight q p.1) * omegaSectorWindowPathCost q axis root U n k w at h
  have hw := omegaSectorWindowTerms_weight_le q hq axis root U n k w
  have ht : 𝟘 ≤ omegaSectorWindowPathCost q axis root U n k w :=
    sumL_nonneg (fun p _ => mul_nonneg (le_of_lt (inv_pos (omegaSectorCylinderWeight_pos q hq p.1))) (mul_self_nonneg p.2))
  have hh := le_trans h (mul_le_mul_of_nonneg_right ht hw)
  change sumL (omegaSectorWindowTerms q axis root U n k w) Prod.snd *
    sumL (omegaSectorWindowTerms q axis root U n k w) Prod.snd ≤ _ at hh
  rw [omegaSectorWindowTerms_telescope q] at hh
  exact hh

theorem omegaSectorWindowPathSum_succ (q : TreeN) (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (n k : TreeN) :
    omegaWordLevelSum q (TreeN.succ (k + n))
      (omegaSectorWindowPathCost q axis root U n (TreeN.succ k)) =
      inv (omegaSectorCylinderWeight q (TreeN.succ (k + n))) * omegaWordLevelSum q (TreeN.succ (k + n))
        (fun w => omegaCylinderIncrement axis root U w * omegaCylinderIncrement axis root U w) +
      natCast q * omegaWordLevelSum q (k + n)
        (omegaSectorWindowPathCost q axis root U n k) := by
  rw [omegaWordLevelSum_succ_front q (k + n) (omegaSectorWindowPathCost q axis root U n (TreeN.succ k)),
    omegaWordLevelSum_succ_front q (k + n) (fun w => omegaCylinderIncrement axis root U w * omegaCylinderIncrement axis root U w),
    ← omegaWordLevelSum_mul_left, ← omegaWordLevelSum_mul_left, ← omegaCylinderLevelSum_add]
  apply omegaWordLevelSum_congr
  intro w
  change FinSum.sumC q (fun c => inv (omegaSectorCylinderWeight q (TreeN.succ (k + n))) *
      (omegaCylinderIncrement axis root U (c :: w) * omegaCylinderIncrement axis root U (c :: w)) +
        omegaSectorWindowPathCost q axis root U n k w) = _
  rw [FinSum.sumC_add, FinSum.sumC_mul_left, LocalStar.sumC_const]

def omegaSectorWindowEdges (q : TreeN) (axis : TreeN) (root : OmegaNode axis) (n : TreeN) :
    TreeN → List (OmegaOrientedEdge axis)
  | [] => []
  | _ :: k => appL (omegaSectorLevelEdges axis root q (k + n))
      (omegaSectorWindowEdges q axis root n k)

theorem omegaSectorWindowEdges_in_cut (q : TreeN) (axis : TreeN) (root : OmegaNode axis) (n k : TreeN)
    (e : OmegaOrientedEdge axis) (he : InL e (omegaSectorWindowEdges q axis root n k)) :
    InL e (omegaSectorEdgeCut axis root q (k + n)) := by
  induction k with
  | nil => exact he.elim
  | cons x k ih =>
    cases x
    change InL e (appL (omegaSectorLevelEdges axis root q (k + n))
      (omegaSectorWindowEdges q axis root n k)) at he
    change InL e (appL (omegaSectorLevelEdges axis root q (k + n))
      (omegaSectorEdgeCut axis root q (k + n)))
    cases inL_appL_cases _ _ he with
    | inl h => exact inL_appL_left _ h
    | inr h => exact inL_appL_right _ (ih h)

theorem omegaSectorWindowEdges_nodup (q : TreeN) (axis : TreeN) (root : OmegaNode axis) (n k : TreeN) :
    NodupL (omegaSectorWindowEdges q axis root n k) := by
  induction k with
  | nil => exact trivial
  | cons x k ih =>
    cases x
    change NodupL (appL (omegaSectorLevelEdges axis root q (k + n))
      (omegaSectorWindowEdges q axis root n k))
    apply nodup_appL_of_disj _ _ (omegaSectorLevelEdges_nodup axis root q (k + n)) ih
    intro e he hf
    obtain ⟨w, c, hw, hwe⟩ := omegaSectorLevelEdges_member axis root q (k + n) e he
    obtain ⟨t, d, ht, hte⟩ := omegaSectorEdgeCut_member axis root q (k + n) e
      (omegaSectorWindowEdges_in_cut q axis root n k e hf)
    have h := (omegaSelectedPrimitiveEdge_injective axis root w t c d (hwe.symm.trans hte)).1
    rw [← h, hw] at ht
    exact TreeN.lt_irrefl _ ht

theorem omegaSectorWindowPathCost_average (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (n k : TreeN) :
    omegaSectorCylinderWeight q (k + n) * omegaWordLevelSum q (k + n) (omegaSectorWindowPathCost q axis root U n k) =
      omegaEnergyOn axis U (omegaSectorWindowEdges q axis root n k) := by
  induction k with
  | nil =>
    change omegaSectorCylinderWeight q n * omegaWordLevelSum q n (fun _ => (𝟘 : QStar)) = 𝟘
    rw [omegaWordLevelSum_const, mul_zero, mul_zero]
  | cons x k ih =>
    cases x
    change omegaSectorCylinderWeight q (TreeN.succ (k + n)) * omegaWordLevelSum q (TreeN.succ (k + n))
      (omegaSectorWindowPathCost q axis root U n (TreeN.succ k)) =
      omegaEnergyOn axis U (appL (omegaSectorLevelEdges axis root q (k + n))
        (omegaSectorWindowEdges q axis root n k))
    rw [omegaSectorWindowPathSum_succ q, left_distrib, ← mul_assoc,
      mul_inv_self (ne_zero_of_pos (omegaSectorCylinderWeight_pos q hq (TreeN.succ (k + n)))), one_mul,
      ← mul_assoc, omegaSectorCylinderWeight_step_right q hq, omegaCylinderIncrement_shellEnergy, ih]
    unfold omegaEnergyOn
    rw [sumL_appL]

def omegaSectorCylinderTraceDifferenceEnergy (q : TreeN) (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (n k : TreeN) : QStar :=
  omegaSectorCylinderWeight q (k + n) * omegaWordLevelSum q (k + n)
    (fun w => omegaSectorWindowDifference q axis root U k w * omegaSectorWindowDifference q axis root U k w)

theorem omegaSectorCylinderTraceDifference_window_bound (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (n k : TreeN) :
    omegaSectorCylinderTraceDifferenceEnergy q axis root U n k ≤
      omegaSectorWindowWeight q n k * omegaEnergyOn axis U (omegaSectorWindowEdges q axis root n k) := by
  have h := omegaCylinderLevelSum_le q (k + n)
    (fun w => omegaSectorWindowDifference q axis root U k w * omegaSectorWindowDifference q axis root U k w)
    (fun w => omegaSectorWindowWeight q n k * omegaSectorWindowPathCost q axis root U n k w)
    (omegaSectorWindowPath_bound q hq axis root U n k)
  rw [omegaWordLevelSum_mul_left] at h
  have hh := mul_le_mul_of_nonneg_left (omegaSectorCylinderWeight_nonneg q hq (k + n)) h
  rw [mul_left_comm, omegaSectorWindowPathCost_average q hq] at hh
  exact hh

theorem omegaSectorCylinderTraceDifference_energy_bound (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (M : QStar) (hM : omegaEnergyBound axis U M) (n k : TreeN) :
    omegaSectorCylinderTraceDifferenceEnergy q axis root U n k ≤ omegaSectorWindowWeight q n k * M :=
  le_trans (omegaSectorCylinderTraceDifference_window_bound q hq axis root U n k)
    (mul_le_mul_of_nonneg_left (omegaSectorWindowWeight_nonneg q hq n k)
      (hM _ (omegaSectorWindowEdges_nodup q axis root n k)))

theorem omegaSectorWindowWeight_bound (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) < natCast q + -𝟙) (n k : TreeN) :
    omegaSectorWindowWeight q n k ≤ omegaSectorCylinderWeight q n * inv (natCast q + -𝟙) := by
  apply le_mul_inv_of_mul_le hp
  rw [mul_comm]
  have h := le_add_of_nonneg_right (x := (natCast q + -𝟙) * omegaSectorWindowWeight q n k)
    (omegaSectorCylinderWeight_nonneg q hq (k + n))
  rw [omegaSectorWindowWeight_exact q hq] at h
  exact h

theorem omegaSectorCylinderTraceDifference_geometric_bound (q : TreeN)
    (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) < natCast q + -𝟙)
    (axis : TreeN) (root : OmegaNode axis) (U : OmegaNode axis → QStar) (M : QStar)
    (hM : omegaEnergyBound axis U M) (h0 : 𝟘 ≤ M) (n k : TreeN) :
    omegaSectorCylinderTraceDifferenceEnergy q axis root U n k ≤
      (omegaSectorCylinderWeight q n * inv (natCast q + -𝟙)) * M :=
  le_trans (omegaSectorCylinderTraceDifference_energy_bound q hq axis root U M hM n k)
    (mul_le_mul_of_nonneg_right h0 (omegaSectorWindowWeight_bound q hq hp n k))

end Rootless
end LocalStar
