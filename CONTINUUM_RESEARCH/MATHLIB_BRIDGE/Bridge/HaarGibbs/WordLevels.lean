import Bridge.InverseHaar.InverseHaarNativeBinding
import Rootless_Global.G698HaarCriticalCounting
import Mathlib.Data.Fintype.BigOperators
-- CL-88 (claim 5b78e35e672546bba3481a202c2d72ca): accepted candidate WordLevels.lean, body verbatim; integrated as comparison module Bridge.HaarGibbs.WordLevels.
-- No import line was renamed; all other lines are unchanged.

namespace CNNAComparison.HaarGibbs

open LocalStar LocalStar.Rootless CNNAComparison.InverseHaar Function

noncomputable section

abbrev WordIndex (q : ℕ) := List (Fin q) × Fin (q-1)
def level (q : ℕ) (i : WordIndex q) : ℕ := i.1.length

private def levelProduct (q n : ℕ) :
    {i : WordIndex q // level q i = n} ≃ List.Vector (Fin q) n × Fin (q-1) where
  toFun i := (⟨i.val.1,i.property⟩,i.val.2)
  invFun v := ⟨(v.1.val,v.2),v.1.property⟩
  left_inv := fun _ => rfl
  right_inv := fun v => by rcases v with ⟨⟨w,hw⟩,j⟩; rfl

private def levelPort (q n : ℕ) :
    {i : WordIndex q // level q i = n} ≃ Fin ((q-1)*q^n) :=
  (levelProduct q n).trans (Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,card_vector,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,Nat.mul_comm]))

def wordPort (q : ℕ) : Mode q ≃ WordIndex q :=
  (Equiv.sigmaCongrRight (fun n => (levelPort q n).symm)).trans (Equiv.sigmaFiberEquiv (level q))

theorem word_port_level (q : ℕ) (i : Mode q) : level q (wordPort q i) = i.1 :=
  ((levelPort q i.1).symm i.2).property

theorem finite_word_level_card (q n : ℕ) :
    Fintype.card (List.Vector (Fin q) n × Fin (q-1)) = (q-1)*q^n := by
  rw [Fintype.card_prod,card_vector,Fintype.card_fin,Fintype.card_fin,Nat.mul_comm]

theorem native_rate_eq_word_level_card (b n : TreeN) (hb : TreeN.PathLT TreeN.zero b) :
    rationalValue (omegaHaarEnergyRate (TreeN.succ b) n) =
    (Fintype.card (List.Vector (Fin (count (TreeN.succ b))) (count n) ×
      Fin (count (TreeN.succ b)-1)) : ℝ) := by
  have hp : 0 < count b := by
    cases b with
    | nil => cases hb
    | cons c b => change 0 < count b+1; omega
  rw [native_rate,finite_word_level_card,eig,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (by
    change 1 ≤ count b+1
    omega),Nat.cast_one]

theorem native_multiplicity_eq_word_level_card (b n : TreeN) (hb : TreeN.PathLT TreeN.zero b) :
    rationalValue (r181HaarMultiplicity b n) =
    (Fintype.card (List.Vector (Fin (count (TreeN.succ b))) (count n) ×
      Fin (count (TreeN.succ b)-1)) : ℝ) := by
  rw [r181HaarMultiplicity_rate,native_rate_eq_word_level_card b n hb]

theorem native_critical_total_eq (b n : TreeN) :
    rationalValue (r182CountingTotal b n) = (count (TreeN.succ b) : ℝ)^(count n+1) := by
  rw [r182CountingTotal_closed,native_level_count]
  rfl

theorem native_critical_inverse_level (q : ℕ) (hq : 1 < q) (n : ℕ) :
    (↑((q-1)*q^n : ℕ) : ℝ) * (eig (q : ℝ) n)⁻¹ = 1 := by
  have hqr : (1 : ℝ) < q := by exact_mod_cast hq
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hq.le,Nat.cast_one,← eig]
  exact mul_inv_cancel₀ (ne_of_gt (eig_pos hqr _))

end

end CNNAComparison.HaarGibbs
