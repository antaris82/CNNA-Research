import Rootless_Global.G57TheveninParallelProfiles

open CSR CRing TField ListOps

namespace LocalStar.Rootless

private theorem parallelCrossTerm (C D a b : QStar) (ha : a ≠ 𝟘) (hb : b ≠ 𝟘) :
    (C * inv a) * (D * inv b) * (b + -a) = (C * D) * (inv a + -inv b) := by
    have hf : (C * inv a) * (D * inv b) = (C * D) * (inv a * inv b) := by
        rw [← mul_assoc, mul_right_comm C (inv a) D, mul_assoc (C * D)]
    have hb' : (inv a * inv b) * b = inv a := by
        rw [mul_assoc, LocalStar.inv_mul_self hb, mul_one]
    have ha' : (inv a * inv b) * a = inv b := by
        rw [mul_comm (inv a) (inv b), mul_assoc, LocalStar.inv_mul_self ha, mul_one]
    rw [hf, mul_assoc, left_distrib, mul_neg, hb', ha']

theorem cnnaParallelErrorIdentity {α : Type} (L : List α) (R S : α → QStar)
    (C D : QStar) (hC : C ≠ 𝟘) (hD : D ≠ 𝟘)
    (hR : ∀ i, InL i L → R i ≠ 𝟘) (hS : ∀ i, InL i L → S i ≠ 𝟘)
    (hCR : sumL L (fun i => inv (R i)) = inv C)
    (hDS : sumL L (fun i => inv (S i)) = inv D) :
    D + -C = sumL L (fun i => (C * inv (R i)) * (D * inv (S i)) * (S i + -R i)) := by
    calc
        D + -C = (C * inv C) * (D * inv D) * (D + -C) := by
            rw [TField.mul_inv_cancel' hC, TField.mul_inv_cancel' hD, one_mul, one_mul]
        _ = (C * D) * (inv C + -inv D) := parallelCrossTerm C D C D hC hD
        _ = sumL L (fun i => (C * D) * (inv (R i) + -inv (S i))) := by
            rw [sumL_mul_left, sumL_add, sumL_neg, hCR, hDS]
        _ = sumL L (fun i => (C * inv (R i)) * (D * inv (S i)) * (S i + -R i)) :=
            sumL_congr (fun i hi => (parallelCrossTerm C D (R i) (S i) (hR i hi) (hS i hi)).symm)

def cnnaParallelResistance {α : Type} (L : List α) (R : α → QStar) : QStar :=
    inv (omegaWeightedTotal L (fun i => inv (R i)))

private theorem doubleInv (a : QStar) (ha : a ≠ 𝟘) : inv (inv a) = a := by
    apply TField.mul_left_cancel' (TOField.inv_ne_zero ha)
    rw [TField.mul_inv_cancel' (TOField.inv_ne_zero ha), TField.inv_mul_cancel' ha]

theorem cnnaParallelErrorPositive {α : Type} (L : List α) (R S : α → QStar)
    (i : α) (hi : InL i L)
    (hR : ∀ j, InL j L → 𝟘 < R j) (hS : ∀ j, InL j L → 𝟘 < S j) :
    let C := cnnaParallelResistance L R
    let D := cnnaParallelResistance L S
    D + -C = sumL L (fun j => (C * inv (R j)) * (D * inv (S j)) * (S j + -R j)) := by
    dsimp only
    have hpos (U : α → QStar) (hU : ∀ j, InL j L → 𝟘 < U j) :
        𝟘 < omegaWeightedTotal L (fun j => inv (U j)) :=
        omegaWeightedTotal_pos L _ (fun j hj => TOField.le_of_lt (TOField.inv_pos (hU j hj)))
            i hi (TOField.inv_pos (hU i hi))
    have hA := ne_zero_of_pos (hpos R hR)
    have hB := ne_zero_of_pos (hpos S hS)
    exact cnnaParallelErrorIdentity L R S _ _
        (TOField.inv_ne_zero hA) (TOField.inv_ne_zero hB)
        (fun j hj => ne_zero_of_pos (hR j hj))
        (fun j hj => ne_zero_of_pos (hS j hj))
        (doubleInv _ hA).symm (doubleInv _ hB).symm

end LocalStar.Rootless

#print axioms LocalStar.Rootless.cnnaParallelErrorIdentity
#print axioms LocalStar.Rootless.cnnaParallelResistance
#print axioms LocalStar.Rootless.cnnaParallelErrorPositive
