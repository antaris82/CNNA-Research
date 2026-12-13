import Phase3_0016.TransferLoss
import Phase3_0016.CutSaturation
import Foundation.RealListSums
import TreeAnalysis.ApartnessStrength

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "S" => SComplex.sumRL

def p3pLayerScore (I : List TreeN) (g : TreeN → TreeR QStar) (H : TreeN → TreeN → TreeR QStar) : TreeR QStar :=
  p3pDoubleSum I I (fun i j => (g i*g j)*H i j)

theorem p3p_layer_bound (I : List TreeN) (g : TreeN → TreeR QStar) (H K : TreeN → TreeN → TreeR QStar)
    (hg : ∀ i, InL i I → 𝟘 ≤ g i) (h : ∀ i j, InL i I → InL j I → H i j ≤ K i j) :
    p3pLayerScore I g H ≤ p3pLayerScore I g K := by
  unfold p3pLayerScore p3pDoubleSum
  apply SComplex.sumRL_le
  intro i hi
  apply SComplex.sumRL_le
  intro j hj
  have hw := TreeR.mul_le_mul_of_nonneg_left (hg i hi) (hg j hj)
  rw [mul_zero] at hw
  exact TreeR.mul_le_mul_of_nonneg_left hw (h i j hi hj)

theorem p3p_layer_deficit (I : List TreeN) (g : TreeN → TreeR QStar) (H K : TreeN → TreeN → TreeR QStar) :
    p3pLayerScore I g H + p3pLayerScore I g (fun i j => K i j + -H i j) = p3pLayerScore I g K := by
  unfold p3pLayerScore
  rw [← p3p_double_add]
  unfold p3pDoubleSum
  apply SComplex.sumRL_congr
  intro i hi
  apply SComplex.sumRL_congr
  intro j hj
  dsimp only; rw [← left_distrib,add_comm (H i j) (K i j + -H i j),LocalStar.sub_add_cancel']

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3pLayerScore
#print axioms LocalStar.Rootless.p3p_layer_bound
#print axioms LocalStar.Rootless.p3p_layer_deficit
