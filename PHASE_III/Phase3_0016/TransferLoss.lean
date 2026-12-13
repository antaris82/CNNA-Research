import Phase3_0016.TransferBounds
import Foundation.RealListSums
import LocalStar.ZornCoord
import Rootless_Global.G0j40PinnedRealEnergyAlgebra

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId Zorn

local notation "S" => SComplex.sumRL

def p3pDoubleSum (I K : List TreeN) (f : TreeN → TreeN → TreeR QStar) : TreeR QStar :=
  S I (fun i => S K (f i))

theorem p3p_double_add (I K : List TreeN) (f g : TreeN → TreeN → TreeR QStar) :
    p3pDoubleSum I K (fun i j => f i j + g i j) = p3pDoubleSum I K f + p3pDoubleSum I K g := by
  unfold p3pDoubleSum
  rw [← SComplex.sumRL_add]
  apply SComplex.sumRL_congr
  intro i hi
  exact SComplex.sumRL_add (f i) (g i) K

theorem p3p_double_left (I K : List TreeN) (a : TreeN → TreeR QStar) (f : TreeN → TreeN → TreeR QStar) :
    p3pDoubleSum I K (fun i j => a i * f i j) = S I (fun i => a i * S K (f i)) := by
  unfold p3pDoubleSum
  apply SComplex.sumRL_congr
  intro i hi
  exact SComplex.sumRL_mul_left (a i) (f i) K

theorem p3p_double_transpose (I K : List TreeN) (f : TreeN → TreeN → TreeR QStar) :
    p3pDoubleSum I K f = p3pDoubleSum K I (fun j i => f i j) := SComplex.sumRL_swap f K I

private theorem p3p_gap_cert : polyCheck
    ((((PE.var i0 + -(PE.var i1))*(PE.var i0 + -(PE.var i1)))*PE.var i2) +
      (((PE.var i0*PE.var i1)*PE.var i2)+((PE.var i0*PE.var i1)*PE.var i2)))
    (((PE.var i0*PE.var i0)*PE.var i2)+((PE.var i1*PE.var i1)*PE.var i2)) = true := by decide +kernel

theorem p3p_gap_term (a b t : TreeR QStar) :
    ((a + -b)*(a + -b))*t + ((a*b)*t+(a*b)*t) = (a*a)*t+(b*b)*t :=
  polyCheck_sound (ρ := lookup [a,b,t]) p3p_gap_cert

section
variable (I : List TreeN) (d : TreeN → TreeR QStar) (t : TreeN → TreeN → TreeR QStar)

def p3pWeightedMass : TreeR QStar := S I (fun i => (d i*d i)*S I (t i))

def p3pWeightSquare : TreeR QStar := S I (fun i => d i*d i)

def p3pWeightedScore : TreeR QStar := p3pDoubleSum I I (fun i j => (d i*d j)*t i j)

def p3pCommutatorEnergy : TreeR QStar := p3pDoubleSum I I (fun i j => ((d i + -d j)*(d i + -d j))*t i j)

def p3pLeakage : TreeR QStar := S I (fun i => (d i*d i)*(𝟙 + -S I (t i)))

theorem p3p_loss_identity (hs : ∀ i j, t i j = t j i) :
    p3pCommutatorEnergy I d t + (p3pWeightedScore I d t + p3pWeightedScore I d t) =
      p3pWeightedMass I d t + p3pWeightedMass I d t := by
  unfold p3pCommutatorEnergy p3pWeightedScore p3pWeightedMass
  rw [← p3p_double_add,← p3p_double_add]
  calc
    _ = p3pDoubleSum I I (fun i j => (d i*d i)*t i j + (d j*d j)*t i j) := by
      unfold p3pDoubleSum
      apply SComplex.sumRL_congr
      intro i hi
      apply SComplex.sumRL_congr
      intro j hj
      exact p3p_gap_term (d i) (d j) (t i j)
    _ = p3pDoubleSum I I (fun i j => (d i*d i)*t i j) + p3pDoubleSum I I (fun i j => (d i*d i)*t i j) := by
      rw [p3p_double_add]
      apply congrArg (fun z => p3pDoubleSum I I (fun i j => (d i*d i)*t i j) + z)
      rw [p3p_double_transpose I I (fun i j => (d j*d j)*t i j)]
      unfold p3pDoubleSum
      apply SComplex.sumRL_congr
      intro i hi
      apply SComplex.sumRL_congr
      intro j hj
      dsimp only; rw [hs j i]
    _ = _ := by rw [p3p_double_left]

theorem p3p_leakage_balance : p3pWeightedMass I d t + p3pLeakage I d t = p3pWeightSquare I d := by
  unfold p3pWeightedMass p3pLeakage p3pWeightSquare
  rw [← SComplex.sumRL_add]
  apply SComplex.sumRL_congr
  intro i hi
  rw [← left_distrib,add_comm (S I (t i)) (𝟙 + -S I (t i)),LocalStar.sub_add_cancel',mul_one]

theorem p3p_loss_with_leakage (hs : ∀ i j, t i j = t j i) :
    (p3pCommutatorEnergy I d t + (p3pWeightedScore I d t + p3pWeightedScore I d t)) +
      (p3pLeakage I d t + p3pLeakage I d t) = p3pWeightSquare I d + p3pWeightSquare I d := by
  rw [p3p_loss_identity I d t hs,add_add_add_comm,p3p_leakage_balance]

theorem p3p_leakage_nonneg (ht : ∀ i, S I (t i) ≤ 𝟙) : 𝟘 ≤ p3pLeakage I d t := by
  unfold p3pLeakage
  apply SComplex.sumRL_nonneg
  intro i hi
  have h := TreeR.add_le_add_right (-S I (t i)) (ht i)
  rw [add_neg_cancel] at h
  have hm := TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg (d i)) h
  rw [mul_zero] at hm
  exact hm

end

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "d" => (fun i => TreeR.ofQ (p3fIncrementQ b (x::ρ) i))
local notation "t" => p3pTransfer o b x ρ

theorem p3p_actual_weighted_score (I : List TreeN) (T : V → V) :
    p3pWeightedScore I d (t T) = p3oPairWeightedScore o b x ρ I T := by
  unfold p3pWeightedScore p3pDoubleSum p3oPairWeightedScore
  apply SComplex.sumRL_congr
  intro i hi
  apply SComplex.sumRL_congr
  intro j hj
  unfold p3oRawWeight p3pTransfer
  rw [TreeR.ofQ_mul]

theorem p3p_actual_loss_identity (I : List TreeN) (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B)) :
    (p3pCommutatorEnergy I d (t T) +
      (p3oPairWeightedScore o b x ρ I T + p3oPairWeightedScore o b x ρ I T)) +
      (p3pLeakage I d (t T) + p3pLeakage I d (t T)) = p3pWeightSquare I d + p3pWeightSquare I d := by
  rw [← p3p_actual_weighted_score o b x ρ I T]
  exact p3p_loss_with_leakage I d (t T) (p3p_transfer_symm o b x ρ T hs)

theorem p3p_actual_leakage_nonneg (I : List TreeN) (hI : NodupL I) (T : V → V)
    (hi : ∀ A, E (T A) (T A) ≤ E A A) : 𝟘 ≤ p3pLeakage I d (t T) :=
  p3p_leakage_nonneg I d (t T) (p3p_transfer_column_bound o b x ρ T hi I hI)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3pDoubleSum
#print axioms LocalStar.Rootless.p3p_double_add
#print axioms LocalStar.Rootless.p3p_double_left
#print axioms LocalStar.Rootless.p3p_double_transpose
#print axioms LocalStar.Rootless.p3p_gap_term
#print axioms LocalStar.Rootless.p3pWeightedMass
#print axioms LocalStar.Rootless.p3pWeightSquare
#print axioms LocalStar.Rootless.p3pWeightedScore
#print axioms LocalStar.Rootless.p3pCommutatorEnergy
#print axioms LocalStar.Rootless.p3pLeakage
#print axioms LocalStar.Rootless.p3p_loss_identity
#print axioms LocalStar.Rootless.p3p_leakage_balance
#print axioms LocalStar.Rootless.p3p_loss_with_leakage
#print axioms LocalStar.Rootless.p3p_leakage_nonneg
#print axioms LocalStar.Rootless.p3p_actual_weighted_score
#print axioms LocalStar.Rootless.p3p_actual_loss_identity
#print axioms LocalStar.Rootless.p3p_actual_leakage_nonneg
