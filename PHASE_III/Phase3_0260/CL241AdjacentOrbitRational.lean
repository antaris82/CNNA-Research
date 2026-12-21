import Phase3_0260.CL241AdjacentThreeSixWitness

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.AdjacentOrbitRational
open AdjacentNarrowSplit AdjacentChildPreparation AdjacentPreparedState AdjacentThreeSixWitness

local notation "o" => TreeN.zero
local notation "nx" => TreeN.succ
local notation "b" => (𝟙 + 𝟙 : QStar)
local notation "q" => (omegaNoteArity (nx TreeN.one))
local notation "m" => (omegaNoteArity (nx widthNine))

private theorem bne : b ≠ 𝟘 :=
  TField.natCast_succ_ne_zero (K := QStar) (nx o)

private theorem qne : q ≠ 𝟘 := omegaNoteArity_ne_zero _

set_option maxRecDepth 8192 in
private theorem mSquare : m = q * q :=
  @of_decide_eq_true _ (LocalStar.decEqK _ _) rfl

private theorem qMinus : q + -𝟙 = b := by
  change (𝟙 + b) + -𝟙 = b
  rw [add_comm (𝟙 : QStar) b,add_assoc,add_neg_cancel,add_zero]

private theorem bMinus : b + -𝟙 = (𝟙 : QStar) := by
  rw [add_assoc,add_neg_cancel,add_zero]

theorem initialWeightBinary :
    initialWeight o bfirst bfirst = inv b + -(𝟙 : QStar) := by
  unfold initialWeight
  change r249Amplitude o bfirst bfirst.idx * omegaSectorLevelDrop (nx o) o 𝟙 = _
  rw [r249_amp_selected,one_mul,omegaSectorLevelDrop_decay,one_mul,
    omegaNoteDecay_succ,omegaNoteDecay_zero]
  change inv b * 𝟙 + -𝟙 = inv b + -𝟙
  rw [mul_one]

def prepQ : QStar :=
  b * (𝟙 + -inv (r249P o)) * initialWeight o bfirst bfirst * inv (omegaNoteArity (nx o))

private theorem bInvComplement : (𝟙 : QStar) + -inv b = inv b := by
  apply mul_left_cancel' bne
  rw [left_distrib,mul_one,mul_neg,LocalStar.mul_inv_self bne,bMinus]

theorem prepQValue : prepQ = -(inv b * inv b) := by
  unfold prepQ
  rw [initialWeightBinary]
  change b * (𝟙 + -inv b) * (inv b + -𝟙) * inv b = _
  rw [bInvComplement,LocalStar.mul_inv_self bne,one_mul,← LocalStar.neg_sub_eq,
    bInvComplement,neg_mul]

theorem orbitDifferenceFactor : -(prepQ * (rate * b)) = inv q := by
  rw [prepQValue,neg_mul,neg_neg]
  have hr : rate = b * inv q := by
    change inv q + inv q = (𝟙 + 𝟙) * inv q
    rw [right_distrib,one_mul]
  rw [hr,mul_comm (b * inv q) b,← mul_assoc,← mul_assoc,
    mul_assoc (inv b),LocalStar.inv_mul_self bne,mul_one,LocalStar.inv_mul_self bne,one_mul]

private theorem inverseDifference :
    inv q + -inv m = b * (inv q * inv q) := by
  rw [mSquare,inv_mul_distrib qne qne]
  have h : inv q = q * (inv q * inv q) := by
    rw [← mul_assoc,LocalStar.mul_inv_self qne,one_mul]
  calc
    inv q + -(inv q * inv q) = q * (inv q * inv q) + -(inv q * inv q) :=
      congrArg (fun z => z + -(inv q * inv q)) h
    _ = (q + -𝟙) * (inv q * inv q) := by rw [right_distrib,neg_mul,one_mul]
    _ = _ := by rw [qMinus]

def freshValue : QStar := b * inv (q * (q * q))

theorem freshArithmetic :
    -(prepQ * (rate * b)) * (inv q + -inv m) = freshValue := by
  rw [orbitDifferenceFactor,inverseDifference,mul_left_comm]
  unfold freshValue
  rw [inv_mul_distrib qne (mul_ne_zero' qne qne),inv_mul_distrib qne qne]

end LocalStar.Rootless.AdjacentOrbitRational
