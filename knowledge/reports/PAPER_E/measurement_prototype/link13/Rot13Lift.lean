import Rot13Port

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEPrototype CNNA.PaperETemporal CNNA.PaperEScreen CNNA.NullScreen
open LocalStar.Rootless.PortBridge LocalStar.Rootless.RegisterExistingComplex
namespace CNNA.PaperERotor

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord
local notation "V" => R175Coordinates
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "I" => r173RotationInv
local notation "O" => ffFoilAdjacentCoord o
local notation "A" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "B" => ffRecordForeign apparatus u
local notation "G" => ffDRPRecordGain apparatus u
local notation "P" => omegaHaarCompletion_pair
local notation "U" => omegaHaarCompletion_responseStep
local notation "W" => omegaHaarCompletion_responseIterate
local notation "R" => ffFoilAdjacentNormalizer o

set_option maxHeartbeats 850000
set_option maxRecDepth 8192

open CNNA.PaperFNativeBinary
local notation "T" => r162SqrtSevenReal
local notation "L" => ofQ (ffGapAdjacent o)

def root := r84C_sqrtR L
def halfTurn : C := (root,root*T)

theorem root_sq : root*root = L := by
  apply r84C_sqrtR_square
  rw [binary_lambda,← ofQ_zero]
  exact ofQ_le_ofQ (TOField.le_of_lt (eps_pos _))

theorem lambda_double : L + L = ofQ quarterQ := by
  rw [binary_lambda,← ofQ_add,eps_succ_add]
  rfl

theorem root_unit : r173RotationUnit halfTurn := by
  have he (x : QStar) : x + x*r162SevenQ =
      ((x+x)+(x+x))+((x+x)+(x+x)) := by
    let a := PE.var o
    let j := PE.one
    unfold r162SevenQ r162ThreeQ
    exact polyCheck_sound (lookup [x]) (show polyCheck
      (a+a*((j+j+j)*(j+j+j)+ -(j+j))) (((a+a)+(a+a))+((a+a)+(a+a))) = true
      from by decide +kernel)
  change root*root + root*T*(root*T) = 𝟙
  rw [mul_mul_mul_comm root T root T,root_sq,r162SqrtSevenReal_square,
    ← ofQ_mul,← ofQ_add,he,binary_lambda,eps_succ_add,eps_succ_add]
  change ofQ (halfQ + halfQ) = 𝟙
  rw [half_double,ofQ_one]

/-- The selected half-angle uses the existing adjacent foil weight, not a fitted angle. -/
theorem square_root : M halfTurn halfTurn = O := by
  have he : root*root + root*T*(root*T) = 𝟙 := root_unit
  refine Prod.ext ?_ ?_
  · change root*root + -(root*T*(root*T)) = O.1
    rw [binary_first,phaseC,ofQ_neg]
    have h : root*root + root*root = ofQ quarterQ := by rw [root_sq,lambda_double]
    have h1 : ofQ quarterQ + ofQ threeQuarterQ = 𝟙 := by rw [← ofQ_add,quarter_complement,ofQ_one]
    rw [← h,add_assoc] at h1
    rw [add_left_cancel (he.trans h1.symm),neg_add,← add_assoc,add_neg_cancel,zero_add]
  · change root*T*root + root*(root*T) = O.2
    rw [mul_comm (root*T) root,← mul_assoc,root_sq,← right_distrib,lambda_double,binary_second apparatus.out]

/-- Opposite orientations of the representative have the same square. -/
theorem sign_square (d : C) : M (-d.1,-d.2) (-d.1,-d.2) = M d d := by
  simp only [r173RotationMul,neg_mul,mul_neg,neg_neg]

private theorem split_sign (x : F) (h : x*x = 𝟙) : x = 𝟙 ∨ x = -𝟙 := by
  have hn := TreeR.add_lt_add_right (-(𝟙:F)) TreeR.zero_lt_one
  rw [zero_add,add_neg_cancel] at hn
  have hv : (x + -𝟙)*(x+𝟙) = 𝟘 := by
    rw [right_distrib,neg_mul,one_mul,left_distrib,mul_one,h,neg_add,
      add_assoc,← add_assoc x,add_neg_cancel,zero_add,add_neg_cancel]
  rcases TreeR.apart_cotrans x (Or.inl (TreeR.lt_trans hn TreeR.zero_lt_one) :
      RApart (-(𝟙:F)) 𝟙) with he|he
  · have hh : x+𝟙 ≠ 𝟘 := by
      intro hk
      apply TreeR.ne_of_apart he
      symm
      apply eq_of_add_neg_eq_zero
      rwa [neg_neg]
    exact Or.inl (eq_of_add_neg_eq_zero
      (TreeR.eq_zero_of_mul_eq_zero_of_ne hh ((mul_comm _ _).trans hv)))
  · have hh : x + -𝟙 ≠ 𝟘 := fun hk => TreeR.ne_of_apart he (eq_of_add_neg_eq_zero hk)
    right
    apply eq_of_add_neg_eq_zero
    rw [neg_neg]
    exact TreeR.eq_zero_of_mul_eq_zero_of_ne hh hv

private theorem kernel (v : C) (hv : r173RotationUnit v) (hh : M v v = r173RotationOne) :
    v = r173RotationOne ∨ v = (-𝟙,𝟘) := by
  have e := congrArg (fun x => M x (I v)) hh
  change M (M v v) (I v) = M r173RotationOne (I v) at e
  rw [r173Rotation_mul_assoc,r173Rotation_mul_inv _ hv,r173Rotation_mul_one,
    r173Rotation_mul_comm,r173Rotation_mul_one] at e
  have e2 := r166Real_eq_neg_zero v.2 (congrArg Prod.snd e)
  change v.1*v.1+v.2*v.2 = 𝟙 at hv
  rw [e2,zero_mul,add_zero] at hv
  rcases split_sign v.1 hv with h|h
  · exact Or.inl (Prod.ext h e2)
  exact Or.inr (Prod.ext h e2)

/-- The only ambiguity among unit representatives is the central sign. -/
theorem square_fibre (v w : C) (hv : r173RotationUnit v) (hw : r173RotationUnit w) :
    M v v = M w w ↔ v = w ∨ v = (-w.1,-w.2) := by
  constructor
  · intro h
    have comp (a b : C) : M (M a b) (M a b) = M (M a a) (M b b) := by
      rw [← r173Rotation_mul_assoc,r173Rotation_mul_assoc a b a,r173Rotation_mul_comm b a,
        ← r173Rotation_mul_assoc a a b,r173Rotation_mul_assoc (M a a)]
    have hk : M (M v (I w)) (M v (I w)) = r173RotationOne := by
      rw [comp,h,← comp,r173Rotation_mul_inv w hw,r173Rotation_mul_one]
    have back : M (M v (I w)) w = v := by
      rw [r173Rotation_mul_assoc,r173Rotation_mul_comm (I w),r173Rotation_mul_inv w hw,
        r173Rotation_mul_one]
    rcases kernel _ (r173Rotation_mul_unit _ _ hv (r173Rotation_inv_unit w hw)) hk with he|he
    · rw [he,r173Rotation_mul_comm,r173Rotation_mul_one] at back
      exact Or.inl back.symm
    rw [he] at back
    right
    rw [← back]
    simp only [r173RotationMul,neg_mul,one_mul,zero_mul,neg_zero,add_zero,zero_add]
  rintro (rfl|rfl)
  · rfl
  exact sign_square _

end CNNA.PaperERotor
