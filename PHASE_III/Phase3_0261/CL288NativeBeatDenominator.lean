import Phase3_0250.CL160NativeSamplingMoment

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeSampling
namespace CNNA.PaperFBeatDenominator

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "U" => r173RotationOne
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "K" => omegaRealConverges_constant

theorem conv_mul {f g : TreeN → C} {a b : C} (hf : CConverges f a) (hg : CConverges g b) :
    CConverges (fun n => M (f n) (g n)) (M a b) :=
  ⟨TreeR.converges_add (TreeR.converges_mul hf.1 hg.1)
     (TreeR.converges_neg (TreeR.converges_mul hf.2 hg.2)),
    TreeR.converges_add (TreeR.converges_mul hf.2 hg.1) (TreeR.converges_mul hf.1 hg.2)⟩

theorem conv_sub {f g : TreeN → C} {a b : C} (hf : CConverges f a) (hg : CConverges g b) :
    CConverges (fun n => csub (f n) (g n)) (csub a b) :=
  ⟨TreeR.converges_add hf.1 (TreeR.converges_neg hg.1),
    TreeR.converges_add hf.2 (TreeR.converges_neg hg.2)⟩

theorem mul_sub (a b c : C) : M a (csub b c) = csub (M a b) (M a c) := by
  change M a (cadd b (cneg c)) = cadd (M a b) (cneg (M a c))
  rw [cmul_add,cmul_neg]

theorem sub_mul (a b c : C) : M (csub a b) c = csub (M a c) (M b c) := by
  rw [r173Rotation_mul_comm (csub a b),mul_sub,r173Rotation_mul_comm c a,r173Rotation_mul_comm c b]

theorem difference_of_squares (z : C) : M (csub z U) (cadd z U) = csub (csq z) U := by
  rw [sub_mul,cmul_add,r173Rotation_mul_comm U,r173Rotation_mul_one,r173Rotation_mul_one]
  apply Prod.ext
  · change ((csq z).1+z.1) + -(z.1+U.1) = _
    rw [neg_add,← add_assoc,add_assoc (csq z).1,add_neg_cancel,add_zero]
    rfl
  · change ((csq z).2+z.2) + -(z.2+U.2) = _
    rw [neg_add,← add_assoc,add_assoc (csq z).2,add_neg_cancel,add_zero]
    rfl

theorem denominator_split (r : F) (z : C) :
    momentDenominator r z =
      csub (M (creal (𝟙 + -r)) (csq z)) (M (csub z U) (cadd z U)) := by
  have he : creal (𝟙 + -r) = csub U (creal r) := by
    unfold csub c106Diff r173RotationOne creal
    rw [neg_zero,zero_add]
  rw [he,sub_mul,difference_of_squares,r173Rotation_mul_comm U,r173Rotation_mul_one]
  let w := M (creal r) (csq z)
  have hc (a b c : F) : (a + -b) + -(a + -c) = c + -b := by
    rw [neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add,add_comm]
  exact Prod.ext (hc (csq z).1 w.1 U.1).symm (hc (csq z).2 w.2 U.2).symm

theorem scaled_denominator_split (t r : F) (z : C) :
    M (creal t) (momentDenominator r z) =
      csub (M (creal (t*(𝟙 + -r))) (csq z))
        (M (M (creal t) (csub z U)) (cadd z U)) := by
  rw [denominator_split,mul_sub,← r173Rotation_mul_assoc,← creal_mul,← r173Rotation_mul_assoc]

theorem scaled_denominator_limit (z : TreeN → C) (hz : CConverges z U)
    (hs : CConverges (fun b => M (creal (scaleArity b)) (csub (z b) U)) (𝟘,ofQ fourQ)) :
    CConverges (fun b => M (creal (scaleArity b))
      (momentDenominator (nativeOutletSurvival b) (z b))) limitD := by
  have hA : CConverges (fun b => creal (scaleArity b*(𝟙 + -nativeOutletSurvival b)))
      (creal (ofQ sixteenQ)) := ⟨native_scaled_emission_limit,K 𝟘⟩
  have hB := conv_mul hz hz
  have hC := cconverges_add z (fun _ => U) U U hz ⟨K 𝟙,K 𝟘⟩
  have hD := conv_sub (conv_mul hA hB) (conv_mul hs hC)
  have val : csub (M (creal (ofQ sixteenQ)) (M U U))
      (M (𝟘, ofQ fourQ) (cadd U U)) = limitD := by
    rw [r173Rotation_mul_one,r173Rotation_mul_one]
    apply Prod.ext
    · change ofQ sixteenQ + -(𝟘*(𝟙+𝟙) + -(ofQ fourQ*(𝟘+𝟘))) = ofQ sixteenQ
      rw [zero_add,mul_zero,zero_mul,neg_zero,add_zero,neg_zero,add_zero]
    · change (𝟘 : F) + -(ofQ fourQ*(𝟙+𝟙) + 𝟘*(𝟘+𝟘)) = -ofQ eightQ
      rw [zero_mul,add_zero,zero_add,mul_comm,← ofQ_one,← ofQ_add,← ofQ_mul]
      rfl
  rw [val] at hD
  have hf : (fun b => M (creal (scaleArity b)) (momentDenominator (nativeOutletSurvival b) (z b))) =
      fun b => csub (M (creal (scaleArity b*(𝟙 + -nativeOutletSurvival b))) (csq (z b)))
        (M (M (creal (scaleArity b)) (csub (z b) U)) (cadd (z b) U)) :=
    funext (fun b => scaled_denominator_split _ _ _)
  rw [hf]
  exact hD

end CNNA.PaperFBeatDenominator
