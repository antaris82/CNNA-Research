import Phase3_0252.CRbb48f6c0WeightedPair

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.FeedbackLaw CNNA.WeightedPair

namespace CNNA.PairSpectrum

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "P" => r240Powers
local notation "E" => r173RotationOne
local notation "ρ" => r173RotationNorm
local notation "ι" => r173RotationInv
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable (b : TreeN)
local notation "a" => cl104A b
local notation "q" => cl104Beta b
local notation "r" => nativeOutletSurvival b

theorem shrink : 𝟘 < r*r ∧ r*r < 𝟙 := by
    obtain ⟨hp,hl⟩ := native_outlet_survival_interval b
    have hh := TreeR.mul_lt_mul_of_pos_left hp hl
    rw [mul_one] at hh
    exact ⟨TreeR.mul_pos hp hp, TreeR.lt_trans hh hl⟩

theorem same_length (hand d : Bool) :
    ρ (mode hand (shape b d)) = q*q+(a*q)*(a*q) := by
    cases hand <;> cases d <;>
      simp only [mode,shape,r173RotationNorm,r173RotationInv,neg_mul,mul_neg,neg_neg,
          Bool.false_eq_true,ite_false,ite_true]
    all_goals first | rfl | exact add_comm _ _

theorem shape_pos : 𝟘 < q*q+(a*q)*(a*q) := by
    have hq : (𝟘 : F) < q*q := by
        rw [cl104_beta_sq_rational,← ofQ_zero]
        exact TreeR.ofQ_lt_ofQ (cl104_beta_sq_pos b)
    have h := TreeR.add_lt_add_right ((a*q)*(a*q)) hq
    rw [zero_add] at h
    exact TreeR.lt_of_le_of_lt (c109_mul_self_nonneg _) h

theorem norm_cancel (v w : C) (h : cadd v w = czero) : ρ v = ρ w := by
    have h₁ : v.1 + w.1 = 𝟘 := congrArg Prod.fst h
    have h₂ : v.2 + w.2 = 𝟘 := congrArg Prod.snd h
    unfold r173RotationNorm
    rw [add_eq_zero_iff_eq_neg h₁,add_eq_zero_iff_eq_neg h₂,neg_mul_neg,neg_mul_neg]

theorem ratio_norm (z : C) (hz : r173RotationUnit z) : ρ (ratio b z) = r*r := by
    change ρ (M (creal r) z) = _
    rw [r173Rotation_norm_mul,hz,mul_one]
    change r*r+𝟘*𝟘 = _
    rw [mul_zero,add_zero]

theorem numerator_ne (z : C) (hz : r173RotationUnit z) (hand d e : Bool) :
    numer b z hand d e ≠ czero := by
    intro he
    have h := norm_cancel (mode hand (shape b d)) (M (ratio b z) (mode hand (shape b e))) he
    rw [r173Rotation_norm_mul,ratio_norm b z hz,same_length,same_length] at h
    have hh := TreeR.mul_lt_mul_of_pos_left (shape_pos b) (shrink b).2
    rw [mul_one,mul_comm _ (r*r),← h] at hh
    exact TreeR.lt_irrefl _ hh

theorem ratio_sq (z : C) : csq (ratio b z) = M (creal (r*r)) (csq z) := by
    change M (M (creal r) z) (M (creal r) z) = _
    rw [r173Rotation_mul_assoc,← r173Rotation_mul_assoc z,
        r173Rotation_mul_comm z (creal r),r173Rotation_mul_assoc (creal r) z,
        ← r173Rotation_mul_assoc,← creal_mul]
    rfl

theorem tail (z : C) (hz : r173RotationUnit z) :
    CConverges (P (csq (ratio b z))) czero := by
    let f := fun i => creal (cl104Pow r i)
    let g := fun i => P z i
    have hf : CConverges f czero := ⟨fixed_tail_limit b,omegaRealConverges_constant 𝟘⟩
    have hg := cconverges_bounded_mul_zero f g hf
        (fun i => unit_coord_bounds _ (power_unit _ hz i))
    have he : P (ratio b z) = (fun i => M (f i) (g i)) := by
        funext i
        change P (M (creal r) z) i = _
        rw [power_mul,power_real]
    rw [← he] at hg
    have hw := cconv_prod _ _ _ _ hg hg
    rw [cmul_zero] at hw
    have hw' : P (csq (ratio b z)) = (fun i => M (P (ratio b z) i) (P (ratio b z) i)) :=
        funext (power_mul _ _)
    rw [hw']
    exact hw

theorem convergent_inverse (z : C) (hz : r173RotationUnit z) :
    ∃ I, M I (momentDenominator (r*r) z) = E ∧
        CConverges (sumPower (csq (ratio b z))) I := by
    obtain ⟨d,hd⟩ := moment_inverse (r*r) z (TreeR.le_of_lt (shrink b).1) (shrink b).2 hz
    let I := M (creal d) (ι (momentDenominator (r*r) z))
    have hI : M I (momentDenominator (r*r) z) = E := denominator_inverse _ _ _ hd
    refine ⟨I,hI,?_⟩
    have h := cconverges_const_mul I _ _ (cconv_one_minus _ (tail b z hz))
    rw [r173Rotation_mul_one] at h
    have he : (fun n => M I (csub E (P (csq (ratio b z)) n))) = sumPower (csq (ratio b z)) := by
        funext n
        rw [← geometric_prefix,← r173Rotation_mul_assoc,ratio_sq]
        change M (M I (momentDenominator (r*r) z)) _ = _
        rw [hI,r173Rotation_mul_comm,r173Rotation_mul_one]
    rw [he] at h
    exact h

theorem every_frequency (p : N) (c : Ports) (z : C) (hz : r173RotationUnit z)
    (hand weak first : Bool) :
    ∃ L, CConverges (finite p c b z hand weak first) L ∧ L ≠ czero ∧
        M (momentDenominator (r*r) z) L = numer b z hand first (follow weak first) := by
    obtain ⟨I,hI,hi⟩ := convergent_inverse b z hz
    let num := numer b z hand first (follow weak first)
    have hs : M (momentDenominator (r*r) z) (M num I) = num := by
        rw [r173Rotation_mul_comm,r173Rotation_mul_assoc,hI,r173Rotation_mul_one]
    refine ⟨M num I,?_,?_,hs⟩
    · rw [funext (factor p c b z hand weak first)]
      exact cconverges_const_mul num _ _ hi
    · intro he
      rw [he,cmul_zero] at hs
      exact numerator_ne b z hz _ _ _ hs.symm

end CNNA.PairSpectrum
