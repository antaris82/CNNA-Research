import Phase3_0253.CR5901637bMemoryWitness

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit CNNA.WeightedPair
namespace CNNA.OrbitPoisson

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "K" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "E" => r173RotationOne
local notation "P" => r240Powers
local notation "R" => r173RotationNorm
local notation "bar" => r173RotationInv
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable (b : TreeN)
local notation "r" => nativeOutletSurvival b

def sign (neg : Bool) (x : K) : K := if neg then -x else x

def denom (neg : Bool) (z : C) : K :=
    𝟙 + r*r + -(sign neg r*z.1 + sign neg r*z.1)

def Law (neg : Bool) (z : C) (v : K) : Prop :=
    denom b neg z * v = 𝟙 + -(r*r)

theorem inv_positive (x d : K) (hp : 𝟘 < x) (hi : x*d = 𝟙) : 𝟘 < d := by
    rcases TreeR.apart_of_mul_eq_one ((mul_comm d x).trans hi) with h | h
    · have hs := TreeR.mul_lt_mul_of_pos_left hp h
      rw [hi,mul_zero] at hs
      exact False.elim (TreeR.lt_irrefl _ (TreeR.lt_trans hs zero_lt_one))
    · exact h

theorem norm_diff (q : C) :
    R (csub E q) = 𝟙 + R q + -(q.1+q.1) := by
    change (𝟙 + -q.1)*(𝟙 + -q.1) + (𝟘 + -q.2)*(𝟘 + -q.2) =
        𝟙 + (q.1*q.1 + q.2*q.2) + -(q.1+q.1)
    rw [zero_add]
    let i := PE.var o
    let j := PE.var (s o)
    exact polyCheck_sound (lookup [q.1,q.2]) (show polyCheck
      ((PE.one + -i)*(PE.one + -i)+(-j)*(-j))
      (PE.one+(i*i+j*j) + -(i+i)) = true from by decide +kernel)

def phase (neg : Bool) (z : C) := if neg then cneg z else z

theorem phase_unit (neg : Bool) (z : C) (hz : r173RotationUnit z) :
    r173RotationUnit (phase neg z) := by
    cases neg
    · exact hz
    · change (-z.1)*(-z.1)+(-z.2)*(-z.2) = 𝟙
      rw [neg_mul_neg,neg_mul_neg]
      exact hz

theorem signed_ratio (neg : Bool) (z : C) :
    ratio b (phase neg z) = M (creal (sign neg r)) z := by
    change M (creal r) _ = _
    cases neg
    · rfl
    · rw [creal_scale,creal_scale]
      apply Prod.ext <;> change _ = _ <;>
          simp only [r179ComplexScale,sign,phase,cneg,ite_true,mul_neg,neg_mul]

theorem denom_norm (neg : Bool) (z : C) (hz : r173RotationUnit z) :
    R (csub E (ratio b (phase neg z))) = denom b neg z := by
    rw [norm_diff,PairSpectrum.ratio_norm b _ (phase_unit neg z hz),signed_ratio,creal_scale]
    rfl

theorem denom_positive (neg : Bool) (z : C) (hz : r173RotationUnit z) :
    𝟘 < denom b neg z := by
    let q := ratio b (phase neg z)
    have h := unit_coord_bounds _ (phase_unit neg z hz)
    obtain ⟨hp,hl⟩ := native_outlet_survival_interval b
    have hm := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hp) h.1
    rw [mul_one] at hm
    have hq : q.1 < 𝟙 := by
      change (M (creal r) _).1 < 𝟙
      rw [creal_scale]
      exact TreeR.lt_of_le_of_lt hm hl
    have hd := TreeR.add_lt_add_right (-q.1) hq
    rw [add_neg_cancel] at hd
    have he := TreeR.add_le_add_left ((𝟙 + -q.1)*(𝟙 + -q.1)) (omegaReal_square_nonneg (csub E q).2)
    rw [add_zero] at he
    rw [← denom_norm b neg z hz]
    exact TreeR.lt_of_lt_of_le (TreeR.mul_pos hd hd) he

theorem tail (neg : Bool) (z : C) (hz : r173RotationUnit z) :
    CConverges (P (ratio b (phase neg z))) czero := by
    let f := fun i => creal (cl104Pow r i)
    let g := fun i => P (phase neg z) i
    have hf : CConverges f czero := ⟨fixed_tail_limit b,omegaRealConverges_constant 𝟘⟩
    have hg := cconverges_bounded_mul_zero f g hf
        (fun i => unit_coord_bounds _ (power_unit _ (phase_unit neg z hz) i))
    have he : P (ratio b (phase neg z)) = (fun i => M (f i) (g i)) := by
        funext i
        change P (M (creal r) _) i = _
        rw [power_mul,power_real]
    rw [he]
    exact hg

def series (neg : Bool) (z : C) (n : TreeN) : K :=
    let x := (sumPower (ratio b (phase neg z)) n).1
    (x+x) + -𝟙

theorem series_limit (neg : Bool) (z : C) (hz : r173RotationUnit z) :
    ∃ v, ConvergesTo (series b neg z) v ∧ Law b neg z v ∧ 𝟘 < v := by
    let q := ratio b (phase neg z)
    let D := csub E q
    have hp := denom_positive b neg z hz
    obtain ⟨d,hd⟩ := TreeR.exists_inv_of_apart (Or.inr hp)
    let I := M (creal d) (bar D)
    have hi : M I D = E := by
      unfold I
      rw [r173Rotation_mul_assoc,r173Rotation_mul_comm (bar _),c106_mul_conj]
      change M (creal d) (creal (R (csub E (ratio b (phase neg z))))) = _
      rw [← creal_mul,denom_norm b neg z hz,mul_comm,hd]
      rfl
    have h := cconverges_const_mul I _ _ (cconv_one_minus _ (tail b neg z hz))
    rw [r173Rotation_mul_one] at h
    have he : (fun n => M I (csub E (P q n))) = sumPower q := by
      funext n
      rw [← geometric_prefix,← r173Rotation_mul_assoc,hi,r173Rotation_mul_comm,r173Rotation_mul_one]
    rw [show (fun n => M I (csub E (P (ratio b (phase neg z)) n))) = sumPower q from he] at h
    let v := I.1+I.1 + -𝟙
    have hv : Law b neg z v := by
      have ei : I.1 = d*(𝟙 + -(sign neg r*z.1)) := by
        unfold I D q
        rw [creal_scale,signed_ratio,creal_scale]
        rfl
      unfold Law v
      rw [ei,left_distrib,mul_neg,mul_one,left_distrib,← mul_assoc,hd,one_mul]
      unfold denom
      let i := PE.var o
      let j := PE.var (s o)
      exact polyCheck_sound (lookup [sign neg r*z.1,r]) (show polyCheck
        ((PE.one + -i) + (PE.one + -i) + -(PE.one + j*j + -(i+i)))
        (PE.one + -(j*j)) = true from by decide +kernel)
    refine ⟨v,TreeR.converges_add (TreeR.converges_add h.1 h.1) (omegaRealConverges_constant _),hv,?_⟩
    have hg := TreeR.add_lt_add_right (-(r*r)) (PairSpectrum.shrink b).2
    rw [add_neg_cancel] at hg
    have hm := TreeR.mul_pos (inv_positive _ _ hp hd) hg
    unfold Law at hv
    rw [← hv,← mul_assoc,mul_comm d _,hd,one_mul] at hm
    exact hm

end CNNA.OrbitPoisson
