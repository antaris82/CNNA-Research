import PhaseRows
import SeedBounds
import Calibration

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperELimit
open CNNA.PaperEPrototype CNNA.PaperETemporal
open LocalStar.Rootless.PortBridge
namespace CNNA.RadiativeBridge

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "two" => TreeN.two
local notation "three" => s two
local notation "h" => c109Half
local notation "nR" => (TreeR.natR : TreeN → F)
local notation "W" => acc true ideal
local notation "Y" => fun k => deposit true (turn ideal k)
local notation "η" => (ofQ earlyQ : F)
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

private theorem one_pos : (𝟘 : F) < 𝟙 := TreeR.zero_lt_one
private theorem half_lt : h < (𝟙 : F) := by
    rw [← halfR_agree,← ofQ_one]
    exact ofQ_lt_ofQ ff_ew_half_facts.2.2

private theorem add_lt_left (z : F) {a b : F} (hh : a < b) : z+a < z+b := by
    rw [add_comm z a,add_comm z b]
    exact TreeR.add_lt_add_right z hh

private theorem eta_lt : η < h := by
    let t : Q := 𝟙+𝟙
    let x : Q := t+𝟙
    let y : Q := t+t
    let L : Q := (x*x)*(x*x)
    let M : Q := (y*y)*(y*y)
    have ht : (𝟘:Q) < t := TOField.lt_trans TOField.zero_lt_one (TOField.lt_add_of_pos_right (x:=𝟙) TOField.zero_lt_one)
    have hx : 𝟘 < x := TOField.lt_trans ht (TOField.lt_add_of_pos_right (x:=t) TOField.zero_lt_one)
    have hxy : x < y := TOField.add_lt_add_left t (TOField.lt_add_of_pos_right (x:=𝟙) TOField.zero_lt_one)
    have hy : 𝟘 < y := TOField.lt_trans hx hxy
    have hsq : x*x < y*y := TOField.lt_trans (TOField.mul_lt_mul_of_pos_left hx hxy)
      (by rw [mul_comm x y]; exact TOField.mul_lt_mul_of_pos_left hy hxy)
    have hpow : L < M := TOField.lt_trans
      (TOField.mul_lt_mul_of_pos_left (TOField.mul_pos hx hx) hsq)
      (by rw [mul_comm (x*x) (y*y)]; exact TOField.mul_lt_mul_of_pos_left (TOField.mul_pos hy hy) hsq)
    have hpos : 𝟘 ≤ L+M := by
      have hn := TOField.add_le_add (mul_self_nonneg (x*x)) (mul_self_nonneg (y*y))
      rwa [zero_add] at hn
    have he : earlyQ < lateQ := by
      by_cases he : earlyQ < lateQ
      · exact he
      have hn := TOField.le_of_not_lt he
      have h' := TOField.mul_le_mul_of_nonneg_left hpos hn
      rw [splitQ_exact.2.1,splitQ_exact.2.2] at h'
      exact False.elim (TOField.not_lt_of_le h' hpow)
    have hh : earlyQ < halfQ := by
      by_cases he' : earlyQ < halfQ
      · exact he'
      have hn := TOField.le_of_not_lt he'
      have hu := TOField.add_lt_add_left earlyQ he
      rw [splitQ] at hu
      have hz : (halfQ+halfQ:Q) ≤ earlyQ+earlyQ := TOField.add_le_add hn hn
      rw [half_double] at hz
      exact False.elim (TOField.not_lt_of_le hz hu)
    rw [← halfR_agree]
    exact ofQ_lt_ofQ hh

private theorem eta_nonneg : (𝟘 : F) ≤ η := by
    rw [← ofQ_zero]
    exact ofQ_le_ofQ (TOField.le_of_lt splitQ_pos.1)

private theorem dep_bounds (k : TreeN) : 𝟘 ≤ Y k ∧ Y k ≤ 𝟙 := by
    have hb := bounds true ideal k
    rwa [ideal_unit] at hb

private theorem dose_bound (k : TreeN) : 𝟘 ≤ η*Y k ∧ η*Y k < h := by
    have hb := TreeR.mul_le_mul_of_nonneg_left eta_nonneg (dep_bounds k).2
    rw [mul_one] at hb
    exact ⟨r84C_mul_nonneg eta_nonneg (dep_bounds k).1,TreeR.lt_of_le_of_lt hb eta_lt⟩

private theorem acc_first : W u = h := by
    rw [ideal_history]
    change eval (qadd (qconst 𝟘) (feed true o)) = _
    rw [eval_add,eval_const,ofQ_zero,zero_add]
    change eval (counterWeight o) = _
    rw [initial_weights.2,eval_const,halfR_agree]

private theorem acc_two : W two = h + Y u := by
    change W u + Y u = _
    rw [acc_first]

private theorem acc_three : W three = W two + Y two := rfl

private theorem two_lower : (𝟙 : F) < W two := by
    rw [acc_two]
    change 𝟙 < h + deposit true (turn ideal u)
    rw [calibrated_deposit]
    change 𝟙 < h + eval (counterWeight u)
    unfold eval
    change 𝟙 < h + (ofQ halfQ + ofQ (counterWeight u).2 * r162SqrtSevenReal)
    rw [halfR_agree,← add_assoc,c109_half_double,counter_coefficients.1]
    have hp : 𝟘 < (ofQ (((𝟙:Q)+𝟙+𝟙)*(quarterQ*quarterQ)) : F) := by
      rw [← ofQ_zero]
      exact ofQ_lt_ofQ (TOField.mul_pos
        (TOField.lt_trans (TOField.lt_trans TOField.zero_lt_one (TOField.lt_add_of_pos_right (x:=(𝟙:Q)) TOField.zero_lt_one))
          (TOField.lt_add_of_pos_right (x:=(𝟙:Q)+𝟙) TOField.zero_lt_one))
        (TOField.mul_pos quarter_pos quarter_pos))
    have hh := add_lt_left 𝟙 (TreeR.mul_pos hp r162SqrtSevenReal_pos)
    rwa [add_zero] at hh

private theorem three_lower : (𝟙+𝟙 : F) < W three := by
    have ha := CNNA.PaperECalibration.SeedBounds.third_lt
    rw [halfR_agree] at ha
    have he := endpoints false ideal three
    rw [ideal_unit,mul_one] at he
    change acc false ideal three = halfMeasure three + CNNA.PaperECalibration.SeedBounds.shift three at he
    have hh : halfMeasure three = 𝟙+h := by
      rw [show three = s (s u) from rfl,half_next,half_next,halfMeasure,natR_one,one_mul,c109_half_double]
    rw [hh] at he
    have hb := add_lt_left (𝟙+h) ha
    rw [← he,add_assoc,add_neg_cancel,add_zero] at hb
    have ht := total_input ideal three
    rw [ideal_unit,mul_one,show nR three = (𝟙+𝟙)+𝟙 by
      rw [show three = (u+u)+u from rfl,natR_add,natR_add,natR_one]] at ht
    have hu := TreeR.add_lt_add_right (W three) hb
    rw [ht,add_comm (𝟙+𝟙 : F) 𝟙] at hu
    have hh' := TreeR.add_lt_add_right (-(𝟙:F)) hu
    rw [add_right_comm 𝟙 (𝟙+𝟙),add_right_comm 𝟙 (W three)] at hh'
    simp only [add_neg_cancel,zero_add] at hh'
    exact hh'

private theorem floor_of_bounds (i e : Bool) (k j : TreeN)
    (hl : nR j ≤ crossing ideal i e k) (hu : crossing ideal i e k < nR j + 𝟙) :
    (book i e k).1 = j := by
    let v := crossing ideal i e k
    let r := v + -nR j
    have hr : CNNA.LocalGate.Spec 𝟙 v j r := by
      refine ⟨?_,?_,?_⟩
      · rw [mul_one,add_left_comm,add_neg_cancel,add_zero]
      · have hh := TreeR.add_le_add_right (-nR j) hl
        rwa [add_neg_cancel] at hh
      · have hh := TreeR.add_lt_add_right (-nR j) hu
        rwa [add_right_comm,add_neg_cancel,zero_add] at hh
    have hb : CNNA.LocalGate.Spec 𝟙 v (book i e k).1 (eval (book i e k).2) := by
      obtain ⟨h₁,h₂⟩ := contact_interior apparatus.out i e k
      refine ⟨?_,TreeR.le_of_lt h₁,h₂⟩
      rw [mul_one]
      change nR (book i e k).1 + eval (book i e k).2 = crossing ideal i e k
      rw [crossing_input]
      exact ledger i e k
    exact (CNNA.LocalGate.unique one_pos hb hr).1

theorem two_late_marks :
    (book true true u).1 = o ∧ (book true false u).1 = u ∧
    (book true true two).1 = u ∧ (book true false two).1 = two := by
    have e₁ : crossing ideal true true u = h+η*Y u := by
      change W u+η*Y u = _
      rw [acc_first]
    have e₂ : crossing ideal true true two = W two+η*Y two := rfl
    have hu : W two ≤ h+𝟙 := by
      rw [acc_two]
      exact TreeR.add_le_add_left h (dep_bounds u).2
    have hu' : W three ≤ (h+𝟙)+𝟙 := by
      rw [acc_three]
      exact TreeR.add_le_add hu (dep_bounds two).2
    refine ⟨floor_of_bounds true true u o ?_ ?_,floor_of_bounds true false u u ?_ ?_,
      floor_of_bounds true true two u ?_ ?_,floor_of_bounds true false two two ?_ ?_⟩
    · rw [e₁,show nR o = 𝟘 from rfl,← zero_add (𝟘:F)]
      exact TreeR.add_le_add (TreeR.le_of_lt c109_half_pos) (dose_bound u).1
    · rw [e₁,show nR o = 𝟘 from rfl,zero_add,← c109_half_double]
      exact add_lt_left h (dose_bound u).2
    · rw [natR_one]
      exact TreeR.le_of_lt two_lower
    · rw [natR_one]
      exact TreeR.lt_of_le_of_lt hu (TreeR.add_lt_add_right 𝟙 half_lt)
    · rw [e₂,natR_one]
      have hh := TreeR.add_le_add_left (W two) (dose_bound two).1
      rw [add_zero] at hh
      exact TreeR.le_trans (TreeR.le_of_lt two_lower) hh
    · rw [e₂,natR_one]
      have hh := TreeR.lt_of_le_of_lt (TreeR.add_le_add_right (η*Y two) hu)
        (add_lt_left (h+𝟙) (dose_bound two).2)
      rwa [add_right_comm, c109_half_double] at hh
    · rw [show nR two = 𝟙+𝟙 by rw [show two = u+u from rfl,natR_add,natR_one]]
      exact TreeR.le_of_lt three_lower
    · rw [show nR two = 𝟙+𝟙 by rw [show two = u+u from rfl,natR_add,natR_one]]
      exact TreeR.lt_of_le_of_lt hu' (TreeR.add_lt_add_right 𝟙 (TreeR.add_lt_add_right 𝟙 half_lt))

end CNNA.RadiativeBridge
