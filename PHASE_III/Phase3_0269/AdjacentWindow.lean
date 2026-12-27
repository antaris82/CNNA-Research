import Phase3_0269.AdjacentOmega
import Phase3_0269.QuietHorizon

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep

namespace CNNA.AdjacentWindow
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "P" => r240Powers
local notation "U" => r173RotationOne
local notation "R" => nativeOutletSurvival
local notation "z" => AdjacentBeat.comparison
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o

def survival (b n : TreeN) : F := cl104Pow (R b) n
def phasePower (b n : TreeN) : C := P (csq (z b)) n
def residual (b n : TreeN) : C := M (creal (survival b n)) (phasePower b n)
def harmonic (b n : TreeN) : C := outletFiniteMoment (R b) (z b) n
def denom (b : TreeN) : C := M (creal (scaleArity b)) (momentDenominator (R b) (z b))
def emission (b : TreeN) : C := creal (scaleArity b*(𝟙+ -R b))
def leading (b n : TreeN) : C := M limitMoment (csub U (residual b n))
def error (b n : TreeN) : C := csub (harmonic b n) (leading b n)

theorem phase_unit (b : TreeN) : r173RotationUnit (z b) := SixArm.beat_unit b (s b)

theorem residual_exact (b n : TreeN) :
    residual b n = P (M (creal (R b)) (csq (z b))) n := by
    unfold residual survival phasePower
    rw [power_mul,power_real]

theorem factor (b n : TreeN) :
    M (denom b) (harmonic b n) = M (emission b) (csub U (residual b n)) := by
    unfold denom harmonic emission
    rw [r173Rotation_mul_assoc, momentDenominator, outlet_finite_moment_factor,
        ← r173Rotation_mul_assoc, ← creal_mul, residual_exact]

theorem mul_sub (a b c : C) : M a (csub b c) = csub (M a b) (M a c) := by
    change M a (cadd b (cneg c)) = cadd (M a b) (cneg (M a c))
    rw [cmul_add,cmul_neg]

private theorem cancel_middle (a b c : C) :
    cadd (csub a b) (csub b c) = csub a c := by
    apply Prod.ext
    · change (a.1+ -b.1)+(b.1+ -c.1)=a.1+ -c.1
      rw [add_assoc, ← add_assoc (-b.1), neg_add_cancel,zero_add]
    · change (a.2+ -b.2)+(b.2+ -c.2)=a.2+ -c.2
      rw [add_assoc, ← add_assoc (-b.2), neg_add_cancel,zero_add]

theorem denominator_error (b n : TreeN) :
    M limitD (error b n) =
      cadd (M (csub limitD (denom b)) (harmonic b n))
        (M (csub (emission b) (creal (ofQ sixteenQ))) (csub U (residual b n))) := by
    unfold error leading
    rw [mul_sub limitD, ← r173Rotation_mul_assoc limitD limitMoment, limitMoment_spec]
    have h₁ : M (csub limitD (denom b)) (harmonic b n) =
        csub (M limitD (harmonic b n)) (M (denom b) (harmonic b n)) := by
      rw [r173Rotation_mul_comm (csub limitD (denom b)),mul_sub,
        r173Rotation_mul_comm (harmonic b n) limitD,
        r173Rotation_mul_comm (harmonic b n) (denom b)]
    have h₂ : M (csub (emission b) (creal (ofQ sixteenQ))) (csub U (residual b n)) =
        csub (M (emission b) (csub U (residual b n)))
          (M (creal (ofQ sixteenQ)) (csub U (residual b n))) := by
      rw [r173Rotation_mul_comm (csub (emission b) (creal (ofQ sixteenQ))),mul_sub,
        r173Rotation_mul_comm (csub U (residual b n)) (emission b),
        r173Rotation_mul_comm (csub U (residual b n)) (creal (ofQ sixteenQ))]
    rw [h₁,h₂,← factor,cancel_middle]

private theorem bounded_scaled (r x : F) (hr : 𝟘 ≤ r) (hr1 : r ≤ 𝟙)
    (hx : x ≤ 𝟙) (hn : -x ≤ 𝟙) : r*x ≤ 𝟙 ∧ -(r*x) ≤ 𝟙 := by
    have h := TreeR.mul_le_mul_of_nonneg_left hr hx
    have h' := TreeR.mul_le_mul_of_nonneg_left hr hn
    rw [mul_one] at h
    rw [mul_one,mul_neg] at h'
    exact ⟨TreeR.le_trans h hr1,TreeR.le_trans h' hr1⟩

theorem residual_bounds (b n : TreeN) :
    (residual b n).1 ≤ 𝟙 ∧ -(residual b n).1 ≤ 𝟙 ∧
    (residual b n).2 ≤ 𝟙 ∧ -(residual b n).2 ≤ 𝟙 := by
    obtain ⟨hr,hr1⟩ := CNNA.QuietHorizon.survival_bounds b n
    have hp := unit_coord_bounds (phasePower b n)
      (power_unit _ (r173Rotation_mul_unit _ _ (phase_unit b) (phase_unit b)) n)
    unfold residual
    rw [creal_scale]
    exact ⟨(bounded_scaled _ _ (TreeR.le_of_lt hr) hr1 hp.1 hp.2.1).1,
      (bounded_scaled _ _ (TreeR.le_of_lt hr) hr1 hp.1 hp.2.1).2,
      bounded_scaled _ _ (TreeR.le_of_lt hr) hr1 hp.2.2.1 hp.2.2.2⟩

private theorem sub_zero_limit (f g : TreeN → C)
    (hf : CConverges f czero) (hg : CConverges g czero) :
    CConverges (fun i => csub (f i) (g i)) czero := by
    have ha := TreeR.converges_add hf.1 (TreeR.converges_neg hg.1)
    have hb := TreeR.converges_add hf.2 (TreeR.converges_neg hg.2)
    dsimp only [czero] at ha hb
    rw [neg_zero,add_zero] at ha hb
    exact ⟨ha,hb⟩

private theorem emission_error_limit :
    CConverges (fun b => csub (emission b) (creal (ofQ sixteenQ))) czero := by
    have h : CConverges emission (creal (ofQ sixteenQ)) :=
      ⟨native_scaled_emission_limit,omegaRealConverges_constant 𝟘⟩
    have ha := TreeR.converges_add h.1 (omegaRealConverges_constant (-(ofQ sixteenQ : F)))
    have hb := TreeR.converges_add h.2 (omegaRealConverges_constant (-(𝟘 : F)))
    change ConvergesTo (fun b => (emission b).1+ -(ofQ sixteenQ)) (ofQ sixteenQ+ -(ofQ sixteenQ)) at ha
    rw [add_neg_cancel] at ha
    change ConvergesTo (fun b => (emission b).2+ -(𝟘 : F)) (𝟘+ -(𝟘 : F)) at hb
    rw [add_neg_cancel] at hb
    exact ⟨ha,hb⟩

theorem arbitrary_window (W : TreeN → TreeN) :
    CConverges (fun b => error b (W b)) czero := by
    let A := fun b => csub limitD (denom b)
    let B := fun b => csub (emission b) (creal (ofQ sixteenQ))
    have hA : CConverges A czero := cconverges_diff_const denom limitD AdjacentBeat.actual_denominator
    have hB : CConverges B czero := emission_error_limit
    have h1 := cconverges_bounded_mul_zero A (fun b => harmonic b (W b)) hA
      (fun b => finite_moment_bounds b (W b) (z b) (phase_unit b))
    have h2 := cconverges_bounded_mul_zero B (fun b => residual b (W b)) hB
      (fun b => residual_bounds b (W b))
    have h3 := sub_zero_limit B _ hB h2
    have h4 := cconverges_add _ _ czero czero h1 h3
    have hz : cadd czero czero = czero := by
      apply Prod.ext
      · change (𝟘 : F)+𝟘=𝟘
        rw [add_zero]
      · change (𝟘 : F)+𝟘=𝟘
        rw [add_zero]
    rw [hz] at h4
    have he : (fun b => cadd (M (A b) (harmonic b (W b)))
        (csub (B b) (M (B b) (residual b (W b))))) =
        (fun b => M limitD (error b (W b))) := by
      funext b
      rw [denominator_error, mul_sub, r173Rotation_mul_one]
    rw [he] at h4
    obtain ⟨I,hI⟩ := limitD_inverse
    have h5 := cconverges_const_mul I _ _ h4
    have he' : (fun b => M I (M limitD (error b (W b)))) = (fun b => error b (W b)) := by
      funext b
      rw [← r173Rotation_mul_assoc,hI,r173Rotation_mul_comm U,r173Rotation_mul_one]
    rw [he',cmul_zero] at h5
    exact h5

theorem residual_norm (b n : TreeN) :
    r173RotationNorm (residual b n) = survival b n*survival b n := by
    have hu : r173RotationNorm (phasePower b n) = 𝟙 :=
      power_unit _ (r173Rotation_mul_unit _ _ (phase_unit b) (phase_unit b)) n
    unfold residual
    rw [r173Rotation_norm_mul,hu,mul_one]
    change survival b n*survival b n+𝟘*𝟘=_
    rw [zero_mul,add_zero]

theorem leading_tail (b n : TreeN) :
    csub limitMoment (leading b n) = M limitMoment (residual b n) := by
    unfold leading
    rw [mul_sub,r173Rotation_mul_one]
    apply Prod.ext
    · change limitMoment.1+ -(limitMoment.1+ -((M limitMoment (residual b n)).1)) = _
      rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
    · change limitMoment.2+ -(limitMoment.2+ -((M limitMoment (residual b n)).2)) = _
      rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

theorem correction_squared (b n : TreeN) :
    r173RotationNorm (csub limitMoment (leading b n)) =
      r173RotationNorm limitMoment*(survival b n*survival b n) := by
    rw [leading_tail,r173Rotation_norm_mul,residual_norm]

private theorem imag_sq_bound (x : C) : x.2*x.2 ≤ r173RotationNorm x := by
    have h := TreeR.add_le_add_right (x.2*x.2) (omegaReal_square_nonneg x.1)
    rw [zero_add] at h
    exact h

theorem correction_coordinate (b n : TreeN) (v : C) (hv : r173RotationUnit v) :
    let d := (M (csq v) (csub limitMoment (leading b n))).2
    d*d ≤ r173RotationNorm limitMoment*(survival b n*survival b n) := by
    have hu : r173RotationNorm (csq v) = 𝟙 := r173Rotation_mul_unit _ _ hv hv
    have h := imag_sq_bound (M (csq v) (csub limitMoment (leading b n)))
    rw [r173Rotation_norm_mul,hu,one_mul,correction_squared] at h
    exact h

theorem register_gap (b n : TreeN) (initial u : C) :
    leftSum b initial u n + -rightSum b initial u n =
      (M (csq initial) (outletFiniteMoment (R b) u n)).2 := by
    obtain ⟨hl,hr,_⟩ := outlet_register_prefix (R b) initial u n
    unfold leftSum rightSum
    rw [hl,hr]
    let a := 𝟙+ -cl104Pow (R b) n
    let v := (M (csq initial) (outletFiniteMoment (R b) u n)).2
    have he : (a+v)*c109Half + -((a+ -v)*c109Half) = v*(c109Half+c109Half) := by
      let A := PE.var o
      let V := PE.var (s o)
      let H := PE.var (s (s o))
      exact polyCheck_sound (lookup [a,v,c109Half]) (show polyCheck
        ((A+V)*H+ -((A+ -V)*H)) (V*(H+H)) = true from by decide +kernel)
    rw [c109_half_double,mul_one] at he
    exact he

theorem named_register_error (p : N) (c : SixArm.Site) (b n : TreeN)
    (v : C) (hv : r173RotationUnit v) :
    (SixArm.score p c b (z b) plus (SixArm.prepare p c v) n +
      -SixArm.score p c b (z b) minus (SixArm.prepare p c v) n) +
      -(M (csq v) (leading b n)).2 = (M (csq v) (error b n)).2 := by
    obtain ⟨hl,hr⟩ := SixArm.snapshot p c b (z b) (phase_unit b) v hv n
    rw [hl,hr,register_gap]
    unfold error harmonic
    rw [mul_sub]
    rfl

theorem named_survival_ledger (p : N) (c : SixArm.Site) (b n : TreeN)
    (v : C) (hv : r173RotationUnit v) :
    SixArm.score p c b (z b) plus (SixArm.prepare p c v) n +
      SixArm.score p c b (z b) minus (SixArm.prepare p c v) n +
      survival b n = 𝟙 :=
    SixArm.joint_ledger p c b (z b) (phase_unit b) v hv n

theorem named_window_error (p : N) (c : SixArm.Site) (W : TreeN → TreeN)
    (v : TreeN → C) (hv : ∀ b, r173RotationUnit (v b)) :
    ConvergesTo (fun b =>
      (SixArm.score p c b (z b) plus (SixArm.prepare p c (v b)) (W b) +
        -SixArm.score p c b (z b) minus (SixArm.prepare p c (v b)) (W b)) +
        -(M (csq (v b)) (leading b (W b))).2) 𝟘 := by
    have he := cconverges_bounded_mul_zero (fun b => error b (W b))
      (fun b => csq (v b)) (arbitrary_window W)
      (fun b => unit_coord_bounds _ (r173Rotation_mul_unit _ _ (hv b) (hv b)))
    have hh : (fun b =>
      (SixArm.score p c b (z b) plus (SixArm.prepare p c (v b)) (W b) +
        -SixArm.score p c b (z b) minus (SixArm.prepare p c (v b)) (W b)) +
        -(M (csq (v b)) (leading b (W b))).2) =
      (fun b => (M (error b (W b)) (csq (v b))).2) := by
      funext b
      rw [named_register_error p c b (W b) (v b) (hv b),r173Rotation_mul_comm]
    rw [hh]
    exact he.2

theorem terminal_tail_exact (b n : TreeN) (terminal : C)
    (ht : MomentSpec (R b) (z b) terminal) :
    csub terminal (harmonic b n) = M terminal (residual b n) := by
    obtain ⟨hr,hr1⟩ := native_outlet_survival_interval b
    unfold harmonic
    rw [outlet_finite_moment_closed _ _ _ n (TreeR.le_of_lt hr) hr1 (phase_unit b) ht,
      ← residual_exact,mul_sub,r173Rotation_mul_one]
    apply Prod.ext
    · change terminal.1+ -(terminal.1+ -((M terminal (residual b n)).1)) = _
      rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
    · change terminal.2+ -(terminal.2+ -((M terminal (residual b n)).2)) = _
      rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

theorem terminal_gap_squared (p : N) (c : SixArm.Site) (b n : TreeN)
    (v terminal : C) (hv : r173RotationUnit v) (ht : MomentSpec (R b) (z b) terminal) :
    let d := (M (csq v) terminal).2 +
      -(SixArm.score p c b (z b) plus (SixArm.prepare p c v) n +
        -SixArm.score p c b (z b) minus (SixArm.prepare p c v) n)
    d*d ≤ r173RotationNorm terminal*(survival b n*survival b n) := by
    obtain ⟨hl,hr⟩ := SixArm.snapshot p c b (z b) (phase_unit b) v hv n
    dsimp only
    rw [hl,hr,register_gap]
    change ((M (csq v) terminal).2 + -(M (csq v) (harmonic b n)).2)*
      ((M (csq v) terminal).2 + -(M (csq v) (harmonic b n)).2) ≤ _
    have hu : r173RotationNorm (csq v) = 𝟙 := r173Rotation_mul_unit _ _ hv hv
    have h := imag_sq_bound (M (csq v) (csub terminal (harmonic b n)))
    have hh : r173RotationNorm (M (csq v) (csub terminal (harmonic b n))) =
        r173RotationNorm terminal*(survival b n*survival b n) := by
      rw [r173Rotation_norm_mul,hu,one_mul,terminal_tail_exact b n terminal ht,
        r173Rotation_norm_mul,residual_norm]
    rw [hh,mul_sub] at h
    exact h

theorem terminal_gap_survival (p : N) (c : SixArm.Site) (b n : TreeN)
    (v : C) (hv : r173RotationUnit v) :
    ∃ t : C, MomentSpec (R b) (z b) t ∧
       (let d := (M (csq v) t).2 +
          -(SixArm.score p c b (z b) plus (SixArm.prepare p c v) n +
            -SixArm.score p c b (z b) minus (SixArm.prepare p c v) n)
        d*d ≤ survival b n*survival b n) := by
    obtain ⟨hr,hr1⟩ := native_outlet_survival_interval b
    obtain ⟨t,ht⟩ := moment_exists (R b) (z b) (TreeR.le_of_lt hr) hr1 (phase_unit b)
    refine ⟨t,ht,?_⟩
    have h := terminal_gap_squared p c b n v t hv ht
    have hn := moment_norm_bound (R b) (z b) t (TreeR.le_of_lt hr) hr1 (phase_unit b) ht
    have hb := TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg (survival b n)) hn
    rw [mul_one,mul_comm (survival b n*survival b n)] at hb
    exact TreeR.le_trans h hb

end CNNA.AdjacentWindow
