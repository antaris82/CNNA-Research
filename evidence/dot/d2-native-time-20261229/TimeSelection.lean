import TimeSchedule
import Phase3_0270.NativeEuler

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.D2AnglePair CNNA.D2AngleGlobal CNNA.D2AngleDyadic CNNA.D2AngleNames
open CNNA.D2AngleRefinement CNNA.D2AngleLimit CNNA.D2Radian CNNA.D2RadianPower CNNA.D2RadianLimit CNNA.D2RadianSymmetry CNNA.D2RadianNorm CNNA.D2RadianCost
open CNNA.JointStep CNNA.SixArmBudget CNNA.HeldTurns CNNA.HeldBudget CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit LocalStar.SComplex
open CNNA.PaperEWaiting.RealAngle CNNA.SeriesD2Arc CNNA.SeriesD2ArcCost CNNA.SeriesD2Scale
open CNNA.D2TimeSchedule CNNA.D2TimeOpt

namespace CNNA.D2TimeSelection
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "N" => CSeq QStar × CSeq QStar
local notation "U" => r173RotationOne
local notation "G" => r173RotationUnit
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "P" => TreeN.PathLT
local notation "gd" => D2AngleGlobal.ground
local notation "T" => CNNA.EarlyInlet.scaledTime
local notation "E" => CNNA.NativeEuler.ExpNeg

theorem angle_nonnegative (z : N) :
    𝟘 ≤ pi*normalizedAngle (value z).1 :=
    c109_mul_nonneg (TreeR.le_of_lt pi_pos) (normalizedAngle_range _).1

theorem angle_positive (z : N) (hz : G (value z)) (ha : (value z).1 < 𝟙) :
    𝟘 < pi*normalizedAngle (value z).1 := by
    have hx : -(𝟙:F)≤(value z).1 ∧ (value z).1≤𝟙 := ⟨by
      have h := TreeR.neg_le_neg (unit_coord_bounds (value z) hz).2.1
      rwa [neg_neg] at h, (unit_coord_bounds (value z) hz).1⟩
    have ho : -(𝟙:F)≤𝟙 := by
      have hh := TreeR.neg_le_neg (TreeR.le_of_lt (TreeR.zero_lt_one (K:=QStar)))
      rw [neg_zero] at hh
      exact TreeR.le_trans hh (TreeR.le_of_lt TreeR.zero_lt_one)
    have h := CNNA.PaperEWaiting.RealAngleModulus.real_angle_strict (value z).1 𝟙 hx ⟨ho,TreeR.le_refl _⟩ ha
    exact TreeR.mul_pos pi_pos (TreeR.lt_of_le_of_lt (normalizedAngle_range 𝟙).1 h)

theorem sixteen_double_oct : (ofQ sixteenQ : F)=oct+oct := by
    unfold oct
    simp only [← ofQ_one,← ofQ_add,← ofQ_mul]
    exact congrArg ofQ (TOField.le_antisymm (by decide +kernel) (by decide +kernel))

theorem selected_survival (θ τ : F) (he : oct*τ=θ)
    (n : TreeN → TreeN) (ht : ConvergesTo (fun b => T b (n b)) τ) :
    ∃ y, E (θ+θ) y ∧
      ConvergesTo (fun b => cl104Pow (nativeOutletSurvival b) (n b)) y := by
    have hθ : 𝟘≤θ+θ := by
      have hτ := CNNA.NativeEuler.limit_nn ht (fun b => CNNA.EarlyInlet.time_nonneg b (n b))
      have hh := c109_mul_nonneg (TreeR.le_of_lt oct_pos) hτ
      rw [he] at hh
      exact c109_add_nonneg hh hh
    obtain ⟨y,hy⟩ := CNNA.NativeEuler.exp_exists _ hθ
    have e : (ofQ sixteenQ : F)*τ=θ+θ := by rw [sixteen_double_oct,right_distrib,he]
    exact ⟨y,hy,CNNA.NativeEuler.scaled_survival n τ y ht (by rwa [e])⟩

theorem endpoint_selected_duration
    (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o))
    (ha : (value z).1<𝟙) (u : C) (hu : G u) :
    let θ := pi*normalizedAngle (value z).1
    ∃ τ h : F, 𝟘<τ ∧ 𝟘<h ∧ h*τ=𝟙 ∧ oct*τ=θ ∧
      (∀ τ' h' : F, 𝟘<τ' → h'*τ'=𝟙 →
        θ≤price τ' h' θ ∧ (price τ' h' θ=θ ↔ τ'=τ)) ∧
      ∃ n : TreeN → TreeN, (∀ b, P o (n b)) ∧
      ConvergesTo (fun b => T b (n b)) τ ∧
      ∃ w : TreeN → C, (∀ b, G (w b) ∧ ref (w b) (n b)=value z ∧
          ∀ v : TreeN → C, (∀ j, G (v j)) → desired U v (n b)=value z →
             chordSum U (fun _ => w b) (n b) ≤ chordSum U v (n b)) ∧
      ConvergesTo (fun b => relativeCost u (w b) (n b) b) θ ∧
      (∀ (p : OmegaNode o) (c : CNNA.SixArm.Site) (x : C),
         ConvergesTo (fun b => cost p c b u x (turns u (fun _ => w b)) (n b)) (θ*D x)) ∧
      ∃ y, E (θ+θ) y ∧ ConvergesTo (fun b => cl104Pow (nativeOutletSurvival b) (n b)) y := by
    let θ := pi*normalizedAngle (value z).1
    obtain ⟨τ,h,hτ,hh,hi,he,hp⟩ := selected_duration θ (angle_positive z hz ha)
    obtain ⟨n,hn,ht⟩ := any_nonnegative_duration τ (TreeR.le_of_lt hτ)
    obtain ⟨w,hw,hc,hcost⟩ := attained_radian_limit i z hz hs n hn u hu τ h hi ht
    change ConvergesTo _ (price τ h θ) at hc
    have hc' := hc
    rw [hp] at hc'
    refine ⟨τ,h,hτ,hh,hi,he,?_,n,hn,ht,w,hw,hc',?_,selected_survival θ τ he n ht⟩
    · intro τ' h' hτ' hi'
      refine ⟨minimum_bound τ' h' θ hτ' hi',?_⟩
      rw [minimum_exact τ' h' θ hτ' hi']
      constructor
      · intro hEq
        apply TreeR.mul_left_cancel_of_apart (Or.inr oct_pos : RApart oct 𝟘)
        exact hEq.trans he.symm
      · intro hEq
        rwa [hEq]
    · intro p c x
      have h' := hcost p c x
      change ConvergesTo _ (price τ h θ * D x) at h'
      rwa [hp] at h'

theorem zero_angle_no_positive_minimum (τ h : F) (hτ : 𝟘<τ) :
    𝟘 < price τ h 𝟘 := by
    change 𝟘 < (ofQ (inv sixteenQ))* (τ*(oct*oct)+h*(𝟘*𝟘))
    rw [zero_mul,mul_zero,add_zero]
    exact TreeR.mul_pos coeff_pos (TreeR.mul_pos hτ (TreeR.mul_pos oct_pos oct_pos))

theorem zero_angle_strict_decrease (τ h : F) (hτ : 𝟘<τ) (hi : h*τ=𝟙) :
    ∃ τ' h' : F, 𝟘<τ' ∧ h'*τ'=𝟙 ∧ price τ' h' 𝟘<price τ h 𝟘 := by
    let τ' := D2AngleRefinement.halfR*τ
    let h' := D2AngleRefinement.two*h
    have ht' : 𝟘<τ' := TreeR.mul_pos D2AngleRefinement.half_pos hτ
    have he : h'*τ'=𝟙 := by
      unfold h' τ'
      rw [mul_mul_mul_comm D2AngleRefinement.two h D2AngleRefinement.halfR,
          mul_comm D2AngleRefinement.two D2AngleRefinement.halfR,D2AngleRefinement.half_two,hi,one_mul]
    have hhalf : D2AngleRefinement.halfR< (𝟙:F) := by
      unfold D2AngleRefinement.halfR
      rw [← ofQ_one]
      exact ofQ_lt_ofQ (by decide +kernel)
    have hf : price τ' h' 𝟘 = D2AngleRefinement.halfR*price τ h 𝟘 := by
      unfold price τ'
      rw [zero_mul,mul_zero,add_zero,mul_zero,add_zero, mul_assoc,
          mul_left_comm (ofQ (inv sixteenQ)) D2AngleRefinement.halfR]
    have hlt := TreeR.mul_lt_mul_of_pos_left (zero_angle_no_positive_minimum τ h hτ) hhalf
    rw [mul_one,mul_comm (price τ h 𝟘),←hf] at hlt
    exact ⟨τ',h',ht',he,hlt⟩

end CNNA.D2TimeSelection
