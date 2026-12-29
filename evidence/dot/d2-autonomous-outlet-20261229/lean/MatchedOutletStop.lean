import OutletFirstHit
import TimeSelection

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.NativeEuler CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.SurvivalInverse CNNA.NamedSurvival CNNA.OutletFirstHit
open CNNA.D2AnglePair CNNA.D2AngleGlobal CNNA.D2AngleNames CNNA.D2AngleLimit
open CNNA.D2Radian CNNA.D2RadianNorm CNNA.D2RadianSymmetry CNNA.D2RadianCost
open CNNA.D2TimeOpt CNNA.D2TimeSelection CNNA.PaperEWaiting.RealAngle
open CNNA.JointStep CNNA.SixArmBudget CNNA.HeldTurns CNNA.HeldBudget CNNA.SeriesD2Scale CNNA.SeriesD2ArcCost

namespace CNNA.MatchedOutletStop
local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "C" => r173RotationCoord
local notation "N" => CSeq Q × CSeq Q
local notation "G" => r173RotationUnit
local notation "U" => r173RotationOne
local notation "D" => r173RotationNorm
local notation "P" => cl104Pow
local notation "R" => nativeOutletSurvival
local notation "gd" => D2AngleGlobal.ground
local notation "T" => CNNA.EarlyInlet.scaledTime
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "Lt" => TreeN.PathLT

def residualRead (p : OmegaNode o) (c : CNNA.SixArm.Site) (b : TreeN)
    (u v : C) (n : TreeN) : F :=
  𝟙 + -(CNNA.SixArm.score p c b u plus (CNNA.SixArm.prepare p c v) n +
          CNNA.SixArm.score p c b u minus (CNNA.SixArm.prepare p c v) n)

theorem actual_residual_read (p : OmegaNode o) (c : CNNA.SixArm.Site) (b : TreeN)
    (u v : C) (hu : G u) (hv : G v) (n : TreeN) :
    residualRead p c b u v n=P (R b) n := by
  unfold residualRead
  rw [← CNNA.SixArm.joint_ledger p c b u hu v hv n,add_comm _ (P (R b) n),add_assoc,add_neg_cancel,add_zero]

theorem actual_guard_read (p : OmegaNode o) (c : CNNA.SixArm.Site) (b : TreeN)
    (u v : C) (hu : G u) (hv : G v) (n : TreeN) (q : Q) :
    guard b q n=true ↔ residualRead p c b u v n≤ofQ q := by
  rw [actual_residual_read p c b u v hu hv]
  exact guard_true_iff _ _ _

theorem actual_name_first (c₀ : CSeq Q) (p : OmegaNode o) (c : CNNA.SixArm.Site) (b : TreeN)
    (u v : C) (hu : G u) (hv : G v) :
    residualRead p c b u v (nameStop c₀ b)≤ofQ (target c₀ b) ∧
      ∀ j, Lt j (nameStop c₀ b) → ofQ (target c₀ b)<residualRead p c b u v j := by
  rw [actual_residual_read p c b u v hu hv]
  refine ⟨name_stop_hit c₀ b,fun j hj => ?_⟩
  rw [actual_residual_read p c b u v hu hv]
  exact name_stop_before c₀ b j hj

def angleTargetName (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o)) : CSeq Q :=
  (radianTower i z hz hs).diagSeq

theorem angle_target_eq (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o)) :
    mkR (angleTargetName i z hz hs)=pi*normalizedAngle (value z).1 :=
  radian_normalized i z hz hs

def exponentName (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o)) : CSeq Q :=
  addSeq (angleTargetName i z hz hs) (angleTargetName i z hz hs)

theorem exponent_name_eq (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o)) :
    mkR (exponentName i z hz hs)=pi*normalizedAngle (value z).1 + pi*normalizedAngle (value z).1 := by
  rw [exponentName,← add_mk,angle_target_eq]

theorem exponent_nonneg (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o)) :
    𝟘≤mkR (exponentName i z hz hs) := by
  rw [exponent_name_eq]
  exact c109_add_nonneg (angle_nonnegative z) (angle_nonnegative z)

def survivalTargetName (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o)) : CSeq Q :=
  expName (exponentName i z hz hs) (exponent_nonneg i z hz hs)

theorem survival_target_spec (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o)) :
    let θ := pi*normalizedAngle (value z).1
    ExpNeg (θ+θ) (mkR (survivalTargetName i z hz hs)) := by
  intro θ
  have h := exp_name_spec (exponentName i z hz hs) (exponent_nonneg i z hz hs)
  rwa [exponent_name_eq] at h

theorem survival_target_pos (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o)) :
    𝟘<mkR (survivalTargetName i z hz hs) :=
  exp_pos _ _ (exponent_nonneg _ _ _ _) (exp_name_spec _ _)

theorem survival_target_lt_one (i : Bool) (z : N) (hz : G (value z))
    (hs : 𝟘≤gd i (value z) (s o)) (ha : (value z).1<𝟙) :
    mkR (survivalTargetName i z hz hs)<𝟙 := by
  let θ := pi*normalizedAngle (value z).1
  have hθ := angle_positive z hz ha
  have hp := c109_pos_add (TreeR.le_of_lt hθ) hθ
  have h := gain_pos_of_exp (θ+θ) _ hp (survival_target_spec i z hz hs)
  have he := TreeR.add_lt_add_right (mkR (survivalTargetName i z hz hs)) h
  rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at he

def matchedStop (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o)) (b : TreeN) : TreeN :=
  nameStop (survivalTargetName i z hz hs) b

theorem matched_stop_positive (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o)) (b : TreeN) :
    Lt o (matchedStop i z hz hs b) := name_stop_positive _ _

theorem matched_stop_survival (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o))
    (ha : (value z).1<𝟙) :
    ConvergesTo (fun b => P (R b) (matchedStop i z hz hs b)) (mkR (survivalTargetName i z hz hs)) :=
  name_stop_survival _ (survival_target_pos _ _ _ _) (survival_target_lt_one _ _ _ _ ha)

theorem matched_stop_actual_first (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o))
    (p : OmegaNode o) (c : CNNA.SixArm.Site) (b : TreeN) (u v : C) (hu : G u) (hv : G v) :
    residualRead p c b u v (matchedStop i z hz hs b)≤ofQ (target (survivalTargetName i z hz hs) b) ∧
    ∀ j, Lt j (matchedStop i z hz hs b) →
        ofQ (target (survivalTargetName i z hz hs) b)<residualRead p c b u v j :=
  actual_name_first _ p c b u v hu hv

theorem matched_stop_optimal (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o))
    (ha : (value z).1<𝟙) (u : C) (hu : G u) :
    let θ := pi*normalizedAngle (value z).1
    let n := matchedStop i z hz hs
    ∃ τ h : F, 𝟘<τ ∧ h*τ=𝟙 ∧ oct*τ=θ ∧ price τ h θ=θ ∧
      ConvergesTo (fun b => T b (n b)) τ ∧
      (∀ τ' h' : F, 𝟘<τ' → h'*τ'=𝟙 → θ≤price τ' h' θ ∧ (price τ' h' θ=θ ↔ τ'=τ)) ∧
      ∃ w : TreeN → C, (∀ b, G (w b) ∧ ref (w b) (n b)=value z ∧
        ∀ v : TreeN → C, (∀ j, G (v j)) → desired U v (n b)=value z →
          chordSum U (fun _ => w b) (n b) ≤ chordSum U v (n b)) ∧
      ConvergesTo (fun b => relativeCost u (w b) (n b) b) θ ∧
      ∀ (p : OmegaNode o) (c : CNNA.SixArm.Site) (x : C),
        ConvergesTo (fun b => cost p c b u x (turns u (fun _ => w b)) (n b)) (θ*D x) := by
  let θ := pi*normalizedAngle (value z).1
  let n := matchedStop i z hz hs
  obtain ⟨τ,h,hτ,hh,hi,he,hp⟩ := selected_duration θ (angle_positive z hz ha)
  have hExp : ExpNeg (ofQ sixteenQ*τ) (mkR (survivalTargetName i z hz hs)) := by
    rw [sixteen_double_oct,right_distrib,he]
    exact survival_target_spec _ _ _ _
  have ht := actual_survival_recovers_duration n τ _ (TreeR.le_of_lt hτ) hExp (matched_stop_survival _ _ _ _ ha)
  obtain ⟨w,hw,hcost,hactual⟩ := attained_radian_limit i z hz hs n (matched_stop_positive _ _ _ _) u hu τ h hi ht
  refine ⟨τ,h,hτ,hi,he,hp,ht,?_,w,hw,?_,?_⟩
  · intro τ' h' hτ' hi'
    refine ⟨minimum_bound τ' h' θ hτ' hi',?_⟩
    rw [minimum_exact τ' h' θ hτ' hi']
    constructor
    · intro hEq
      apply TreeR.mul_left_cancel_of_apart (Or.inr oct_pos : RApart oct 𝟘)
      exact hEq.trans he.symm
    · intro hEq
      rwa [hEq]
  · change ConvergesTo _ (price τ h θ) at hcost
    rwa [hp] at hcost
  · intro p c x
    have h' := hactual p c x
    change ConvergesTo _ (price τ h θ * D x) at h'
    rwa [hp] at h'

end CNNA.MatchedOutletStop
