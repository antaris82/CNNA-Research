import PhaseOrbitOrientation
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_PathSupport
import Phase3_0269.QuietTerminal

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.D2AnglePair CNNA.D2AngleGlobal CNNA.D2AngleDyadic CNNA.D2AngleNames
open CNNA.D2AngleRefinement CNNA.D2AngleLimit CNNA.D2PhaseOrbitOrientation CNNA.D2RadianNorm CNNA.D2RadianSymmetry CNNA.PaperEWaiting.RealAngle
open CNNA.SeriesD2ArcCost CNNA.SeriesD2Scale CNNA.D2RadianCost
open CNNA.JointStep CNNA.SixArmBudget CNNA.HeldTurns CNNA.HeldBudget CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit LocalStar.SComplex

namespace CNNA.D2NativeResponseOrientation
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "U" => r173RotationOne
local notation "G" => r173RotationUnit
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "P" => TreeN.PathLT
local notation "gd" => D2AngleGlobal.ground

theorem lower_rotor_direction (b : TreeN) : 𝟘 < gd false (CNNA.MomentGap.rotor b) (s o) := by
  unfold D2AngleGlobal.ground
  rw [ref_one]
  exact CNNA.QuietTerminal.beta_orientation b

theorem lower_rotor_direction_unique (b : TreeN) (i : Bool) :
    𝟘 ≤ gd i (CNNA.MomentGap.rotor b) (s o) → i=false := by
  intro hi
  cases i
  · rfl
  · have ho := opposite_ground false (CNNA.MomentGap.rotor b)
    change gd true (CNNA.MomentGap.rotor b) (s o) = -gd false (CNNA.MomentGap.rotor b) (s o) at ho
    rw [ho] at hi
    have hn := TreeR.neg_le_neg hi
    rw [neg_zero,neg_neg] at hn
    exact False.elim (TreeR.not_lt_of_le hn (lower_rotor_direction b))

theorem lower_rotor_attainment (b n : TreeN) (hn : P o n) :
    ∃ w : C, G w ∧ ref w n=CNNA.MomentGap.rotor b ∧
      ∀ v : TreeN → C, (∀ j, G (v j)) → desired U v n=CNNA.MomentGap.rotor b →
        chordSum U (fun _ => w) n ≤ chordSum U v n :=
  signed_attainment_total false (CNNA.MomentGap.rotor b) n hn (CNNA.MomentGap.rotor_unit b)
    (TreeR.le_of_lt (lower_rotor_direction b))

theorem normalized_moment_direction (b : TreeN) :
    ∃ v : C, MomentSpec (nativeOutletSurvival b) (CNNA.MomentGap.rotor b) v ∧
      ∃ k : F, 𝟘 < k ∧ G (r173RotationMul (creal k) v) ∧
        𝟘 < gd false (r173RotationMul (creal k) v) (s o) := by
  obtain ⟨v,hv⟩ := CNNA.QuietTerminal.moment_exists_native b
  have hs := CNNA.MomentGap.rotor_moment b v hv
  change 𝟙 + -(nativeOutletSurvival b) = D v*CNNA.QuietTerminal.factor b at hs
  have hp : 𝟘 < D v := c109_pos_of_mul_pos (CNNA.QuietTerminal.factor_pos b)
    (by rw [← hs]; exact CNNA.QuietTerminal.emission_pos b)
  obtain ⟨k,hk,_,hu⟩ := CNNA.QuietTerminal.normalize v hp
  refine ⟨v,hv,k,hk,hu,?_⟩
  unfold D2AngleGlobal.ground
  rw [ref_one,creal_scale]
  change 𝟘 < -(k*v.2)
  rw [← mul_neg]
  exact TreeR.mul_pos hk (CNNA.QuietTerminal.moment_im_orientation b v hv)

def pathRotation (p : OmegaNode o) (b d : TreeN) (h : P b d)
    (x : Child (r248Arity b)) (ρ : R248Word b) : C :=
  let K := r252PathData p b d h x ρ
  r240ModeCoord K.l K.r

theorem path_rotation_unit (p : OmegaNode o) (b d : TreeN) (h : P b d)
    (x : Child (r248Arity b)) (ρ : R248Word b) : G (pathRotation p b d h x ρ) := by
  exact r240_mode_coord_unit _ _ (r252PathData p b d h x ρ).norm

theorem path_rotation_direction (p : OmegaNode o) (b d : TreeN) (h : P b d)
    (x : Child (r248Arity b)) (ρ : R248Word b) :
    𝟘 < gd true (pathRotation p b d h x ρ) (s o) := by
  let K := r252PathData p b d h x ρ
  have hr : 𝟘 ≤ K.r := by
    change 𝟘 ≤ r84C_sqrtR (ofQ (inv ((𝟙 + -r249Lambda b d (Word.depth (x :: ρ)))*r249Lambda b d (Word.depth (x :: ρ)))))
    exact r84C_sqrtR_nonneg _
  have hf : 𝟘 < (𝟙 + -K.l)*K.l := by
    change 𝟘 < (𝟙 + -ofQ (r249Lambda b d (Word.depth (x :: ρ))))*ofQ (r249Lambda b d (Word.depth (x :: ρ)))
    rw [← ofQ_one,← ofQ_neg,← ofQ_add,← ofQ_mul,← ofQ_zero]
    exact ofQ_lt_ofQ (r249C_factor_pos b d h x ρ)
  have hrq : 𝟘 < K.r*K.r := c109_pos_of_mul_pos hf (by rw [K.norm]; exact TreeR.zero_lt_one)
  have hrp := CNNA.QuietTerminal.pos_of_pos_square K.r hr hrq
  unfold D2AngleGlobal.ground
  rw [ref_one]
  change 𝟘 < omegaRealTwo*(K.r*((𝟙 + -K.l)*K.l))
  have ht : (𝟘 : F) < omegaRealTwo := by
    unfold omegaRealTwo
    exact c109_pos_add (TreeR.le_of_lt TreeR.zero_lt_one) TreeR.zero_lt_one
  exact TreeR.mul_pos ht (TreeR.mul_pos hrp hf)

theorem path_actual_frame (p : OmegaNode o) (b d : TreeN) (h : P b d)
    (x : Child (r248Arity b)) (ρ : R248Word b) (a e : F) :
    let K := r252PathData p b d h x ρ
    let z := pathRotation p b d h x ρ
    omegaHaarCompletion_responseStep p (r249Base p b) (r249Deep p b d (x::ρ)) (r252Plane K a e) =
      r252Plane K (r173RotationMul z (a,e)).1 (r173RotationMul z (a,e)).2 := by
  exact r240_mode_plane_step p (r249Base p b) (r249Deep p b d (x::ρ))
    (r252PathData p b d h x ρ).l (r252PathData p b d h x ρ).r (r252PathData p b d h x ρ).U
    (r252PathData p b d h x ρ).mode (r252PathData p b d h x ρ).norm a e

theorem path_rotation_attainment (p : OmegaNode o) (b d : TreeN) (h : P b d)
    (x : Child (r248Arity b)) (ρ : R248Word b) (n : TreeN) (hn : P o n) :
    ∃ w : C, G w ∧ ref w n=pathRotation p b d h x ρ ∧
      ∀ v : TreeN → C, (∀ j, G (v j)) → desired U v n=pathRotation p b d h x ρ →
        chordSum U (fun _ => w) n ≤ chordSum U v n :=
  signed_attainment_total true _ n hn (path_rotation_unit p b d h x ρ)
    (TreeR.le_of_lt (path_rotation_direction p b d h x ρ))

theorem path_rotation_direction_unique (p : OmegaNode o) (b d : TreeN) (h : P b d)
    (x : Child (r248Arity b)) (ρ : R248Word b) (i : Bool) :
    𝟘 ≤ gd i (pathRotation p b d h x ρ) (s o) → i=true := by
  intro hi
  cases i
  · have ho := opposite_ground true (pathRotation p b d h x ρ)
    change gd false (pathRotation p b d h x ρ) (s o) = -gd true (pathRotation p b d h x ρ) (s o) at ho
    rw [ho] at hi
    have hn := TreeR.neg_le_neg hi
    rw [neg_zero,neg_neg] at hn
    exact False.elim (TreeR.not_lt_of_le hn (path_rotation_direction p b d h x ρ))
  · rfl

def BankOptimal (z : C) (n : TreeN) (p : OmegaNode o) (c : CNNA.SixArm.Site)
    (b : TreeN) (u x : C) : Prop :=
    ∃ w : C, G w ∧ ref w n=z ∧ ∀ v : TreeN → C, (∀ j, G (v j)) → desired U v n=z →
          let t := turns u (fun _ => w)
          let a := turns u v
          CNNA.SixArm.bank p c (CNNA.SixArm.path p c b u (prepare p c b u x a n) n) =
            CNNA.SixArm.bank p c (CNNA.SixArm.path p c b u (prepare p c b u x t n) n) ∧
          inputPrefix (CNNA.SixArm.inlet p c (prepare p c b u x t n)) n ≤
            inputPrefix (CNNA.SixArm.inlet p c (prepare p c b u x a n)) n ∧
          (cl104Beta b*cl104Beta b)*inputPrefix (CNNA.SixArm.inlet p c (prepare p c b u x t n)) n =
            (natR n*baseCost b+cl104A b*(natR n*((𝟙+𝟙) + -((𝟙+𝟙)*w.1))))*D x

theorem lower_rotor_bank (r n : TreeN) (hn : P o n) (p : OmegaNode o) (c : CNNA.SixArm.Site)
    (b : TreeN) (u x : C) (hu : G u) :
    BankOptimal (CNNA.MomentGap.rotor r) n p c b u x :=
  signed_bank_attainment_total false _ n hn (CNNA.MomentGap.rotor_unit r)
    (TreeR.le_of_lt (lower_rotor_direction r)) p c b u x hu

theorem path_rotation_bank (p : OmegaNode o) (b d : TreeN) (h : P b d)
    (x : Child (r248Arity b)) (ρ : R248Word b) (n : TreeN) (hn : P o n)
    (p₀ : OmegaNode o) (c : CNNA.SixArm.Site) (r : TreeN) (u a : C) (hu : G u) :
    BankOptimal (pathRotation p b d h x ρ) n p₀ c r u a :=
  signed_bank_attainment_total true _ n hn (path_rotation_unit p b d h x ρ)
    (TreeR.le_of_lt (path_rotation_direction p b d h x ρ)) p₀ c r u a hu

def pathRotationName (b d : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) : CSeq QStar × CSeq QStar :=
  let l := r249Lambda b d (Word.depth (x :: ρ))
  let f := (𝟙 + -l)*l
  (constSeq ((𝟙+𝟙)*l + -𝟙),mulSeq (constSeq ((𝟙+𝟙)*f)) (sqrtName (constSeq (inv f))))

theorem path_rotation_val (p : OmegaNode o) (b d : TreeN) (h : P b d)
    (x : Child (r248Arity b)) (ρ : R248Word b) :
    value (pathRotationName b d x ρ) = pathRotation p b d h x ρ := by
  let l := r249Lambda b d (Word.depth (x :: ρ))
  let f := (𝟙 + -l)*l
  apply Prod.ext
  · change ofQ ((𝟙+𝟙)*l + -𝟙) = omegaRealTwo*ofQ l + -𝟙
    rw [ofQ_add,ofQ_mul,ofQ_add,ofQ_one,ofQ_neg,ofQ_one]
    rfl
  · change mkR (mulSeq (constSeq ((𝟙+𝟙)*f)) (sqrtName (constSeq (inv f)))) =
      omegaRealTwo*(r84C_sqrtR (ofQ (inv f))*((𝟙 + -ofQ l)*ofQ l))
    rw [← mul_mk,sqrt_name]
    change ofQ ((𝟙+𝟙)*f)*r84C_sqrtR (ofQ (inv f)) =
      omegaRealTwo*(r84C_sqrtR (ofQ (inv f))*((𝟙 + -ofQ l)*ofQ l))
    rw [ofQ_mul,ofQ_add,ofQ_one]
    have hf : ofQ f = (𝟙 + -ofQ l)*ofQ l := by rw [← ofQ_one,← ofQ_neg,← ofQ_add,← ofQ_mul]
    rw [hf,mul_assoc,mul_comm ((𝟙 + -ofQ l)*ofQ l)]
    rfl

theorem path_name_unit (p : OmegaNode o) (b d : TreeN) (h : P b d)
    (x : Child (r248Arity b)) (ρ : R248Word b) : G (value (pathRotationName b d x ρ)) := by
  rw [path_rotation_val p b d h x ρ]
  exact path_rotation_unit p b d h x ρ

theorem path_name_compatible (p : OmegaNode o) (b d : TreeN) (h : P b d)
    (x : Child (r248Arity b)) (ρ : R248Word b) :
    𝟘 ≤ gd true (value (pathRotationName b d x ρ)) (s o) := by
  rw [path_rotation_val p b d h x ρ]
  exact TreeR.le_of_lt (path_rotation_direction p b d h x ρ)

theorem path_bogenmass (p : OmegaNode o) (b d : TreeN) (h : P b d)
    (x : Child (r248Arity b)) (ρ : R248Word b) :
    ConvergesTo (fun n => natR n*D2Radian.ordinate true
      (rootLimit true (pathRotationName b d x ρ) n (path_name_unit p b d h x ρ) (path_name_compatible p b d h x ρ)))
      (pi*normalizedAngle (pathRotation p b d h x ρ).1) := by
  rw [← path_rotation_val p b d h x ρ]
  exact all_counts_bogenmass true (pathRotationName b d x ρ) (path_name_unit p b d h x ρ)
    (path_name_compatible p b d h x ρ)

theorem path_cost_limit (p : OmegaNode o) (b d : TreeN) (h : P b d)
    (x : Child (r248Arity b)) (ρ : R248Word b) (n : TreeN → TreeN) (hn : ∀ r, P o (n r))
    (u : C) (hu : G u) (τ g : F) (hi : g*τ=𝟙)
    (ht : ConvergesTo (fun r => EarlyInlet.scaledTime r (n r)) τ) :
    let θ := pi*normalizedAngle (pathRotation p b d h x ρ).1
    ∃ w : TreeN → C, (∀ r, G (w r) ∧ ref (w r) (n r)=pathRotation p b d h x ρ ∧
      ∀ v : TreeN → C, (∀ j, G (v j)) → desired U v (n r)=pathRotation p b d h x ρ →
        chordSum U (fun _ => w r) (n r) ≤ chordSum U v (n r)) ∧
      ConvergesTo (fun r => relativeCost u (w r) (n r) r)
        (ofQ (inv sixteenQ) * (τ * (oct * oct) + g*(θ*θ))) ∧
      ∀ (p₀ : OmegaNode o) (c : CNNA.SixArm.Site) (a : C),
      ConvergesTo (fun r => cost p₀ c r u a (turns u (fun _ => w r)) (n r))
        ((ofQ (inv sixteenQ) * (τ * (oct * oct) + g*(θ*θ)))*D a) := by
  rw [← path_rotation_val p b d h x ρ]
  exact attained_radian_limit true (pathRotationName b d x ρ) (path_name_unit p b d h x ρ)
    (path_name_compatible p b d h x ρ) n hn u hu τ g hi ht

end CNNA.D2NativeResponseOrientation
