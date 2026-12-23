import ExclusiveProjectionBudget

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront CNNA.PaperFO6Concurrent CNNA.PaperFNativeSampling
open CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN CNNA.DotDetectorPairTap
open CNNA.TwinMirror CNNA.DotDisjointPhaseLayout
namespace CNNA.DotPhaseCaptureAdapter

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "E" => omegaHaarCompletion_energy
local notation "S" => omegaHaarCompletion_scale
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "Q" => quarter

def halfRoot : F := r84C_sqrtR c109Half

theorem halfRoot_square : halfRoot*halfRoot=c109Half :=
    r84C_sqrtR_square _ (TreeR.le_of_lt c109_half_pos)

def armUnit (p : N) := S p halfRoot (armed p)
def receiptUnit (p : N) := S p halfRoot (receipt p)
def feedMode (p : N) := ffLateralOut p leftSite.g.first (s o)

theorem feed_self (p : N) : B p (feedMode p) (feedMode p)=𝟙 :=
    (ff_buffer_arm_gram p leftSite.g.first.node leftSite.g.first.arity leftSite.g.first.out).1 _

theorem arm_unit (p : N) : B p (armUnit p) (armUnit p)=𝟙 := by
    unfold armUnit
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
      (aux_gram p).2.1,← mul_assoc,halfRoot_square,left_distrib,mul_one,c109_half_double]

theorem receipt_unit (p : N) : B p (receiptUnit p) (receiptUnit p)=𝟙 := by
    unfold receiptUnit
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
      (aux_gram p).2.2.1,← mul_assoc,halfRoot_square,left_distrib,mul_one,c109_half_double]

private theorem arm_feed (p : N) : B p (armUnit p) (feedMode p)=𝟘 := by
    unfold armUnit armed aux feedMode
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_difference_left]
    have h₁ : B p (mode p leftSite.g.first cg o) (ffLateralOut p leftSite.g.first (s o))=𝟘 :=
      ff_buffer_arms_orthogonal p leftSite.g.first.node width cg ca (by decide +kernel) _ _
    have h₂ : B p (mode p leftSite.g.first ch o) (ffLateralOut p leftSite.g.first (s o))=𝟘 :=
      ff_buffer_arms_orthogonal p leftSite.g.first.node width ch ca (by decide +kernel) _ _
    rw [h₁,h₂,neg_zero,add_zero,mul_zero]

private theorem ready_feed (p : N) : B p (CNNA.DotDisjointPhaseLayout.ready p) (feedMode p)=𝟘 := by
    unfold CNNA.DotDisjointPhaseLayout.ready aux feedMode
    rw [omegaHaarCompletion_pair_add_left]
    have h₁ : B p (mode p leftSite.g.first cg o) (ffLateralOut p leftSite.g.first (s o))=𝟘 :=
      ff_buffer_arms_orthogonal p leftSite.g.first.node width cg ca (by decide +kernel) _ _
    have h₂ : B p (mode p leftSite.g.first ch o) (ffLateralOut p leftSite.g.first (s o))=𝟘 :=
      ff_buffer_arms_orthogonal p leftSite.g.first.node width ch ca (by decide +kernel) _ _
    rw [h₁,h₂,zero_add]

private theorem ready_arm (p : N) : B p (CNNA.DotDisjointPhaseLayout.ready p) (armUnit p)=𝟘 := by
    unfold armUnit
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm,
      (aux_gram p).2.2.2.2.1,mul_zero]

theorem arm_frame (p : N) : r170OrthonormalFrame p (feedMode p) (armUnit p) :=
    ⟨feed_self p,arm_unit p,arm_feed p⟩

def armGate (p : N) (x : H p) :=
    r174AmbientRotation p (feedMode p) (armUnit p) Q x

theorem armGate_pair (p : N) (x y : H p) : B p (armGate p x) (armGate p y)=B p x y :=
    r174AmbientRotation_pair p _ _ x y (arm_frame p) Q quarter_unit

theorem armGate_read (p : N) (x : H p) :
    B p (armGate p x) (armUnit p)=B p x (feedMode p) := by
    have hh := congrArg Prod.snd
      (r174AmbientRotation_coord p (feedMode p) (armUnit p) x (arm_frame p) Q)
    change B p (armGate p x) (armUnit p)=_ at hh
    simp only [quarter,r173RotationMul,one_mul,zero_mul,add_zero] at hh
    exact hh

theorem armGate_ready (p : N) : armGate p (CNNA.DotDisjointPhaseLayout.ready p)=CNNA.DotDisjointPhaseLayout.ready p :=
    r174AmbientRotation_fixed_of_orthogonal p _ _ _ Q (ready_feed p) (ready_arm p)

theorem release_armUnit (p : N) : release p (armUnit p)=receiptUnit p := by
    have hh := release_action p 𝟘 halfRoot 𝟘
    simp only [omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add,
        omegaHaarCompletion_add_zero] at hh
    exact hh

def phaseCapture (p : N) (T : H p → H p) (j k : TreeZ) (x : H p) : H p :=
    release p (armGate p (recordStep p leftSite T j k x))

theorem phaseCapture_pair {p : N} {z v : r173RotationCoord} {T R : H p → H p}
    (h : Native p leftSite z v T R) (hz : r173RotationUnit z) (hv : r173RotationUnit v)
    (j k : TreeZ) (x y : H p) :
    B p (phaseCapture p T j k x) (phaseCapture p T j k y)=B p x y := by
    unfold phaseCapture
    rw [release_pair,armGate_pair,recordStep_pair p leftSite T j k (native_pair h hz hv)]

theorem phaseCapture_read (p : N) (T : H p → H p) (j k : TreeZ) (x : H p) :
    B p (phaseCapture p T j k x) (receiptUnit p)=B p (T x) (right p leftSite j) := by
    unfold phaseCapture
    rw [← release_armUnit p,release_pair,armGate_read]
    exact (recordStep_write p leftSite T j k x).1

theorem phaseCapture_no_input {p : N} {z v : r173RotationCoord} {T R : H p → H p}
    (h : Native p leftSite z v T R) (j k : TreeZ) :
    phaseCapture p T j k (CNNA.DotDisjointPhaseLayout.ready p)=CNNA.DotDisjointPhaseLayout.ready p := by
    unfold phaseCapture
    rw [quiet_ready_fixed h,armGate_ready,release_ready_fixed]

theorem phaseCapture_ready_overlap {p : N} {z v : r173RotationCoord} {T R : H p → H p}
    (h : Native p leftSite z v T R) (hz : r173RotationUnit z) (hv : r173RotationUnit v)
    (j k : TreeZ) (u : H p) (hu : B p (CNNA.DotDisjointPhaseLayout.ready p) u=𝟘) :
    B p (CNNA.DotDisjointPhaseLayout.ready p) (phaseCapture p T j k (A p (CNNA.DotDisjointPhaseLayout.ready p) u)) = 𝟙+𝟙 := by
    have hh := CNNA.DotReadyReleaseAdapter.same_ready_overlap p (phaseCapture p T j k)
        (phaseCapture_pair h hz hv j k) (CNNA.DotDisjointPhaseLayout.ready p) u (phaseCapture_no_input h j k) hu
    rw [← omegaHaarCompletion_pair_self,(aux_gram p).1] at hh
    exact hh

end CNNA.DotPhaseCaptureAdapter

namespace CNNA.DotPhaseCaptureAdapter
local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "E" => omegaHaarCompletion_energy

theorem phaseCapture_no_debit {p : N} {z v : r173RotationCoord} {T R : H p → H p}
    (h : Native p leftSite z v T R) (hz : r173RotationUnit z) (hv : r173RotationUnit v)
    (j k : TreeZ) (u : H p) :
    E p (D p (phaseCapture p T j k (A p (CNNA.DotDisjointPhaseLayout.ready p) u))
          (CNNA.DotDisjointPhaseLayout.ready p)) = E p u := by
    have hh := CNNA.DotExclusiveSeedBudget.pair_distance p (phaseCapture p T j k)
        (phaseCapture_pair h hz hv j k) (A p (CNNA.DotDisjointPhaseLayout.ready p) u)
        (CNNA.DotDisjointPhaseLayout.ready p)
    rw [phaseCapture_no_input h j k] at hh
    have hc : D p (A p (CNNA.DotDisjointPhaseLayout.ready p) u) (CNNA.DotDisjointPhaseLayout.ready p)=u := by
      apply omegaHaarCompletion_pair_ext p
      intro w
      rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        add_comm (B p w (CNNA.DotDisjointPhaseLayout.ready p)),add_assoc,add_neg_cancel,add_zero]
    rw [hc] at hh
    exact hh

theorem phaseCapture_receipt_budget {p : N} {z v : r173RotationCoord} {T R : H p → H p}
    (h : Native p leftSite z v T R) (hz : r173RotationUnit z) (hv : r173RotationUnit v)
    (j k : TreeZ) (u : H p) :
    let a := B p (phaseCapture p T j k (A p (CNNA.DotDisjointPhaseLayout.ready p) u)) (receiptUnit p)
    a*a ≤ E p u := by
    dsimp only
    have hr : B p (CNNA.DotDisjointPhaseLayout.ready p) (receiptUnit p)=𝟘 := by
      unfold receiptUnit
      rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm,
          (aux_gram p).2.2.2.2.2,mul_zero]
    have hc := r61C_haarPair_cauchySchwarz p
      (D p (phaseCapture p T j k (A p (CNNA.DotDisjointPhaseLayout.ready p) u))
       (CNNA.DotDisjointPhaseLayout.ready p)) (receiptUnit p)
    rw [omegaHaarCompletion_pair_difference_left,hr,neg_zero,add_zero,
        receipt_unit, mul_one,omegaHaarCompletion_pair_self,phaseCapture_no_debit h hz hv j k] at hc
    exact hc

end CNNA.DotPhaseCaptureAdapter
