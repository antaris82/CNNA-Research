import SixArmReadyConflict

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront CNNA.PaperFO6Concurrent CNNA.PaperFNativeSampling
open CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN CNNA.DotDetectorPairTap
open CNNA.DotSixArmReadyConflict
namespace CNNA.DotCoupledTrace

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "P" => omegaHaarCompletion_reminimize
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "Zₙ" => TreeZ.ofN
local notation "U" => r173RotationOne

theorem storage_left_fixed (p : N) (c : Site) (j : TreeZ) :
    ffPairedLateralStep p c.g (left p c j) = left p c j := by
    have h₁ := ff_lateral_other_cut_fixed p c.g.first false c.l c.fo c.fi (left p c j)
    have h₂ := ff_lateral_other_cut_fixed p c.g.second false c.l c.so c.si (left p c j)
    have h₃ : P p (ffBufferRead c.g.first.node c.g.first.arity c.l) (left p c j) = left p c j :=
      ff_buffer_read_same p c.g.first.node c.g.first.arity c.l (address j)
    have h₄ : P p (ffBufferRead c.g.second.node c.g.second.arity c.l) (left p c j) = left p c j :=
      ff_buffer_read_same p c.g.second.node c.g.second.arity c.l (address j)
    rw [h₃] at h₁
    rw [h₄] at h₂
    unfold ffPairedLateralStep
    rw [h₁,h₂]

private theorem fixed_read (p : N) (u v w x : H p) (h : r170OrthonormalFrame p u v)
    (hu : B p w u=𝟘) (hv : B p w v=𝟘) :
    B p (r174AmbientRotation p u v quarter x) w = B p x w := by
    have h₁ := r174AmbientRotation_pair p u v x w h quarter quarter_unit
    rw [r174AmbientRotation_fixed_of_orthogonal p u v w quarter hu hv] at h₁
    exact h₁

theorem tap_right_other (p : N) (c : Site) (j k i : TreeZ) (h : i ≠ j) (x : H p) :
    B p (tap p c j k x) (right p c i) = B p x (right p c i) := by
    have hr : B p (right p c i) (recR p c) = 𝟘 :=
      ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.k c.g.first.out
        (fun e => c.ko (congrArg Child.idx e)) _ _
    have hl : B p (right p c i) (recL p c) = 𝟘 :=
      ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.k c.g.secondOut
        (fun e => c.lo (congrArg Child.idx e)) _ _
    exact (fixed_read p _ _ _ (tapR p c j x) (frameL p c k) (rl p c i k) hl).trans
      (fixed_read p _ _ _ x (frameR p c j) (right_off p c h) hr)

theorem tap_left_other (p : N) (c : Site) (j k i : TreeZ) (h : i ≠ k) (x : H p) :
    B p (tap p c j k x) (left p c i) = B p x (left p c i) := by
    have hr : B p (left p c i) (recR p c) = 𝟘 :=
      ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.l c.g.first.out
        (fun e => c.fo (congrArg Child.idx e)) _ _
    have hl : B p (left p c i) (recL p c) = 𝟘 :=
      ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.l c.g.secondOut
        (fun e => c.so (congrArg Child.idx e)) _ _
    exact (fixed_read p _ _ _ (tapR p c j x) (frameL p c k) (left_off p c h) hl).trans
      (fixed_read p _ _ _ x (frameR p c j) (lr p c i j) hr)

theorem step_right_other (p : N) (c : Site) (T : H p → H p) (j k i : TreeZ)
    (h : i ≠ j) (x : H p) :
    B p (recordStep p c T j k x) (right p c i) = B p (T x) (right p c i) := by
    have hh : B p (ffPairedLateralStep p c.g (tap p c j k (T x)))
        (ffPairedLateralStep p c.g (right p c i)) =
        B p (tap p c j k (T x)) (right p c i) := by
      unfold ffPairedLateralStep
      rw [ff_lateral_limit_pair,ff_lateral_limit_pair]
    rw [storage_right_fixed] at hh
    exact hh.trans (tap_right_other p c j k i h (T x))

theorem step_left_other (p : N) (c : Site) (T : H p → H p) (j k i : TreeZ)
    (h : i ≠ k) (x : H p) :
    B p (recordStep p c T j k x) (left p c i) = B p (T x) (left p c i) := by
    have hh : B p (ffPairedLateralStep p c.g (tap p c j k (T x)))
        (ffPairedLateralStep p c.g (left p c i)) =
        B p (tap p c j k (T x)) (left p c i) := by
      unfold ffPairedLateralStep
      rw [ff_lateral_limit_pair,ff_lateral_limit_pair]
    rw [storage_left_fixed] at hh
    exact hh.trans (tap_left_other p c j k i h (T x))

theorem free_right_step {p : N} {c : Site} {T R : H p → H p}
    (h : Native p c U U T R) (i : TreeZ) (x : H p) :
    B p (T x) (right p c i) = B p x (right p c (i+ -Zₙ (s o))) := by
    have hh := congrArg Prod.fst (transport h x i (s o))
    exact hh

theorem free_left_step {p : N} {c : Site} {T R : H p → H p}
    (h : Native p c U U T R) (i : TreeZ) (x : H p) :
    B p (T x) (left p c i) = B p x (left p c (i+Zₙ (s o))) := by
    have hh := congrArg Prod.snd (transport h x i (s o))
    simp only [cell,probe,add_zero] at hh
    exact hh

private theorem right_before_ne (j : TreeZ) (a : TreeN) : j+ -Zₙ (s a) ≠ j := by
    intro he
    have hh : -Zₙ (s a) = 𝟘 := CRing.add_left_cancel (he.trans (CSR.add_zero _).symm)
    have hh' := congrArg Neg.neg hh
    rw [neg_neg,neg_zero] at hh'
    exact TreeZ.ofN_ne_zero (TreeN.zero_lt_succ a) hh'

private theorem left_before_ne (k : TreeZ) (a : TreeN) : k+Zₙ (s a) ≠ k := by
    intro he
    exact TreeZ.ofN_ne_zero (TreeN.zero_lt_succ a) (CRing.add_left_cancel (he.trans (CSR.add_zero _).symm))

theorem right_upstream {p : N} {c : Site} {T R : H p → H p}
    (h : Native p c U U T R) (j k : TreeZ) (x : H p) (n a : TreeN) :
    B p (travel (recordStep p c T j k) x n) (right p c (j+ -Zₙ (s a))) =
    B p x (right p c (j+ -Zₙ (s a+n))) := by
    induction n generalizing a with
    | nil =>
      change B p x (right p c (j+ -Zₙ (s a))) = B p x (right p c (j+ -Zₙ (s a+o)))
      rw [TreeN.add_zero]
    | cons d n ih =>
      cases d
      change B p (recordStep p c T j k (travel (recordStep p c T j k) x n))
          (right p c (j+ -Zₙ (s a))) = B p x (right p c (j+ -Zₙ (s a+s n)))
      rw [step_right_other p c T j k _ (right_before_ne j a),free_right_step h]
      rw [add_assoc,← neg_add,← TreeZ.ofN_add,show s a+s o = s (s a) from by rw [TreeN.add_succ,TreeN.add_zero],ih (s a),TreeN.succ_add (s a) n,
          TreeN.add_succ]

theorem left_upstream {p : N} {c : Site} {T R : H p → H p}
    (h : Native p c U U T R) (j k : TreeZ) (x : H p) (n a : TreeN) :
    B p (travel (recordStep p c T j k) x n) (left p c (k+Zₙ (s a))) =
    B p x (left p c (k+Zₙ (s a+n))) := by
    induction n generalizing a with
    | nil =>
      change B p x (left p c (k+Zₙ (s a))) = B p x (left p c (k+Zₙ (s a+o)))
      rw [TreeN.add_zero]
    | cons d n ih =>
      cases d
      change B p (recordStep p c T j k (travel (recordStep p c T j k) x n))
          (left p c (k+Zₙ (s a))) = B p x (left p c (k+Zₙ (s a+s n)))
      rw [step_left_other p c T j k _ (left_before_ne k a),free_left_step h]
      rw [add_assoc,← TreeZ.ofN_add,show s a+s o = s (s a) from by rw [TreeN.add_succ,TreeN.add_zero],ih (s a),TreeN.succ_add (s a) n,
          TreeN.add_succ]

theorem incident_same_as_free {p : N} {c : Site} {T R : H p → H p}
    (h : Native p c U U T R) (j k : TreeZ) (x : H p) (n : TreeN) :
    let W := recordStep p c T j k
    B p (T (travel W x n)) (right p c j) = B p (travel T x (s n)) (right p c j) ∧
    B p (T (travel W x n)) (left p c k) = B p (travel T x (s n)) (left p c k) := by
    dsimp only
    rw [free_right_step h,free_left_step h,right_upstream h j k x n o,left_upstream h j k x n o]
    rw [TreeN.succ_add,TreeN.zero_add]
    constructor
    · exact (congrArg Prod.fst (transport h x j (s n))).symm
    · have hh := congrArg Prod.snd (transport h x k (s n))
      simp only [cell,probe,add_zero] at hh
      exact hh.symm

theorem actual_capture_matches_free {p : N} {c : Site} {T R : H p → H p}
    (h : Native p c U U T R) (j k : TreeZ) (x : H p) (n a : TreeN) :
    let W := recordStep p c T j k
    B p (travel W x (s n+a)) (ffLateralOut p c.g.first (s a)) =
        B p (travel T x (s n)) (right p c j) ∧
    B p (travel W x (s n+a)) (ffLateralOut p c.g.second (s a)) =
        B p (travel T x (s n)) (left p c k) := by
    have h₁ := protected_capture_history h r173Rotation_one_unit r173Rotation_one_unit j k x n a
    have h₂ := incident_same_as_free h j k x n
    exact ⟨h₁.1.trans h₂.1,h₁.2.trans h₂.2⟩

end CNNA.DotCoupledTrace
