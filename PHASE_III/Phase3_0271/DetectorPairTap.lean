import Phase3_0271.BallisticRanging
import Phase3_0268.CellLinear

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN CNNA.PaperFNativeSampling
namespace CNNA.DotDetectorPairTap

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Q" => quarter
local notation "G" => r174AmbientRotation

variable (p : N) (c : Site)
def recR : H p := mode p c.g.first c.g.first.out TreeN.zero
def recL : H p := mode p c.g.first c.g.secondOut TreeN.zero

theorem recR_self : B p (recR p c) (recR p c) = 𝟙 :=
    (ff_buffer_arm_gram p c.g.first.node c.g.first.arity c.g.first.out).1 _
theorem recL_self : B p (recL p c) (recL p c) = 𝟙 :=
    (ff_buffer_arm_gram p c.g.first.node c.g.first.arity c.g.secondOut).1 _

private theorem recR_R (j : TreeZ) : B p (recR p c) (right p c j) = 𝟘 := by
    rw [omegaHaarCompletion_pair_comm]
    exact ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.k c.g.first.out
      (fun e => c.ko (congrArg Child.idx e)) _ _
private theorem recL_L (j : TreeZ) : B p (recL p c) (left p c j) = 𝟘 := by
    rw [omegaHaarCompletion_pair_comm]
    exact ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.l c.g.secondOut
      (fun e => c.so (congrArg Child.idx e)) _ _
private theorem recL_R (j : TreeZ) : B p (recL p c) (right p c j) = 𝟘 := by
    rw [omegaHaarCompletion_pair_comm]
    exact ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.k c.g.secondOut
      (fun e => c.lo (congrArg Child.idx e)) _ _
private theorem recR_L (j : TreeZ) : B p (recR p c) (left p c j) = 𝟘 := by
    rw [omegaHaarCompletion_pair_comm]
    exact ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.l c.g.first.out
      (fun e => c.fo (congrArg Child.idx e)) _ _
private theorem recR_recL : B p (recR p c) (recL p c) = 𝟘 :=
    ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.out c.g.secondOut
      (fun e => c.g.outOut (congrArg Child.idx e)) _ _

theorem frameR (j : TreeZ) : r170OrthonormalFrame p (right p c j) (recR p c) :=
    ⟨right_self p c j,recR_self p c,recR_R p c j⟩
theorem frameL (j : TreeZ) : r170OrthonormalFrame p (left p c j) (recL p c) :=
    ⟨left_self p c j,recL_self p c,recL_L p c j⟩

def tapR (j : TreeZ) (x : H p) := G p (right p c j) (recR p c) Q x
def tapL (j : TreeZ) (x : H p) := G p (left p c j) (recL p c) Q x
def tap (j k : TreeZ) (x : H p) := tapL p c k (tapR p c j x)

theorem tap_pair (j k : TreeZ) (x y : H p) :
    B p (tap p c j k x) (tap p c j k y) = B p x y := by
    unfold tap tapR tapL
    rw [r174AmbientRotation_pair p _ _ _ _ (frameL p c k) Q quarter_unit,
        r174AmbientRotation_pair p _ _ _ _ (frameR p c j) Q quarter_unit]

private theorem read_fixed (u v w x : H p) (hf : r170OrthonormalFrame p u v)
    (hu : B p w u = 𝟘) (hv : B p w v = 𝟘) :
    B p (G p u v Q x) w = B p x w := by
    have h := r174AmbientRotation_pair p u v x w hf Q quarter_unit
    rw [r174AmbientRotation_fixed_of_orthogonal p u v w Q hu hv] at h
    exact h

theorem joint_reads (j k : TreeZ) (x : H p) :
    B p (tap p c j k x) (recR p c) = B p x (right p c j) ∧
    B p (tap p c j k x) (recL p c) = B p x (left p c k) ∧
    B p (tap p c j k x) (right p c j) = -B p x (recR p c) ∧
    B p (tap p c j k x) (left p c k) = -B p x (recL p c) := by
    have hR := r174AmbientRotation_coord p _ _ x (frameR p c j) Q
    have hL := r174AmbientRotation_coord p _ _ (tapR p c j x) (frameL p c k) Q
    simp only [quarter,r173RotationMul,zero_mul,one_mul,zero_add,add_zero] at hR hL
    have hR₁ := congrArg Prod.fst hR
    have hR₂ := congrArg Prod.snd hR
    have hL₁ := congrArg Prod.fst hL
    have hL₂ := congrArg Prod.snd hL
    change B p (tapR p c j x) (right p c j) = -B p x (recR p c) at hR₁
    change B p (tapR p c j x) (recR p c) = B p x (right p c j) at hR₂
    change B p (tap p c j k x) (left p c k) = -B p (tapR p c j x) (recL p c) at hL₁
    change B p (tap p c j k x) (recL p c) = B p (tapR p c j x) (left p c k) at hL₂
    have hRa := read_fixed p _ _ (recR p c) (tapR p c j x) (frameL p c k) (recR_L p c k) (recR_recL p c)
    have hRb := read_fixed p _ _ (right p c j) (tapR p c j x) (frameL p c k)
      (rl p c j k) ((omegaHaarCompletion_pair_comm _ _ _).trans (recL_R p c j))
    have hLa := read_fixed p _ _ (recL p c) x (frameR p c j) (recL_R p c j)
      ((omegaHaarCompletion_pair_comm _ _ _).trans (recR_recL p c))
    have hLb := read_fixed p _ _ (left p c k) x (frameR p c j) (lr p c k j)
      ((omegaHaarCompletion_pair_comm _ _ _).trans (recR_L p c k))
    exact ⟨hRa.trans hR₂,hL₂.trans hLb,hRb.trans hR₁,hL₁.trans (congrArg Neg.neg hLa)⟩

theorem both_record (j k : TreeZ) (x : H p)
    (hr : B p x (right p c j) ≠ 𝟘) (hl : B p x (left p c k) ≠ 𝟘) :
    B p (tap p c j k x) (recR p c) ≠ 𝟘 ∧ B p (tap p c j k x) (recL p c) ≠ 𝟘 := by
    rw [(joint_reads p c j k x).1,(joint_reads p c j k x).2.1]
    exact ⟨hr,hl⟩

end CNNA.DotDetectorPairTap

namespace CNNA.DotDetectorPairTap
open CNNA.PaperEFront
local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "C" => r173RotationCoord
local notation "U" => r173RotationOne
local notation "B" => omegaHaarCompletion_pair
local notation "Zₙ" => TreeZ.ofN

theorem capture_after_flight {p : N} {c : Site} {T R : H p → H p}
    (h : Native p c U U T R) (j : TreeZ) (q : C) (n : TreeN) :
    let x := travel T (atom p c j q) n
    let y := tap p c (j+Zₙ n) (j+ -Zₙ n) x
    B p y (recR p c) = q.1 ∧ B p y (recL p c) = q.2 := by
    dsimp only
    rw [(joint_reads p c _ _ _).1,(joint_reads p c _ _ _).2.1]
    have hr := congrArg Prod.fst (transport h (atom p c j q) (j+Zₙ n) n)
    have hl := congrArg Prod.snd (transport h (atom p c j q) (j+ -Zₙ n) n)
    rw [add_assoc,add_neg_cancel,add_zero,atom_same] at hr
    rw [add_assoc j (-Zₙ n) (Zₙ n),neg_add_cancel,add_zero,atom_same] at hl
    simp only [cell,probe,add_zero] at hr hl
    exact ⟨hr,hl⟩

theorem passive_both_after_flight {p : N} {c : Site} {T R : H p → H p}
    (h : Native p c U U T R) (j : TreeZ) (q : C) (n : TreeN)
    (hq₁ : q.1 ≠ 𝟘) (hq₂ : q.2 ≠ 𝟘) :
    let y := tap p c (j+Zₙ n) (j+ -Zₙ n) (travel T (atom p c j q) n)
    B p y (recR p c) ≠ 𝟘 ∧ B p y (recL p c) ≠ 𝟘 := by
    dsimp only
    rw [(capture_after_flight h j q n).1,(capture_after_flight h j q n).2]
    exact ⟨hq₁,hq₂⟩

end CNNA.DotDetectorPairTap

namespace CNNA.DotDetectorPairTap

open CNNA.PaperEFront
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "C" => r173RotationCoord
local notation "B" => omegaHaarCompletion_pair
local notation "s" => TreeN.succ

theorem fixed_dark {p : N} {c : Site} {z v : C} {T R : H p → H p}
    (h : Native p c z v T R) (x : H p) (hx : ∀ i, cell p c x i = czero) :
    T x = x := by
    exact omegaHaarCompletion_limit_unique p _ _ _ (h.2.2.1 x)
      (p3c_eventual_constant_converges p _ _ TreeN.zero (fun w _ => by
        unfold word firstLayer
        rw [layer_fixed p c _ _ _ x hx,layer_fixed p c _ _ _ x hx]))

theorem recR_dark (p : N) (c : Site) (i : TreeZ) :
    cell p c (recR p c) i = czero := by
    unfold cell probe
    rw [CSR.add_zero,recR_R p c i,recR_L p c i]
    rfl

theorem recL_dark (p : N) (c : Site) (i : TreeZ) :
    cell p c (recL p c) i = czero := by
    unfold cell probe
    rw [CSR.add_zero,recL_R p c i,recL_L p c i]
    rfl

theorem fixed_receivers {p : N} {c : Site} {z v : C} {T R : H p → H p}
    (h : Native p c z v T R) :
    T (recR p c) = recR p c ∧ T (recL p c) = recL p c :=
    ⟨fixed_dark h _ (recR_dark p c),fixed_dark h _ (recL_dark p c)⟩

end CNNA.DotDetectorPairTap

namespace CNNA.DotDetectorPairTap

open CNNA.PaperEFront
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "C" => r173RotationCoord
local notation "B" => omegaHaarCompletion_pair
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero

def recordStep (p : N) (c : Site) (T : H p → H p) (j k : TreeZ) (x : H p) : H p :=
    ffPairedLateralStep p c.g (tap p c j k (T x))

theorem recordStep_pair (p : N) (c : Site) (T : H p → H p) (j k : TreeZ)
    (hp : ∀ x y, B p (T x) (T y) = B p x y) (x y : H p) :
    B p (recordStep p c T j k x) (recordStep p c T j k y) = B p x y := by
    unfold recordStep ffPairedLateralStep
    rw [ff_lateral_limit_pair,ff_lateral_limit_pair,tap_pair,hp]

theorem recordStep_write (p : N) (c : Site) (T : H p → H p) (j k : TreeZ) (x : H p) :
    B p (recordStep p c T j k x) (ffLateralOut p c.g.first (s o)) =
        B p (T x) (right p c j) ∧
    B p (recordStep p c T j k x) (ffLateralOut p c.g.second (s o)) =
        B p (T x) (left p c k) := by
    unfold recordStep
    rw [← (ff_paired_step_synchronous p c.g o).2.2.1,
        ← (ff_paired_step_synchronous p c.g o).2.2.2]
    unfold ffPairedLateralStep
    rw [ff_lateral_limit_pair,ff_lateral_limit_pair,ff_lateral_limit_pair,ff_lateral_limit_pair]
    exact ⟨(joint_reads p c j k (T x)).1,(joint_reads p c j k (T x)).2.1⟩

end CNNA.DotDetectorPairTap

namespace CNNA.DotDetectorPairTap
open CNNA.PaperEFront
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "C" => r173RotationCoord
local notation "B" => omegaHaarCompletion_pair
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "G" => r174AmbientRotation

theorem old_right_dark (p : N) (c : Site) (a : TreeN) (i : TreeZ) :
    cell p c (ffLateralOut p c.g.first a) i = czero := by
    unfold cell probe
    rw [CSR.add_zero]
    apply Prod.ext
    · exact ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.out c.k
        (fun e => c.ko (congrArg Child.idx e.symm)) _ _
    · exact ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.out c.l
        (fun e => c.fo (congrArg Child.idx e.symm)) _ _

theorem old_left_dark (p : N) (c : Site) (a : TreeN) (i : TreeZ) :
    cell p c (ffLateralOut p c.g.second a) i = czero := by
    unfold cell probe
    rw [CSR.add_zero]
    apply Prod.ext
    · exact ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.secondOut c.k
        (fun e => c.lo (congrArg Child.idx e.symm)) _ _
    · exact ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.secondOut c.l
        (fun e => c.so (congrArg Child.idx e.symm)) _ _

theorem tap_old_right (p : N) (c : Site) (j k : TreeZ) (x : H p) (a : TreeN) :
    B p (tap p c j k x) (ffLateralOut p c.g.first (s a)) =
        B p x (ffLateralOut p c.g.first (s a)) := by
    let w := ffLateralOut p c.g.first (s a)
    have hj : B p w (right p c j) = 𝟘 := congrArg Prod.fst (old_right_dark p c (s a) j)
    have hk : B p w (left p c k) = 𝟘 := by
      have hh := congrArg Prod.snd (old_right_dark p c (s a) k)
      change B p w (left p c (k+𝟘)) = 𝟘 at hh
      rwa [CSR.add_zero] at hh
    have hr : B p w (recR p c) = 𝟘 :=
      (ff_buffer_arm_gram p c.g.first.node c.g.first.arity c.g.first.out).2 _ _ (TreeN.succ_ne_zero a)
    have hl : B p w (recL p c) = 𝟘 :=
      ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.out c.g.secondOut
        (fun e => c.g.outOut (congrArg Child.idx e)) _ _
    exact (read_fixed p _ _ w (tapR p c j x) (frameL p c k) hk hl).trans
      (read_fixed p _ _ w x (frameR p c j) hj hr)

theorem tap_old_left (p : N) (c : Site) (j k : TreeZ) (x : H p) (a : TreeN) :
    B p (tap p c j k x) (ffLateralOut p c.g.second (s a)) =
        B p x (ffLateralOut p c.g.second (s a)) := by
    let w := ffLateralOut p c.g.second (s a)
    have hj : B p w (right p c j) = 𝟘 := congrArg Prod.fst (old_left_dark p c (s a) j)
    have hk : B p w (left p c k) = 𝟘 := by
      have hh := congrArg Prod.snd (old_left_dark p c (s a) k)
      change B p w (left p c (k+𝟘)) = 𝟘 at hh
      rwa [CSR.add_zero] at hh
    have hr : B p w (recR p c) = 𝟘 :=
      ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.secondOut c.g.first.out
        (fun e => c.g.outOut (congrArg Child.idx e.symm)) _ _
    have hl : B p w (recL p c) = 𝟘 :=
      (ff_buffer_arm_gram p c.g.first.node c.g.first.arity c.g.secondOut).2 _ _ (TreeN.succ_ne_zero a)
    exact (read_fixed p _ _ w (tapR p c j x) (frameL p c k) hk hl).trans
      (read_fixed p _ _ w x (frameR p c j) hj hr)

theorem recordStep_retained {p : N} {c : Site} {z v : C} {T R : H p → H p}
    (h : Native p c z v T R) (hp : ∀ x y, B p (T x) (T y) = B p x y)
    (j k : TreeZ) (x : H p) (a : TreeN) :
    B p (recordStep p c T j k x) (ffLateralOut p c.g.first (s (s a))) =
        B p x (ffLateralOut p c.g.first (s a)) ∧
    B p (recordStep p c T j k x) (ffLateralOut p c.g.second (s (s a))) =
        B p x (ffLateralOut p c.g.second (s a)) := by
    unfold recordStep
    rw [← (ff_paired_step_synchronous p c.g (s a)).2.2.1,
        ← (ff_paired_step_synchronous p c.g (s a)).2.2.2]
    unfold ffPairedLateralStep
    rw [ff_lateral_limit_pair,ff_lateral_limit_pair,ff_lateral_limit_pair,ff_lateral_limit_pair,
        tap_old_right,tap_old_left]
    constructor
    · have hh := hp x (ffLateralOut p c.g.first (s a))
      rw [fixed_dark h _ (old_right_dark p c (s a))] at hh
      exact hh
    · have hh := hp x (ffLateralOut p c.g.second (s a))
      rw [fixed_dark h _ (old_left_dark p c (s a))] at hh
      exact hh

end CNNA.DotDetectorPairTap

namespace CNNA.DotDetectorPairTap
open CNNA.PaperEFront CNNA.CellAutonomousStep CNNA.CellNamedLayer
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "C" => r173RotationCoord
local notation "B" => omegaHaarCompletion_pair
local notation "s" => TreeN.succ
local notation "U" => r173RotationOne

theorem native_pair {p : N} {c : Site} {z v : C} {T R : H p → H p}
    (h : Native p c z v T R) (hz : r173RotationUnit z) (hv : r173RotationUnit v) :
    ∀ x y, B p (T x) (T y) = B p x y := by
    obtain ⟨a,ha⟩ := TreeR.exists_rep z.1
    obtain ⟨b,hb⟩ := TreeR.exists_rep z.2
    obtain ⟨u,hu⟩ := TreeR.exists_rep v.1
    obtain ⟨w,hw⟩ := TreeR.exists_rep v.2
    have ez : coord a b = z := Prod.ext ha hb
    have ev : coord u w = v := Prod.ext hu hw
    have hza : r173RotationUnit (coord a b) := ez ▸ hz
    have hva : r173RotationUnit (coord u w) := ev ▸ hv
    have he := h.2.2.2.2 (step p c a b u w hza hva) (fun x => by
      rw [← ez,← ev]
      exact word_limit p c a b u w hza hva x)
    rw [← he]
    exact CNNA.CellLinear.pair p c a b u w hza hva

theorem protected_capture_history {p : N} {c : Site} {z v : C} {T R : H p → H p}
    (h : Native p c z v T R) (hz : r173RotationUnit z) (hv : r173RotationUnit v)
    (j k : TreeZ) (x : H p) (t a : TreeN) :
    let F := recordStep p c T j k
    B p (travel F x (s t+a)) (ffLateralOut p c.g.first (s a)) =
        B p (T (travel F x t)) (right p c j) ∧
    B p (travel F x (s t+a)) (ffLateralOut p c.g.second (s a)) =
        B p (T (travel F x t)) (left p c k) := by
    dsimp only
    induction a with
    | nil =>
      rw [show s t + ([] : TreeN) = s t from TreeN.add_zero _]
      exact recordStep_write p c T j k (travel (recordStep p c T j k) x t)
    | cons d a ih =>
      cases d
      rw [show s t + (UnitChild.only :: a) = s (s t+a) from TreeN.add_succ _ _]
      change B p (recordStep p c T j k (travel (recordStep p c T j k) x (s t+a))) (ffLateralOut p c.g.first (s (s a))) = _ ∧
        B p (recordStep p c T j k (travel (recordStep p c T j k) x (s t+a))) (ffLateralOut p c.g.second (s (s a))) = _
      rw [(recordStep_retained h (native_pair h hz hv) j k _ a).1,
          (recordStep_retained h (native_pair h hz hv) j k _ a).2]
      exact ih

theorem common_capture_exists (p : N) (c : Site) (j k : TreeZ) :
    ∃ T R : H p → H p,
      Native p c U U T R ∧
      (∀ x y, B p (recordStep p c T j k x) (recordStep p c T j k y) = B p x y) ∧
      (∀ x t a,
        let F := recordStep p c T j k
        B p (travel F x (s t+a)) (ffLateralOut p c.g.first (s a)) =
            B p (T (travel F x t)) (right p c j) ∧
        B p (travel F x (s t+a)) (ffLateralOut p c.g.second (s a)) =
            B p (T (travel F x t)) (left p c k)) := by
    obtain ⟨T,R,h,_⟩ := ballistic_exists p c
    exact ⟨T,R,h,recordStep_pair p c T j k (native_pair h r173Rotation_one_unit r173Rotation_one_unit),
      protected_capture_history h r173Rotation_one_unit r173Rotation_one_unit j k⟩

end CNNA.DotDetectorPairTap
