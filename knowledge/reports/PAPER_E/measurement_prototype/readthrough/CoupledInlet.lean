import CoupledTrace
import FrontShift

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperEFront CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap

namespace CNNA.PaperECapture

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "Z" => TreeZ.ofN
local notation "U" => r173RotationOne
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "S" => ffPairedLateralStep
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

variable (p : N) (c : Site)
local notation "Y" => ffLateralIn
local notation "X" => ffLateralOut

theorem foreign_dark (e : Child (r248Arity c.g.first.arity)) (a : TreeN)
    (hk : c.k.idx ≠ e.idx) (hl : c.l.idx ≠ e.idx) (i : TreeZ) :
    cell p c (mode p c.g.first e a) i = czero := by
  unfold cell probe
  rw [CSR.add_zero]
  apply Prod.ext
  · exact ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity e c.k
      (fun he => hk (congrArg Child.idx he.symm)) _ _
  · exact ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity e c.l
      (fun he => hl (congrArg Child.idx he.symm)) _ _

theorem test_dark (f : Profile) (L : List TreeZ) (x : H p) (h : ∀ i, cell p c x i = czero) :
    B p x (inject p c f L) = 𝟘 := by
  rw [omegaHaarCompletion_pair_comm,inject_test]
  induction L with
  | nil => rfl
  | cons i l ih => rw [pairing,h i,ih,czero,mul_zero,mul_zero,zero_add,zero_add]

theorem injection_ready (f : Profile) (L : List TreeZ) :
    ready p c (inject p c f L) := by
  constructor
  · intro a
    exact ⟨test_dark p c f L _ (foreign_dark p c _ a c.ki c.fi),
           test_dark p c f L _ (foreign_dark p c _ a c.li c.si)⟩
  · exact ⟨test_dark p c f L _ (recR_dark p c),test_dark p c f L _ (recL_dark p c)⟩

theorem input_step (a : TreeN) :
    S p c.g (Y p c.g.first (s a)) = Y p c.g.first a ∧
    S p c.g (Y p c.g.second (s a)) = Y p c.g.second a := by
  have he : ffLateralLimit p c.g.first false (Y p c.g.second (s a)) = Y p c.g.second (s a) :=
    mode_fixed p c.g.first c.g.secondIn (Ne.symm c.g.outIn) (Ne.symm c.g.inIn) _
  unfold ffPairedLateralStep
  rw [(ff_lateral_limit_arrows p c.g.first a).2.2.1,he]
  exact ⟨mode_fixed p c.g.second c.g.first.inlet c.g.inOut c.g.inIn _,
    (ff_lateral_limit_arrows p c.g.second a).2.2.1⟩

variable {p c} {T R : H p → H p} (hh : Native p c U U T R)
include hh

theorem inlets (j k : TreeZ) (a : TreeN) :
    let W := recordStep p c T j k
    W (Y p c.g.first a) = S p c.g (Y p c.g.first a) ∧
    W (Y p c.g.second a) = S p c.g (Y p c.g.second a) := by
  have aux (e : Child (r248Arity c.g.first.arity))
      (hk : c.k.idx ≠ e.idx) (hl : c.l.idx ≠ e.idx)
      (hx : c.g.first.out.idx ≠ e.idx) (hy : c.g.secondOut.idx ≠ e.idx) :
      let y := mode p c.g.first e a
      recordStep p c T j k y = S p c.g y := by
    have d := foreign_dark p c e a hk hl
    have dl := congrArg Prod.snd (d k)
    unfold cell probe at dl
    rw [add_zero] at dl
    dsimp only [recordStep]
    rw [fixed_dark hh _ d,tap_fixed _ _ _ _ _ (congrArg Prod.fst (d j)) dl]
    · exact ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity e c.g.first.out
        (fun h => hx (congrArg Child.idx h.symm)) _ _
    · exact ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity e c.g.secondOut
        (fun h => hy (congrArg Child.idx h.symm)) _ _
  exact ⟨aux _ c.ki c.fi c.g.first.separate (Ne.symm c.g.inOut),
    aux _ c.li c.si c.g.outIn c.g.secondSeparate⟩

theorem refreshed (j k : TreeZ) (x : H p) (h : clean p c.toPorts x) :
    ready p c (recordStep p c T j k x) := by
  have pair := recordStep_pair p c T j k (native_pair hh r173Rotation_one_unit r173Rotation_one_unit)
  constructor
  · intro a
    have h₁ := pair (Y p c.g.first (s a)) x
    have h₂ := pair (Y p c.g.second (s a)) x
    rw [(inlets hh j k _).1,(input_step p c _).1,(h (s a)).1] at h₁
    rw [(inlets hh j k _).2,(input_step p c _).2,(h (s a)).2] at h₂
    exact ⟨h₁,h₂⟩
  · have h₁ := pair (Y p c.g.first o) x
    have h₂ := pair (Y p c.g.second o) x
    rw [(inlets hh j k _).1,(ff_paired_step_synchronous p c.g o).1,(h o).1] at h₁
    rw [(inlets hh j k _).2,(ff_paired_step_synchronous p c.g o).2.1,(h o).2] at h₂
    exact ⟨h₁,h₂⟩

theorem maintained (j k : TreeZ) (x : H p) (h : ready p c x) (t : TreeN) :
    ready p c (travel (recordStep p c T j k) x t) := by
  induction t with
  | nil => exact h
  | cons u t ih =>
    cases u
    exact refreshed hh j k _ ih.1

theorem no_return (j k : TreeZ) (x : H p) (h : ready p c x) :
    B p (recordStep p c T j k x) (right p c j) = 𝟘 ∧
    B p (recordStep p c T j k x) (left p c k) = 𝟘 := by
  have hr := native_pair hh r173Rotation_one_unit r173Rotation_one_unit (recR p c) x
  have hl := native_pair hh r173Rotation_one_unit r173Rotation_one_unit (recL p c) x
  rw [(fixed_receivers hh).1,omegaHaarCompletion_pair_comm] at hr
  rw [(fixed_receivers hh).2,omegaHaarCompletion_pair_comm] at hl
  have k₁ : B p (T x) (recR p c) = 𝟘 := hr.trans h.2.1
  have k₂ : B p (T x) (recL p c) = 𝟘 := hl.trans h.2.2
  have same (w : H p) (hw : S p c.g w = w) :
      B p (recordStep p c T j k x) w = B p (tap p c j k (T x)) w := by
    have he : B p (recordStep p c T j k x) (S p c.g w) = B p (tap p c j k (T x)) w := by
      unfold recordStep ffPairedLateralStep
      rw [ff_lateral_limit_pair,ff_lateral_limit_pair]
    rwa [hw] at he
  rw [same _ (lanes_fixed p c j).1,same _ (lanes_fixed p c k).2,
    (joint_reads p c j k (T x)).2.2.1,(joint_reads p c j k (T x)).2.2.2,k₁,k₂,neg_zero]
  exact ⟨rfl,rfl⟩

end CNNA.PaperECapture
