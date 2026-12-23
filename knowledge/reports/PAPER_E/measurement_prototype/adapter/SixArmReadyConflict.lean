import ReadyReleaseAdapter

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront CNNA.PaperFO6Concurrent CNNA.PaperFNativeSampling
open CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN CNNA.DotDetectorPairTap

namespace CNNA.DotSixArmReadyConflict

local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "P" => omegaHaarCompletion_reminimize
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "Ready" => ffDRPPhaseReady

theorem storage_right_fixed (p : N) (c : Site) (j : TreeZ) :
    ffPairedLateralStep p c.g (right p c j) = right p c j := by
    have h₁ := ff_lateral_other_cut_fixed p c.g.first false c.k c.ko c.ki (right p c j)
    have h₂ := ff_lateral_other_cut_fixed p c.g.second false c.k c.lo c.li (right p c j)
    have h₃ : P p (ffBufferRead c.g.first.node c.g.first.arity c.k) (right p c j) = right p c j :=
      ff_buffer_read_same p c.g.first.node c.g.first.arity c.k (address j)
    have h₄ : P p (ffBufferRead c.g.second.node c.g.second.arity c.k) (right p c j) = right p c j :=
      ff_buffer_read_same p c.g.second.node c.g.second.arity c.k (address j)
    rw [h₃] at h₁
    rw [h₄] at h₂
    unfold ffPairedLateralStep
    rw [h₁,h₂]

theorem recordStep_right_read (p : N) (c : Site) (T : H p → H p) (j k : TreeZ) (x : H p) :
    B p (recordStep p c T j k x) (right p c j) = -B p (T x) (recR p c) := by
    have hh : B p (ffPairedLateralStep p c.g (tap p c j k (T x)))
        (ffPairedLateralStep p c.g (right p c j)) =
        B p (tap p c j k (T x)) (right p c j) := by
      unfold ffPairedLateralStep
      rw [ff_lateral_limit_pair,ff_lateral_limit_pair]
    rw [storage_right_fixed] at hh
    exact hh.trans (joint_reads p c j k (T x)).2.2.1

theorem ready_storage_alias (p : N) :
    Ready p six.g.first = A p (recR p six) (ffLateralIn p six.g.first o) := rfl

theorem ready_original_read (p : N) :
    B p (Ready p six.g.first) (recR p six) = 𝟙 := by
    rw [ready_storage_alias,omegaHaarCompletion_pair_add_left,recR_self]
    have h : B p (ffLateralIn p six.g.first o) (recR p six) = 𝟘 :=
      ff_buffer_arms_orthogonal p six.g.first.node six.g.first.arity six.g.first.inlet six.g.first.out
        (fun e => six.g.first.separate (congrArg Child.idx e.symm)) _ _
    rw [h,add_zero]

theorem ready_cell_dark (p : N) (i : TreeZ) :
    cell p six (Ready p six.g.first) i = czero := by
    rw [ready_storage_alias,read_add,recR_dark,zero_add_c]
    unfold cell probe
    rw [CSR.add_zero]
    apply Prod.ext
    · exact ff_buffer_arms_orthogonal p six.g.first.node six.g.first.arity six.g.first.inlet six.k
        (fun e => six.ki (congrArg Child.idx e.symm)) _ _
    · exact ff_buffer_arms_orthogonal p six.g.first.node six.g.first.arity six.g.first.inlet six.l
        (fun e => six.fi (congrArg Child.idx e.symm)) _ _

theorem no_input_emits {p : N} {z v : r173RotationCoord} {T R : H p → H p}
    (h : Native p six z v T R) (j k : TreeZ) :
    B p (recordStep p six T j k (Ready p six.g.first)) (right p six j) = -𝟙 := by
    rw [recordStep_right_read,fixed_dark h _ (ready_cell_dark p),ready_original_read]

theorem no_input_not_fixed {p : N} {z v : r173RotationCoord} {T R : H p → H p}
    (h : Native p six z v T R) (j k : TreeZ) :
    recordStep p six T j k (Ready p six.g.first) ≠ Ready p six.g.first := by
    intro he
    have hn := no_input_emits h j k
    rw [he] at hn
    have hzero := congrArg Prod.fst (ready_cell_dark p j)
    change B p (Ready p six.g.first) (right p six j) = 𝟘 at hzero
    rw [hzero] at hn
    have ht := TreeR.add_le_add_right (𝟙 : TreeR QStar) (TreeR.le_of_lt TreeR.zero_lt_one)
    rw [zero_add] at ht
    have hp := TreeR.zero_lt_one (K := QStar)
    have hbad := congrArg (fun x : TreeR QStar => x+𝟙) hn
    rw [zero_add,neg_add_cancel] at hbad
    rw [hbad] at hp
    exact TreeR.lt_irrefl _ hp

end CNNA.DotSixArmReadyConflict
