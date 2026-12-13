import Phase3_0178.GenesisRecordAperture
import Phase3_0149.BinaryTernaryMixedReadout
import Phase3_0115.PrimitiveObservation
import Phase3_0104.MixedWitness
import Phase3_0108.NestedTail
import RESEARCH_R240_ROTATION_ORDERS.R240_ModeTransfer

set_option maxHeartbeats 1500000

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open Energy

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "X" => ffLateralOut
local notation "Y" => ffLateralIn
local notation "U" => ffLateralLimit
local notation "F" => ffBufferRead
local notation "w" => p3jdSpineWord
private abbrev ffRecordRoot (g : FFLateralSite) := (F g.node g.arity g.out).root
private abbrev ffRecordZeroChild (g : FFLateralSite) : Child (r248Arity g.arity) :=
  Child.first (TreeN.zero_lt_succ (s g.arity))
local notation "v[" g "]" => ffRecordRoot g
local notation "c[" g "]" => ffRecordZeroChild g

def ffRecordForeign (g : FFLateralSite) (f : TreeN) : OmegaHaarAnchorIndex :=
  r249Deep v[g] g.arity f [c[g]]

def ffRecordAngle (g : FFLateralSite) (f : TreeN) : TreeR QStar := ofQ (r248CEnergy g.arity f)

def ffRecordTransverse (p : N) (g : FFLateralSite) (f : TreeN) : H p :=
  omegaHaarAngleTransverse p (ffRecordForeign g f) (ffRecordAngle g f) (X p g o)

def ffRecordMixedStep (p : N) (g : FFLateralSite) (f : TreeN) (x : H p) : H p :=
  U p g false (omegaHaarCompletion_responseStep p (F g.node g.arity g.out) (ffRecordForeign g f) x)

private theorem ffRecord_mouth_reanchor (p : N) (g : FFLateralSite) :
    X p g o = omegaHaarCompletion_rebase v[g] p (r249Eval v[g] g.arity [] c[g]) := by
  unfold ffLateralOut ffBufferMode p3jbBlock
  change omegaHaarCompletion_rebase g.node p (r249Eval g.node g.arity [g.out] c[g]) = _
  have hh : r249Eval g.node g.arity [g.out] c[g] =
      omegaHaarCompletion_rebase v[g] g.node (r249Eval v[g] g.arity [] c[g]) := by
    change r228Block g.node (r249Base g.node g.arity) [g.out] (r249Amplitude g.arity c[g]) =
      r248Ancestor g.node v[g] g.arity (r249Amplitude g.arity c[g])
    exact (r228_block_reanchor g.node (r249Base g.node g.arity) [g.out] (r249Amplitude g.arity c[g])
      (r249_amp_balanced _ _)).trans (r249_ancestor_rebase g.node v[g] g.arity _
        (r249_amp_balanced _ _)).symm
  rw [hh,omegaHaarCompletion_rebase_comp]

theorem ff_record_foreign_angle_mode (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) :
    OmegaHaarAngleMode p (F g.node g.arity g.out) (ffRecordForeign g f) (ffRecordAngle g f) (X p g o) := by
  refine ⟨ff_buffer_read_same p g.node g.arity g.out o,?_⟩
  rw [ffRecord_mouth_reanchor,← omegaHaarAngle_rebase,← omegaHaarCompletion_rebase_scale]
  apply congrArg (omegaHaarCompletion_rebase v[g] p)
  unfold omegaHaarAngle
  change P v[g] (r249Base v[g] g.arity)
    (P v[g] (OmegaHaarAnchorIndex.mk (omegaStep o v[g] c[g].idx) f)
      (P v[g] (r249Base v[g] g.arity) (r249Eval v[g] g.arity [] c[g]))) = _
  rw [r249_eval_fixed]
  have he := p3me_child_projection v[g] g.arity f hf c[g]
  change P v[g] (OmegaHaarAnchorIndex.mk (omegaStep o v[g] c[g].idx) f)
    (r249Eval v[g] g.arity [] c[g]) = _ at he
  rw [he,p3ncr_mixed_profile_root_projection]
  rfl

theorem ff_record_foreign_tail_fixed (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (n : TreeN) :
    P p (ffRecordForeign g f) (X p g (s n)) = X p g (s n) := by
  have ha : ffRecordForeign g f = r249Deep g.node g.arity f [c[g],g.out] := by
    exact congrArg (fun r => OmegaHaarAnchorIndex.mk r f)
      (omegaSelectedWordNode_appL o g.node [c[g]] [g.out]).symm
  unfold ffLateralOut ffBufferMode p3jbBlock
  rw [← omegaHaarCompletion_reminimize_rebase,ha]
  have hw : (ffBufferWord g.arity g.out (s n)).tail =
      appL (w g.arity n) [c[g],g.out] := by
    change appL (w g.arity (s n)) [g.out] = _
    have hs : s n = n + TreeN.one := (TreeN.add_one n).symm
    rw [hs,ff_joint_spine_word_append,appL_assoc]
    rfl
  rw [hw]
  exact congrArg (omegaHaarCompletion_rebase g.node p)
    (r249_block_below_fixed g.node g.arity f hf _ _ _ (r249_amp_balanced _ _))

theorem ff_record_mixed_passes_tail (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (n : TreeN) :
    ffRecordMixedStep p g f (X p g (s n)) = X p g (s (s n)) := by
  unfold ffRecordMixedStep omegaHaarCompletion_responseStep
  rw [r234_reflection_fixed p _ _ (ff_record_foreign_tail_fixed p g f hf n),
    r234_reflection_fixed p _ (X p g (s n)) (ff_buffer_read_same p g.node g.arity g.out (s n))]
  exact (ff_lateral_limit_arrows p g (s n)).2.1

theorem ff_record_mixed_tail_whole_orbit (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (n : TreeN) :
    cnnaMemory_iter p (ffRecordMixedStep p g f) n (X p g (s o)) = X p g (s n) := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change ffRecordMixedStep p g f (cnnaMemory_iter p (ffRecordMixedStep p g f) n (X p g (s o))) =
      X p g (s (s n))
    rw [ih,ff_record_mixed_passes_tail p g f hf]

theorem ff_record_foreign_transverse_dark (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) :
    P p (F g.node g.arity g.out) (ffRecordTransverse p g f) = Z p :=
  omegaHaarAngleTransverse_projector_zero p _ _ _ _ (ff_record_foreign_angle_mode p g f hf)

theorem ff_record_foreign_transverse_energy (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) :
    E p (ffRecordTransverse p g f) = (𝟙 + -ffRecordAngle g f) * ffRecordAngle g f := by
  rw [← omegaHaarCompletion_pair_self]
  have he := cnna_primitive_transverse_norm p _ _ _ _ (ff_record_foreign_angle_mode p g f hf)
  change B p (ffRecordTransverse p g f) (ffRecordTransverse p g f) = _ at he
  rw [he,show B p (X p g o) (X p g o) = 𝟙 from
    (ff_buffer_arm_gram p g.node g.arity g.out).1 o,mul_one]

private theorem ffRecord_foreign_inlet_disjoint (g : FFLateralSite) (f : TreeN) :
    R251EdgeDisjoint (ffRecordForeign g f) (F g.node g.arity g.inlet) := by
  apply r188SeparatedCones_disjoint
  intro x hx
  obtain ⟨t,ht⟩ := hx.1
  have hh : OmegaInCone o (omegaStep o g.node g.out.idx) x := by
    refine ⟨t ++ [c[g].idx],?_⟩
    rw [← omega_descend_comp]
    exact ht
  exact omega_distinct_child_cones o g.node g.out.idx g.inlet.idx g.separate x ⟨hh,hx.2⟩

theorem ff_record_foreign_shadow_transport_fixed (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) : U p g false (ffRecordTransverse p g f) = ffRecordTransverse p g f := by
  apply ff_lateral_limit_off_bank
  intro j
  have hx : P p (F g.node g.arity g.out) (X p g j) = X p g j :=
    ff_buffer_read_same p g.node g.arity g.out j
  have hy : P p (F g.node g.arity g.inlet) (Y p g j) = Y p g j :=
    ff_buffer_read_same p g.node g.arity g.inlet j
  have hyq : P p (ffRecordForeign g f) (Y p g j) = Z p := by
    rw [← hy]
    exact omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ (ffRecord_foreign_inlet_disjoint g f)
  have hc : B p (Y p g j) (X p g o) = 𝟘 :=
    ff_buffer_arms_orthogonal p g.node g.arity g.inlet g.out
      (fun he => g.separate (congrArg Child.idx he).symm) j o
  constructor
  · rw [← hx,omegaHaarCompletion_reminimize_selfAdjoint,ff_record_foreign_transverse_dark p g f hf,
      omegaHaarCompletion_pair_zero_right]
  · unfold ffRecordTransverse omegaHaarAngleTransverse
    rw [omegaHaarCompletion_pair_difference_right,← omegaHaarCompletion_reminimize_selfAdjoint,
      hyq,omegaHaarCompletion_pair_zero_left,omegaHaarCompletion_pair_scale_right,hc,mul_zero,
      neg_zero,add_zero]

def ffRecordSelfAmplitude (g : FFLateralSite) (f : TreeN) : TreeR QStar :=
  omegaRealTwo * ffRecordAngle g f + -𝟙

theorem ff_record_mixed_mouth_decomposition (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) :
    ffRecordMixedStep p g f (X p g o) =
      A p (S p (ffRecordSelfAmplitude g f) (X p g (s o))) (S p (-omegaRealTwo) (ffRecordTransverse p g f)) := by
  have he : omegaHaarCompletion_responseStep p (F g.node g.arity g.out) (ffRecordForeign g f) (X p g o) =
      A p (S p (ffRecordSelfAmplitude g f) (X p g o)) (S p (-omegaRealTwo) (ffRecordTransverse p g f)) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [r240_mode_step_U_pair p _ _ _ _ z (ff_record_foreign_angle_mode p g f hf),
      omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,neg_mul]
    rfl
  unfold ffRecordMixedStep
  rw [he,ff_lateral_limit_add,ff_lateral_limit_scale,ff_lateral_limit_scale,
    (ff_lateral_limit_arrows p g o).2.1,ff_record_foreign_shadow_transport_fixed p g f hf]

theorem ff_record_mixed_shadow_decomposition (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) :
    ffRecordMixedStep p g f (ffRecordTransverse p g f) =
      A p (S p (omegaRealTwo*((𝟙 + -ffRecordAngle g f)*ffRecordAngle g f)) (X p g (s o)))
        (S p (ffRecordSelfAmplitude g f) (ffRecordTransverse p g f)) := by
  have he : omegaHaarCompletion_responseStep p (F g.node g.arity g.out) (ffRecordForeign g f)
      (ffRecordTransverse p g f) =
      A p (S p (omegaRealTwo*((𝟙 + -ffRecordAngle g f)*ffRecordAngle g f)) (X p g o))
        (S p (ffRecordSelfAmplitude g f) (ffRecordTransverse p g f)) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    change B p z (omegaHaarCompletion_responseStep p (F g.node g.arity g.out) (ffRecordForeign g f)
      (omegaHaarAngleTransverse p (ffRecordForeign g f) (ffRecordAngle g f) (X p g o))) = _
    rw [r240_mode_step_Z_pair p _ _ _ _ z (ff_record_foreign_angle_mode p g f hf),
      omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right]
    rfl
  unfold ffRecordMixedStep
  rw [he,ff_lateral_limit_add,ff_lateral_limit_scale,ff_lateral_limit_scale,
    (ff_lateral_limit_arrows p g o).2.1,ff_record_foreign_shadow_transport_fixed p g f hf]

theorem ff_record_mixed_first_regional_energy (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) :
    E p (P p (F g.node g.arity g.out) (ffRecordMixedStep p g f (X p g o))) =
      ffRecordSelfAmplitude g f * ffRecordSelfAmplitude g f := by
  rw [ff_record_mixed_mouth_decomposition p g f hf,omegaHaarCompletion_reminimize_add,
    omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
    show P p (F g.node g.arity g.out) (X p g (s o)) = X p g (s o) from
      ff_buffer_read_same p g.node g.arity g.out (s o),
    ff_record_foreign_transverse_dark p g f hf,omegaHaarCompletion_scale_zeroVector,
    omegaHaarCompletion_add_zero,omegaHaarCompletion_energy_scale,← omegaHaarCompletion_pair_self,
    show B p (X p g (s o)) (X p g (s o)) = 𝟙 from
      (ff_buffer_arm_gram p g.node g.arity g.out).1 (s o),mul_one]

theorem ff_record_binary_ternary_angle (g : FFLateralSite) (hg : g.arity = o) :
    ffRecordAngle g TreeN.one = ofQ (eps (K := QStar) (s (s TreeN.one))) := by
  unfold ffRecordAngle
  rw [hg]
  exact congrArg ofQ cnna107_binary_ternary_energy

private theorem ffRecord_mixed_add (p : N) (g : FFLateralSite) (f : TreeN) (x y : H p) :
    ffRecordMixedStep p g f (A p x y) = A p (ffRecordMixedStep p g f x) (ffRecordMixedStep p g f y) := by
  unfold ffRecordMixedStep
  rw [show omegaHaarCompletion_responseStep p (F g.node g.arity g.out) (ffRecordForeign g f) (A p x y) =
    A p (omegaHaarCompletion_responseStep p (F g.node g.arity g.out) (ffRecordForeign g f) x)
      (omegaHaarCompletion_responseStep p (F g.node g.arity g.out) (ffRecordForeign g f) y) from
    r247_iter_add_vec p _ _ TreeN.one x y,ff_lateral_limit_add]

private theorem ffRecord_mixed_scale (p : N) (g : FFLateralSite) (f : TreeN) (t : TreeR QStar) (x : H p) :
    ffRecordMixedStep p g f (S p t x) = S p t (ffRecordMixedStep p g f x) := by
  unfold ffRecordMixedStep
  rw [show omegaHaarCompletion_responseStep p (F g.node g.arity g.out) (ffRecordForeign g f) (S p t x) =
    S p t (omegaHaarCompletion_responseStep p (F g.node g.arity g.out) (ffRecordForeign g f) x) from
    r247_iter_scale p _ _ TreeN.one x t,ff_lateral_limit_scale]

private inductive FFMixedTail (p : N) (g : FFLateralSite) : H p → Prop
  | mode (n : TreeN) (t : TreeR QStar) : FFMixedTail p g (S p t (X p g (s n)))
  | add {x y : H p} : FFMixedTail p g x → FFMixedTail p g y → FFMixedTail p g (A p x y)

private theorem ffRecord_tail_retained (p : N) (g : FFLateralSite) {x : H p} (hx : FFMixedTail p g x) :
    P p (F g.node g.arity g.out) x = x := by
  induction hx with
  | mode n t =>
    rw [omegaHaarCompletion_reminimize_scale,show P p (F g.node g.arity g.out) (X p g (s n)) =
      X p g (s n) from ff_buffer_read_same p g.node g.arity g.out (s n)]
  | add _ _ h₁ h₂ =>
    rw [omegaHaarCompletion_reminimize_add,h₁,h₂]

private theorem ffRecord_tail_invariant (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) {x : H p} (hx : FFMixedTail p g x) :
    FFMixedTail p g (ffRecordMixedStep p g f x) := by
  induction hx with
  | mode n t =>
    rw [ffRecord_mixed_scale,ff_record_mixed_passes_tail p g f hf]
    exact .mode (s n) t
  | add _ _ h₁ h₂ =>
    rw [ffRecord_mixed_add]
    exact .add h₁ h₂

def ffRecordShadowAmplitude (g : FFLateralSite) (f : TreeN) : TreeN → TreeR QStar
  | .zero => -omegaRealTwo
  | .succ n => ffRecordShadowAmplitude g f n * ffRecordSelfAmplitude g f

private theorem ffRecord_mixed_orbit_split (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (n : TreeN) :
    ∃ x, FFMixedTail p g x ∧ cnnaMemory_iter p (ffRecordMixedStep p g f) (s n) (X p g o) =
      A p x (S p (ffRecordShadowAmplitude g f n) (ffRecordTransverse p g f)) := by
  induction n with
  | nil =>
    exact ⟨_, .mode o (ffRecordSelfAmplitude g f),ff_record_mixed_mouth_decomposition p g f hf⟩
  | cons u n ih =>
    cases u
    obtain ⟨x,hx,he⟩ := ih
    let t := ffRecordShadowAmplitude g f n
    let d := omegaRealTwo*((𝟙 + -ffRecordAngle g f)*ffRecordAngle g f)
    refine ⟨A p (ffRecordMixedStep p g f x) (S p (t*d) (X p g (s o))),
      .add (ffRecord_tail_invariant p g f hf hx) (.mode o (t*d)),?_⟩
    change ffRecordMixedStep p g f (cnnaMemory_iter p (ffRecordMixedStep p g f) (s n) (X p g o)) = _
    rw [he,ffRecord_mixed_add,ffRecord_mixed_scale,ff_record_mixed_shadow_decomposition p g f hf,
      omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,
      omegaHaarCompletion_add_assoc]
    rfl

theorem ff_record_mixed_all_age_exterior (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (n : TreeN) :
    omegaHaarCompletion_residual p (F g.node g.arity g.out)
      (cnnaMemory_iter p (ffRecordMixedStep p g f) (s n) (X p g o)) =
      S p (ffRecordShadowAmplitude g f n) (ffRecordTransverse p g f) := by
  obtain ⟨x,hx,he⟩ := ffRecord_mixed_orbit_split p g f hf n
  rw [he]
  change D p (A p x (S p (ffRecordShadowAmplitude g f n) (ffRecordTransverse p g f)))
    (P p (F g.node g.arity g.out) (A p x (S p (ffRecordShadowAmplitude g f n)
      (ffRecordTransverse p g f)))) = _
  rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
    ffRecord_tail_retained p g hx,ff_record_foreign_transverse_dark p g f hf,
    omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
    add_comm (B p z x),add_assoc,add_neg_cancel,add_zero]

theorem ff_record_mixed_all_age_exterior_energy (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (n : TreeN) :
    E p (omegaHaarCompletion_residual p (F g.node g.arity g.out)
      (cnnaMemory_iter p (ffRecordMixedStep p g f) (s n) (X p g o))) =
      (ffRecordShadowAmplitude g f n * ffRecordShadowAmplitude g f n) *
        ((𝟙 + -ffRecordAngle g f)*ffRecordAngle g f) := by
  rw [ff_record_mixed_all_age_exterior p g f hf,omegaHaarCompletion_energy_scale,
    ff_record_foreign_transverse_energy p g f hf]

theorem ff_record_mixed_global_energy (p : N) (g : FFLateralSite) (f : TreeN) (x : H p) (n : TreeN) :
    E p (cnnaMemory_iter p (ffRecordMixedStep p g f) n x) = E p x := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change E p (ffRecordMixedStep p g f (cnnaMemory_iter p (ffRecordMixedStep p g f) n x)) = _
    unfold ffRecordMixedStep
    rw [ff_lateral_limit_energy,omegaHaarCompletion_responseStep_energy]
    exact ih

theorem ff_record_mixed_regional_balance (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (n : TreeN) :
    E p (P p (F g.node g.arity g.out) (cnnaMemory_iter p (ffRecordMixedStep p g f) (s n) (X p g o))) +
      (ffRecordShadowAmplitude g f n * ffRecordShadowAmplitude g f n) *
        ((𝟙 + -ffRecordAngle g f)*ffRecordAngle g f) = 𝟙 := by
  have he := omegaHaarCompletion_reminimize_pythagoras p (F g.node g.arity g.out)
    (cnnaMemory_iter p (ffRecordMixedStep p g f) (s n) (X p g o))
  have hu : E p (X p g o) = 𝟙 := by
    rw [← omegaHaarCompletion_pair_self]
    exact (ff_buffer_arm_gram p g.node g.arity g.out).1 o
  rw [ff_record_mixed_global_energy,hu,ff_record_mixed_all_age_exterior_energy p g f hf] at he
  exact he.symm

private theorem ffRecord_window_add (p : N) (g : FFLateralSite) (k : TreeN) (x y : H p) :
    ffRecordAperture p g k (A p x y) = A p (ffRecordAperture p g k x) (ffRecordAperture p g k y) := by
  unfold ffRecordAperture
  rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add]
  apply omegaHaarCompletion_pair_ext p
  intro z
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right]
  rw [neg_add,add_assoc,add_assoc,add_left_comm (B p z (P p (F g.node g.arity g.out) y))]

private theorem ffRecord_window_scale (p : N) (g : FFLateralSite) (k : TreeN) (t : TreeR QStar) (x : H p) :
    ffRecordAperture p g k (S p t x) = S p t (ffRecordAperture p g k x) := by
  unfold ffRecordAperture
  rw [omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale]
  apply omegaHaarCompletion_pair_ext p
  intro z
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]
  rw [left_distrib,mul_neg]

private theorem ffRecord_window_hides_shadow (p : N) (g : FFLateralSite) (f k : TreeN)
    (hf : TreeN.PathLE g.arity f) : ffRecordAperture p g k (ffRecordTransverse p g f) = Z p := by
  have hp := ff_record_foreign_transverse_dark p g f hf
  have hq : P p (ffTailArm g.node g.arity g.out k) (ffRecordTransverse p g f) = Z p := by
    rw [← omegaHaarCompletion_reminimize_nested_down p _ _ (ff_record_aperture_cuts_nested g k),
      hp,omegaHaarCompletion_reminimize_zero]
  unfold ffRecordAperture
  rw [hp,hq]
  exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

private theorem ffRecord_window_loses_old_tail (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) {x : H p} (hx : FFMixedTail p g x) :
    ffRecordAperture p g (s (s o)) (ffRecordMixedStep p g f x) = Z p := by
  induction hx with
  | mode n t =>
    rw [ffRecord_mixed_scale,ff_record_mixed_passes_tail p g f hf,ffRecord_window_scale,
      ff_record_aperture_after_exit p g (s (s o)) (s (s n)) (TreeN.PathLE.succ_le UnitChild.only UnitChild.only (TreeN.PathLE.succ_le UnitChild.only UnitChild.only (TreeN.zero_le n))),
      omegaHaarCompletion_scale_zeroVector]
  | add _ _ h₁ h₂ =>
    rw [ffRecord_mixed_add,ffRecord_window_add,h₁,h₂,omegaHaarCompletion_zero_add]

theorem ff_record_two_cell_window_late_echo (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (n : TreeN) :
    ffRecordAperture p g (s (s o)) (cnnaMemory_iter p (ffRecordMixedStep p g f) (s (s n)) (X p g o)) =
      S p (ffRecordShadowAmplitude g f n * (omegaRealTwo*((𝟙 + -ffRecordAngle g f)*ffRecordAngle g f)))
        (X p g (s o)) := by
  obtain ⟨x,hx,he⟩ := ffRecord_mixed_orbit_split p g f hf n
  change ffRecordAperture p g (s (s o)) (ffRecordMixedStep p g f
    (cnnaMemory_iter p (ffRecordMixedStep p g f) (s n) (X p g o))) = _
  rw [he,ffRecord_mixed_add,ffRecord_mixed_scale,ff_record_mixed_shadow_decomposition p g f hf,
    omegaHaarCompletion_scale_add,ffRecord_window_add,ffRecord_window_add,
    ffRecord_window_loses_old_tail p g f hf hx]
  simp only [ffRecord_window_scale,
    ffRecord_window_hides_shadow p g f _ hf,omegaHaarCompletion_scale_zeroVector,
    ff_record_aperture_before_exit p g _ _ (TreeN.lt_succ_self (s o)),
    omegaHaarCompletion_zero_add,omegaHaarCompletion_add_zero,omegaHaarCompletion_scale_mul]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_record_foreign_angle_mode
#print axioms LocalStar.Rootless.ff_record_foreign_tail_fixed
#print axioms LocalStar.Rootless.ff_record_mixed_passes_tail
#print axioms LocalStar.Rootless.ff_record_mixed_tail_whole_orbit
#print axioms LocalStar.Rootless.ff_record_foreign_transverse_dark
#print axioms LocalStar.Rootless.ff_record_foreign_transverse_energy
#print axioms LocalStar.Rootless.ff_record_foreign_shadow_transport_fixed
#print axioms LocalStar.Rootless.ff_record_mixed_mouth_decomposition
#print axioms LocalStar.Rootless.ff_record_mixed_shadow_decomposition
#print axioms LocalStar.Rootless.ff_record_mixed_first_regional_energy
#print axioms LocalStar.Rootless.ff_record_binary_ternary_angle
#print axioms LocalStar.Rootless.ff_record_mixed_all_age_exterior
#print axioms LocalStar.Rootless.ff_record_mixed_all_age_exterior_energy
#print axioms LocalStar.Rootless.ff_record_mixed_global_energy
#print axioms LocalStar.Rootless.ff_record_mixed_regional_balance
#print axioms LocalStar.Rootless.ff_record_two_cell_window_late_echo
