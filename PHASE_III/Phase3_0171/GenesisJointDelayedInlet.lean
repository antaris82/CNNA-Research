import Phase3_0170.GenesisJointComposition
import Phase3_0105.Memory

open CSR CRing TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "K" => p3arK
local notation "A" => (fun (t : TreeZ) (b : TreeN) =>
  (OmegaHaarAnchorIndex.mk (OmegaNode.spine t) b))
local notation "F" => p3selTransport (-TreeZ.oneZ)
local notation "G" => p3selTransport TreeZ.oneZ
local notation "I" => cnnaMemory_iter
local notation "j" => TreeZ.oneZ
local notation "X" => ffJointDefect

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

private theorem ff_delay_nested (z : TreeZ) (b : TreeN) :
    OmegaHaarAnchorLE (A (z+j) b) (A z b) :=
  p3gp_anchor_le (OmegaNode.spine z) b TreeN.zero (TreeN.zero_lt_succ _)

private theorem ff_delay_child_dark (p : N) (z : TreeZ) (b : TreeN) (x : H p)
    (hx : P p (A z b) x = Z p) : P p (A (z+j) b) x = Z p := by
  have hh := omegaHaarCompletion_reminimize_nested_down p _ _ (ff_delay_nested z b) x
  rw [hx,omegaHaarCompletion_reminimize_zero] at hh
  exact hh.symm

private theorem ff_delay_back_cov (p : N) (z : TreeZ) (b : TreeN) (x : H p) :
    P p (A z b) (G p x) = G p (P p (A (z+j) b) x) := by
  have hh := congrArg (G p) (p3ar_projection_shift p z b (G p x))
  rw [p3ar_BU,p3ar_UB] at hh
  exact hh

private theorem ff_delay_back_dark (p : N) (z : TreeZ) (b : TreeN) (x : H p)
    (hx : P p (A (z+j) b) x = Z p) : P p (A z b) (G p x) = Z p := by
  rw [ff_delay_back_cov,hx,p3ar_transport_zero]

private theorem ff_delay_layer_dark (p : N) (z : TreeZ) (b : TreeN) (x : H p)
    (hx : P p (A z b) x = Z p) : K p z b x = Z p := by
  change omegaHaarCompletion_difference p (P p (A z b) x) (P p (A (z+j) b) x) = _
  rw [hx,ff_delay_child_dark p z b x hx,p3gp_difference_zero_right]

theorem ff_joint_gate_dark_escape_pass (p : N) (z : TreeZ) (b n : TreeN) (x : H p)
    (hx : P p (A z b) x = Z p) : ffJointGate p z b n x = x := by
  apply ff_joint_swap_pass
  · unfold ffJointDefect
    rw [p3mx_L_adj]
    change B p (p3jdDefectVector p z b n) (K p z b x) = 𝟘
    rw [ff_delay_layer_dark p z b x hx,omegaHaarCompletion_pair_zero_right]
  · unfold ffJointDefect
    rw [p3mx_L_adj]
    change B p (p3jdDefectVector p z b n) (p3aoG p z b x) = 𝟘
    unfold p3aoG
    rw [p3ao_layer_back_transport,ff_delay_layer_dark p (z+j) b x
      (ff_delay_child_dark p z b x hx),p3ar_transport_zero,omegaHaarCompletion_pair_zero_right]

def ffJointDelayedStep (p : N) (z : TreeZ) (b n m : TreeN) (x : H p) : H p :=
  F p (F p (ffJointGate p z b m (ffJointGate p z b n x)))

def ffJointInlet (p : N) (z : TreeZ) (b a : TreeN) (d : TreeN) : H p :=
  I p (fun x => G p (G p x)) d (X p z b false a)

theorem ff_joint_inlet_dark (p : N) (z : TreeZ) (b a d : TreeN) :
    P p (A z b) (ffJointInlet p z b a (TreeN.succ d)) = Z p := by
  induction d with
  | nil =>
    change P p (A z b) (G p (G p (X p z b false a))) = Z p
    have hc : X p z b false a = p3jdDefectVector p z b a :=
      p3jd_defect_fixes p z b a
    rw [hc]
    apply ff_delay_back_dark
    exact ff_delay_child_dark p z b _ (ff_delay_back_dark p z b _ (p3jd_forward_child_dark p z b a))
  | cons c d ih =>
    cases c
    change P p (A z b) (G p (G p (ffJointInlet p z b a (TreeN.succ d)))) = Z p
    apply ff_delay_back_dark
    exact ff_delay_child_dark p z b _ (ff_delay_back_dark p z b _ (ff_delay_child_dark p z b _ ih))

theorem ff_joint_inlet_unit (p : N) (z : TreeZ) (b a d : TreeN) :
    B p (ffJointInlet p z b a d) (ffJointInlet p z b a d) = 𝟙 := by
  induction d with
  | nil =>
    change B p (X p z b false a) (X p z b false a) = 𝟙
    rw [ff_joint_defect_gram,ite_eq_left (rfl : false = false),ite_eq_left (rfl : a = a)]
  | cons c d ih =>
    cases c
    change B p (G p (G p (ffJointInlet p z b a d))) (G p (G p (ffJointInlet p z b a d))) = 𝟙
    rw [p3sel_transport_pair,p3sel_transport_pair,ih]

theorem ff_joint_inlet_step (p : N) (z : TreeZ) (b n m a d : TreeN) :
    ffJointDelayedStep p z b n m (ffJointInlet p z b a (TreeN.succ d)) =
      ffJointInlet p z b a d := by
  have hd := ff_joint_inlet_dark p z b a d
  unfold ffJointDelayedStep
  rw [ff_joint_gate_dark_escape_pass p z b n _ hd,ff_joint_gate_dark_escape_pass p z b m _ hd]
  change F p (F p (G p (G p (ffJointInlet p z b a d)))) = _
  rw [p3ar_UB,p3ar_UB]

private theorem ff_delay_iter_add (p : N) (U : H p → H p) (k d : TreeN) (x : H p) :
    I p U (k+d) x = I p U k (I p U d x) := by
  induction k with
  | nil => rfl
  | cons c k ih =>
    cases c
    change U (I p U (k+d) x) = U (I p U k (I p U d x))
    rw [ih]

theorem ff_joint_inlet_countdown (p : N) (z : TreeZ) (b n m a k d : TreeN) :
    I p (ffJointDelayedStep p z b n m) k (ffJointInlet p z b a (k+d)) =
      ffJointInlet p z b a d := by
  induction k generalizing d with
  | nil => rfl
  | cons c k ih =>
    cases c
    change ffJointDelayedStep p z b n m
      (I p (ffJointDelayedStep p z b n m) k (ffJointInlet p z b a (TreeN.succ (k+d)))) = _
    rw [← TreeN.add_succ,ih (TreeN.succ d),ff_joint_inlet_step]

theorem ff_joint_inlet_tail (p : N) (z : TreeZ) (b n m a d k : TreeN) :
    I p (ffJointDelayedStep p z b n m) (k+d) (ffJointInlet p z b a d) =
      I p (ffJointDelayedStep p z b n m) k (X p z b false a) := by
  have h := ff_joint_inlet_countdown p z b n m a d TreeN.zero
  rw [TreeN.add_zero] at h
  rw [ff_delay_iter_add,h]
  rfl

theorem ff_joint_inlet_prehistory (p : N) (z : TreeZ) (b n m a k d : TreeN)
    (v : H p) (hv : P p (A z b) v = v) :
    B p v (I p (ffJointDelayedStep p z b n m) k
      (ffJointInlet p z b a (k+TreeN.succ d))) = 𝟘 := by
  rw [ff_joint_inlet_countdown]
  calc
    B p v (ffJointInlet p z b a (TreeN.succ d)) =
        B p (P p (A z b) v) (ffJointInlet p z b a (TreeN.succ d)) :=
      congrArg (fun x => B p x _) hv.symm
    _ = 𝟘 := by
      rw [omegaHaarCompletion_reminimize_selfAdjoint,ff_joint_inlet_dark,
        omegaHaarCompletion_pair_zero_right]

theorem ff_joint_inlet_full_cut_history (p : N) (z : TreeZ) (b n m a k d : TreeN) :
    P p (A z b) (I p (ffJointDelayedStep p z b n m) k
      (ffJointInlet p z b a (k+TreeN.succ d))) = Z p := by
  rw [ff_joint_inlet_countdown,ff_joint_inlet_dark]

theorem ff_joint_inlet_orthogonal_prepared (p : N) (z : TreeZ) (b a e d : TreeN) :
    B p (X p z b false e) (ffJointInlet p z b a (TreeN.succ d)) = 𝟘 := by
  have he : X p z b false e = p3jdDefectVector p z b e := p3jd_defect_fixes p z b e
  rw [he,← p3jd_parent_fixes p z b e,omegaHaarCompletion_reminimize_selfAdjoint,
    ff_joint_inlet_dark,omegaHaarCompletion_pair_zero_right]

theorem ff_joint_delay_selected_output (p : N) (z : TreeZ) (b n m d : TreeN) (hn : m ≠ n) :
    I p (ffJointDelayedStep p z b n m) (TreeN.succ d) (ffJointInlet p z b n d) =
      F p (F p (X p z b true n)) := by
  change I p (ffJointDelayedStep p z b n m) (TreeN.one + d) (ffJointInlet p z b n d) = _
  rw [ff_joint_inlet_tail]
  change ffJointDelayedStep p z b n m (X p z b false n) = _
  unfold ffJointDelayedStep
  rw [ff_joint_gate_select,ff_joint_gate_pass p z b m n hn true]

theorem ff_joint_delay_selected_pointer (p : N) (z : TreeZ) (b n m d : TreeN) (hn : m ≠ n) :
    let v := I p (ffJointDelayedStep p z b n m) (TreeN.succ d) (ffJointInlet p z b n d)
    K p (((z+j)+j)+j) b v = v ∧ B p v v = 𝟙 := by
  dsimp only
  rw [ff_joint_delay_selected_output p z b n m d hn]
  constructor
  · rw [← p3ao_layer_transport,← p3ao_layer_transport,ff_joint_pointer_fixed]
  · rw [p3sel_transport_pair,p3sel_transport_pair,ff_joint_defect_gram,
      ite_eq_left (rfl : true = true),ite_eq_left (rfl : n = n)]

private theorem ff_delay_parent_fixed (p : N) (z : TreeZ) (b : TreeN) (x : H p)
    (hx : P p (A (z+j) b) x = x) : P p (A z b) x = x := by
  have hh := omegaHaarCompletion_reminimize_nested_up p _ _ (ff_delay_nested z b) x
  rw [hx] at hh
  exact hh

private theorem ff_delay_layer_deep (p : N) (z : TreeZ) (b : TreeN) (x : H p)
    (hx : P p (A (z+j) b) x = x) : K p z b x = Z p := by
  change omegaHaarCompletion_difference p (P p (A z b) x) (P p (A (z+j) b) x) = _
  rw [ff_delay_parent_fixed p z b x hx,hx]
  apply omegaHaarCompletion_pair_ext p
  intro w
  rw [omegaHaarCompletion_pair_difference_right,add_neg_cancel,omegaHaarCompletion_pair_zero_right]

theorem ff_joint_gate_deep_pass (p : N) (z : TreeZ) (b n : TreeN) (x : H p)
    (hx : P p (A ((z+j)+j) b) x = x) : ffJointGate p z b n x = x := by
  apply ff_joint_swap_pass
  · unfold ffJointDefect
    rw [p3mx_L_adj]
    change B p (p3jdDefectVector p z b n) (K p z b x) = 𝟘
    rw [ff_delay_layer_deep p z b x (ff_delay_parent_fixed p (z+j) b x hx),
      omegaHaarCompletion_pair_zero_right]
  · unfold ffJointDefect
    rw [p3mx_L_adj]
    change B p (p3jdDefectVector p z b n) (p3aoG p z b x) = 𝟘
    unfold p3aoG
    rw [p3ao_layer_back_transport,ff_delay_layer_deep p (z+j) b x hx,
      p3ar_transport_zero,omegaHaarCompletion_pair_zero_right]

private theorem ff_delay_shift_keeps (p : N) (t : TreeZ) (b : TreeN) (x : H p)
    (hx : P p (A t b) x = x) : P p (A t b) (F p x) = F p x := by
  apply ff_delay_parent_fixed
  rw [← p3ar_projection_shift,hx]

theorem ff_joint_deep_iter_transport (p : N) (z : TreeZ) (b n m k : TreeN) (x : H p)
    (hx : P p (A ((z+j)+j) b) x = x) :
    let T := fun v => F p (F p v)
    I p (ffJointDelayedStep p z b n m) k x = I p T k x ∧
      P p (A ((z+j)+j) b) (I p T k x) = I p T k x := by
  dsimp only
  induction k with
  | nil => exact ⟨rfl,hx⟩
  | cons c k ih =>
    cases c
    let T := fun v => F p (F p v)
    let y := I p T k x
    change ffJointDelayedStep p z b n m (I p (ffJointDelayedStep p z b n m) k x) = T y ∧
      P p (A ((z+j)+j) b) (T y) = T y
    rw [ih.1]
    constructor
    · unfold ffJointDelayedStep
      rw [ff_joint_gate_deep_pass p z b n y ih.2,ff_joint_gate_deep_pass p z b m y ih.2]
    · exact ff_delay_shift_keeps p ((z+j)+j) b (F p y)
        (ff_delay_shift_keeps p ((z+j)+j) b y ih.2)

theorem ff_joint_delayed_post_write (p : N) (z : TreeZ) (b n m d k : TreeN) (hn : m ≠ n) :
    I p (ffJointDelayedStep p z b n m) (k+TreeN.succ d) (ffJointInlet p z b n d) =
      I p (fun v => F p (F p v)) k (F p (F p (X p z b true n))) := by
  let v := I p (ffJointDelayedStep p z b n m) (TreeN.succ d) (ffJointInlet p z b n d)
  have hv := (ff_joint_delay_selected_pointer p z b n m d hn).1
  change K p (((z+j)+j)+j) b v = v at hv
  have hp := ((p3ar_relative_kernel p (((z+j)+j)+j) b v).mp hv).1
  have hy := ff_delay_parent_fixed p ((z+j)+j) b v hp
  rw [ff_delay_iter_add]
  change I p (ffJointDelayedStep p z b n m) k v = _
  rw [(ff_joint_deep_iter_transport p z b n m k v hy).1]
  unfold v
  rw [ff_joint_delay_selected_output p z b n m d hn]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_joint_gate_dark_escape_pass
#print axioms LocalStar.Rootless.ff_joint_inlet_dark
#print axioms LocalStar.Rootless.ff_joint_inlet_unit
#print axioms LocalStar.Rootless.ff_joint_inlet_step
#print axioms LocalStar.Rootless.ff_joint_inlet_countdown
#print axioms LocalStar.Rootless.ff_joint_inlet_tail
#print axioms LocalStar.Rootless.ff_joint_inlet_prehistory
#print axioms LocalStar.Rootless.ff_joint_inlet_full_cut_history
#print axioms LocalStar.Rootless.ff_joint_inlet_orthogonal_prepared
#print axioms LocalStar.Rootless.ff_joint_delay_selected_output
#print axioms LocalStar.Rootless.ff_joint_delay_selected_pointer
#print axioms LocalStar.Rootless.ff_joint_gate_deep_pass
#print axioms LocalStar.Rootless.ff_joint_deep_iter_transport
#print axioms LocalStar.Rootless.ff_joint_delayed_post_write
