import Phase3_0171.GenesisJointDelayedInlet

open CSR CRing TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "K" => p3arK
local notation "A" => (fun (t : TreeZ) (b : TreeN) =>
  OmegaHaarAnchorIndex.mk (OmegaNode.spine t) b)
local notation "F" => p3selTransport (-TreeZ.oneZ)
local notation "j" => TreeZ.oneZ
local notation "X" => ffJointDefect
local notation "W" => ffJointDelayedStep

private theorem ff_local_nested (z : TreeZ) (b : TreeN) :
    OmegaHaarAnchorLE (A (z+j) b) (A z b) :=
  p3gp_anchor_le (OmegaNode.spine z) b TreeN.zero (TreeN.zero_lt_succ _)

private theorem ff_local_child_dark (p : N) (z : TreeZ) (b : TreeN) (x : H p)
    (hx : P p (A z b) x = Z p) : P p (A (z+j) b) x = Z p := by
  have hh := omegaHaarCompletion_reminimize_nested_down p _ _ (ff_local_nested z b) x
  rw [hx,omegaHaarCompletion_reminimize_zero] at hh
  exact hh.symm

theorem ff_joint_local_nuisance_in_region (p : N) (z : TreeZ) (b a : TreeN) :
    P p (A z b) (X p z b true a) = X p z b true a := by
  have h := ((p3ar_relative_kernel p (z+j) b (X p z b true a)).mp
    (ff_joint_pointer_fixed p z b a)).1
  have hh := omegaHaarCompletion_reminimize_nested_up p _ _ (ff_local_nested z b) (X p z b true a)
  rw [h] at hh
  exact hh

theorem ff_joint_local_future_layer_dark (p : N) (z : TreeZ) (b a : TreeN) (i : Bool) :
    K p (((z+j)+j)+j) b (X p z b i a) = Z p := by
  have h : P p (A ((z+j)+j) b) (X p z b i a) = Z p := by
    cases i
    · have h0 : X p z b false a = p3jdDefectVector p z b a := p3jd_defect_fixes p z b a
      rw [h0]
      exact ff_local_child_dark p (z+j) b _ (p3jd_forward_child_dark p z b a)
    · exact (p3ar_A_kernel p (z+j) b _).mp
        (((p3ar_relative_kernel p (z+j) b _).mp (ff_joint_pointer_fixed p z b a)).2)
  have h1 := ff_local_child_dark p ((z+j)+j) b _ h
  have h2 := ff_local_child_dark p (((z+j)+j)+j) b _ h1
  change omegaHaarCompletion_difference p (P p (A (((z+j)+j)+j) b) (X p z b i a))
    (P p (A ((((z+j)+j)+j)+j) b) (X p z b i a)) = Z p
  rw [h1,h2,p3gp_difference_zero_right]

theorem ff_joint_local_nuisance_output (p : N) (z : TreeZ) (b n m a : TreeN)
    (hn : n ≠ a) (hm : m ≠ a) :
    W p z b n m (X p z b true a) = F p (F p (X p z b true a)) := by
  unfold ffJointDelayedStep
  rw [ff_joint_gate_pass p z b n a hn true,ff_joint_gate_pass p z b m a hm true]

theorem ff_joint_local_nuisance_pointer (p : N) (z : TreeZ) (b n m a : TreeN)
    (hn : n ≠ a) (hm : m ≠ a) :
    let v := W p z b n m (X p z b true a)
    K p (((z+j)+j)+j) b v = v ∧ B p v v = 𝟙 := by
  dsimp only
  rw [ff_joint_local_nuisance_output p z b n m a hn hm]
  constructor
  · rw [← p3ao_layer_transport,← p3ao_layer_transport,ff_joint_pointer_fixed]
  · rw [p3sel_transport_pair,p3sel_transport_pair,ff_joint_defect_gram,
      ite_eq_left (rfl : true = true),ite_eq_left (rfl : a = a)]

theorem ff_joint_selected_line_pullback (p : N) (z : TreeZ) (b n m : TreeN)
    (hn : m ≠ n) (x : H p) :
    B p (F p (F p (X p z b true n))) (W p z b n m x) = B p (X p z b false n) x := by
  unfold ffJointDelayedStep
  rw [p3sel_transport_pair,p3sel_transport_pair]
  calc
    B p (X p z b true n) (ffJointGate p z b m (ffJointGate p z b n x)) =
        B p (ffJointGate p z b m (X p z b true n)) (ffJointGate p z b m (ffJointGate p z b n x)) :=
      congrArg (fun v => B p v (ffJointGate p z b m (ffJointGate p z b n x)))
        (ff_joint_gate_pass p z b m n hn true).symm
    _ = B p (X p z b true n) (ffJointGate p z b n x) := ff_joint_gate_pair p z b m _ _
    _ = B p (ffJointGate p z b n (X p z b false n)) (ffJointGate p z b n x) :=
      congrArg (fun v => B p v (ffJointGate p z b n x)) (ff_joint_gate_select p z b n).symm
    _ = B p (X p z b false n) x := ff_joint_gate_pair p z b n _ _

theorem ff_joint_local_nuisance_label_dark (p : N) (z : TreeZ) (b n m a : TreeN)
    (hn : m ≠ n) :
    B p (F p (F p (X p z b true n))) (W p z b n m (X p z b true a)) = 𝟘 := by
  rw [ff_joint_selected_line_pullback p z b n m hn]
  simp only [ff_joint_defect_gram,Bool.false_eq_true,ite_false]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_joint_local_nuisance_in_region
#print axioms LocalStar.Rootless.ff_joint_local_future_layer_dark
#print axioms LocalStar.Rootless.ff_joint_local_nuisance_output
#print axioms LocalStar.Rootless.ff_joint_local_nuisance_pointer
#print axioms LocalStar.Rootless.ff_joint_selected_line_pullback
#print axioms LocalStar.Rootless.ff_joint_local_nuisance_label_dark
